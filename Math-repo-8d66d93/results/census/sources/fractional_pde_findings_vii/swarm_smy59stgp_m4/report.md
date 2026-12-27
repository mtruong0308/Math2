# Uniform two-sided bounds for the symmetric $s$-stable heat kernel with explicit constants, in every dimension

**Member:** `m4`, swarm `smy59stgp`, direction `d8`.
**Files of this directory:** `report.md` (this file, complete proof), `sources.md` (separation of archived / classical / new material), `verify.py` (deterministic checks), `verify_output.txt` (saved output ending in `ALL CHECKS PASSED`).

## 0. The result, and the open point it settles

**Target open point.** `results/fractional_pde_findings.tex`, Part VI (*Bessel-tempered fractional heat equations*, member `m2`, swarm `smy3j7b6h`; source file `.ultramath/smy3j7b6h/m2/report.md`), §9 *Open points*, item 3:

> **Sharp heat-kernel bounds.** We prove sharp leading tails and positivity, but not uniform two-sided bounds for all $x,t$ with explicit constants (needed for some nonlinear problems).

The present report settles the **untempered case $\lambda=0$** of this open point, in every dimension $d\ge 1$ and for every order $s\in(0,1)$: it proves explicit constants $0<c_{d,s}\le C_{d,s}<\infty$, given in closed form in (0.2)–(0.6) below, such that

$$
c_{d,s}\min\Bigl\{t^{-\frac d{2s}},\; t\,|x|^{-d-2s}\Bigr\}
\;\le\; p_{0,t}(x)\;\le\;
C_{d,s}\min\Bigl\{t^{-\frac d{2s}},\; t\,|x|^{-d-2s}\Bigr\}
\qquad\text{for all } t>0,\ x\in\mathbb R^d .
\tag{0.1}
$$

Here $p_{0,t}$ is the fundamental solution of the fractional heat equation $\partial_t u+(-\Delta)^s u=0$ on $\mathbb R^d$, characterised by
$\widehat{p_{0,t}}(\xi)=e^{-t|\xi|^{2s}}$
(archived Theorem 2.3 and its proof, `results/fractional_pde_findings.tex` Part VI). The tempered case $\lambda>0$ of the same open point is **not** settled here; see §8.

### Main theorem (precise statement)

**Theorem 1.** Fix $d\ge 1$ and $0<s<1$. Put

$$
\Psi(z):=\sum_{j=0}^{\infty}\frac{(-1)^{j}z^{j}}{j!\,\Gamma(1-s-js)},\qquad
K_s:=\frac{1}{\pi}\sum_{j=1}^{\infty}\frac{\Gamma(js+s)}{j!},
\tag{0.2}
$$

$$
U_s:=\max\Bigl\{1,\ \bigl(2K_s\Gamma(1-s)\bigr)^{1/s}\Bigr\},\qquad
C^{(1)}_s:=\max\Bigl\{1,\ s\Bigl(\frac{1}{\Gamma(1-s)}+K_s\Bigr)\Bigr\},
\tag{0.3}
$$

$$
\beta_{d,s}:=\frac{(8\pi U_s)^{-d/2}\,e^{-1}\,(1-2^{-s})\,U_s^{-s}}{2\,\Gamma(1-s)},
\qquad
c^{(1)}_{d,s}:=\frac{(2\pi)^{-d/2}\,e^{-1}\,4^{s}\,(1-2^{-s})}{2\,\Gamma(1-s)},
\tag{0.4}
$$

$$
J_d:=\frac{\Gamma\!\left(\frac{d}{2s}\right)}{s\,\Gamma(d/2)},\qquad
E_{d,s}:=\Bigl(\frac{2(d+2s)}{e}\Bigr)^{\frac{d+2s}{2}},\qquad
p_{d,s}(0):=\frac{\Gamma\!\left(\frac{d}{2s}\right)}{2^{d}s\,\pi^{d/2}\,\Gamma(d/2)},
\tag{0.5}
$$

$$
C_{d,s}:=\max\left\{p_{d,s}(0),\;(4\pi)^{-d/2}\Bigl[C^{(1)}_s\Bigl(4^{d/2+s}\Gamma\!\bigl(\tfrac d2+s\bigr)+\frac{1}{d/2+s}\Bigr)+J_d\,E_{d,s}\Bigr]\right\},
\tag{0.6a}
$$

$$
c_{d,s}:=\min\bigl\{\beta_{d,s},\,c^{(1)}_{d,s}\bigr\}.
\tag{0.6b}
$$

Then $0<c_{d,s}\le C_{d,s}<\infty$ and (0.1) holds for **all** $t>0$ and $x\in\mathbb R^d$.

All quantities are explicit finite numbers depending only on $d$ and $s$; they are elementary in $\Gamma$, $e$ and $\pi$ except for the single convergent series $K_s$ (which converges super-exponentially, see Lemma 1). They are **not** optimised. The proof occupies §§2–5; §6 discusses sharpness and endpoints, §7 the verification, §8 the scope.

---

## 1. Setting, notation and the archived inputs used

We work on $\mathbb R^d$, $d\ge1$, with the Fourier convention of the archive,
$\widehat f(\xi)=\int_{\mathbb R^d}e^{-ix\cdot\xi}f(x)\,dx$,
so that $-\Delta\leftrightarrow|\xi|^2$. For $0<s<1$ and $t>0$ we write $p_{0,t}$ for the fundamental solution of the fractional heat equation, i.e. the function with $\widehat{p_{0,t}}(\xi)=e^{-t|\xi|^{2s}}$; it is a smooth probability density (archived Theorem 2.3(a) at $\lambda=0$). The following statements are **quoted from the archive** and are not re-proved; they are listed again, with exact paths, in `sources.md`.

**(A1) Gaussian (Bochner) mixture, `results/fractional_pde_findings.tex` Part VI, Theorem 2.3(a), eq. (2.5) (at $\lambda=0$) and its proof.** With $g_u(x):=(4\pi u)^{-d/2}\exp(-|x|^2/(4u))$ for $u>0$,

$$
p_{0,t}(x)=\int_0^\infty g_u(x)\,q_t(u)\,du,\qquad x\in\mathbb R^d,\ t>0,
\tag{1.1}
$$

where $q_t$ is the density of the standard $s$-stable subordinator $S_t$ of (A2).

**(A2) The stable subordinator, Part VI, eq. (2.3) at $\lambda=0$.** The nonnegative random variable $S_t$ has Laplace transform
$$
\mathbb E\,e^{-a S_t}=e^{-t\,a^{s}},\qquad a\ge0,\qquad \int_0^\infty q_t(u)\,du=1 .
\tag{1.2}
$$
We only use $t=1$; write $q:=q_1$ and $S:=S_1$.

**(A3) Pollard's series, Part VI, Lemma 3.1, eq. (3.1).** For $0<s<1$, $t>0$ and every $u>0$,
$$
q_t(u)=\frac{1}{\pi u}\sum_{k=1}^{\infty}(-1)^{k+1}
\frac{\Gamma(ks+1)}{k!}\sin(\pi ks)
\left(\frac{t}{u^{s}}\right)^{k}.
\tag{1.3}
$$
The series converges absolutely for every $u>0$ (it is entire in $z=t/u^s$), $q_t(u)>0$ and $\int_0^\infty q_t=1$.

**(A4) Exact scaling, Part VI, Theorem 2.3(c), eq. (2.7).**
$$
p_{0,t}(x)=t^{-d/(2s)}\,p_{0,1}\!\bigl(x\,t^{-1/(2s)}\bigr),
\qquad x\in\mathbb R^d,\ t>0 .
\tag{1.4}
$$

**(A5) Sharp tail with exact constant, Part VI, Theorem 4.3, eq. (4.6).** As $|x|\to\infty$,
$$
p_{0,t}(x)=C_{0,d,s}\,t\,|x|^{-d-2s}\bigl(1+o(1)\bigr),
\qquad
C_{0,d,s}:=\frac{s\,2^{2s}\Gamma(\frac d2+s)}{\pi^{d/2}\Gamma(1-s)} .
\tag{1.5}
$$
We use (1.5) only in §6 (sharpness), never in the proof of Theorem 1.

**(A6) Closed form at $s=\tfrac12$, Part VI, Theorem 6.1 and Corollary 4.4(2).** For $d=1$, $s=\tfrac12$, $\lambda=0$,
$p_{0,t}(x)=t/[\pi(x^2+t^2)]$, in particular $p_{0,1}(y)=1/[\pi(1+y^2)]$.
We use this only in §6 and in `verify.py` as a cross-check.

**Notation.** For the proof we write (by (A4) with $t=1$)
$$
p:=p_{0,1},\qquad P:=p(0)=\frac{\Gamma(\frac d{2s})}{2^d s\,\pi^{d/2}\Gamma(d/2)},
\qquad y:=|x| .
$$
The value $P$ is computed in Lemma 3(d) below; it is $p_{d,s}(0)$ in (0.5).

---

## 2. Lemma 1: the stable density from Pollard's series, with explicit bounds

**Lemma 1.** Fix $0<s<1$ and let $q=q_1$ be as in (A2)–(A3).
(a) For every $u>0$,
$$
q(u)=s\,u^{-1-s}\,\Psi(u^{-s}),
\tag{2.1}
$$
where $\Psi$ is the entire function in (0.2).
(b) The series $K_s$ in (0.2) converges, $0<K_s<\infty$, and for $0<z\le 1$
$$
\Bigl|\Psi(z)-\frac{1}{\Gamma(1-s)}\Bigr|\le K_s\, z .
\tag{2.2}
$$
(c) With $C^{(1)}_s$ as in (0.3),
$$
0<q(u)\le C^{(1)}_s\,u^{-1-s}\qquad\text{for every }u\ge 1 .
\tag{2.3}
$$
(d) With $U_s$ as in (0.3),
$$
q(u)\ge \frac{s}{2\,\Gamma(1-s)}\,u^{-1-s}\qquad\text{for every }u\ge U_s .
\tag{2.4}
$$

**Proof.**

*(a)* Put $t=1$ in (1.3) and use the reflection formula
$\Gamma(ks)\Gamma(1-ks)=\pi/\sin(\pi ks)$, which gives
$\Gamma(ks+1)\sin(\pi ks)=\pi ks/\Gamma(1-ks)$
(valid for $ks\notin\mathbb Z$; for $ks\in\mathbb Z$ both sides vanish and the identity persists by continuity in $s$). Hence
$$
q(u)=\frac{1}{\pi u}\sum_{k\ge1}(-1)^{k+1}\frac{\pi ks}{\Gamma(1-ks)}\frac{u^{-ks}}{k!}
=\frac{s}{u}\sum_{k\ge1}(-1)^{k+1}\frac{k\,u^{-ks}}{k!\,\Gamma(1-ks)} .
$$
With $z:=u^{-s}$ and $j:=k-1$ (so $(-1)^{k+1}=(-1)^{j}$),
$\sum_{k\ge1}(-1)^{k+1}kz^k/(k!\Gamma(1-ks))
=z\sum_{j\ge0}(-1)^{j}z^j/(j!\Gamma(1-s-js))=z\,\Psi(z)$,
which is (2.1). Every term $z\mapsto (-1)^j z^j/(j!\Gamma(1-s-js))$ is entire, and the series converges locally uniformly because
$\Gamma(js+s)$ grows super-exponentially (see (b)), so $\Psi$ is entire.

*(b)* By the reflection formula $\frac{1}{\Gamma(w)}=\frac{\Gamma(1-w)\sin(\pi w)}{\pi}$ applied to $w=1-s-js$ (and continuity when $w\in\{0,-1,-2,\dots\}$, where both sides vanish),
$$
\Bigl|\frac{1}{\Gamma(1-s-js)}\Bigr|\le \frac{\Gamma(js+s)}{\pi},\qquad j\ge1 .
\tag{2.5}
$$
Therefore, for $0<z\le1$,
$$
\Bigl|\Psi(z)-\frac{1}{\Gamma(1-s)}\Bigr|
\le\sum_{j\ge1}\frac{z^j}{j!}\Bigl|\frac{1}{\Gamma(1-s-js)}\Bigr|
\le\frac{1}{\pi}\sum_{j\ge1}\frac{\Gamma(js+s)}{j!}z^j
\le K_s\,z .
$$
For the convergence of $K_s$ and of the series defining $\Psi$ we use Stirling's formula in the form
$\log\Gamma(x)=(x-\tfrac12)\log x-x+O(1)$ ($x\to\infty$, the $O(1)$ being uniform for $x\ge1$). With $x=js+s$,
$$
\log\frac{\Gamma(js+s)}{j!}
=\Bigl(js+s-\tfrac12\Bigr)\log(js+s)-(js+s)-\Bigl(j+\tfrac12\Bigr)\log j+j+O(1)
=-\,j(1-s)\log j+O_s(j),
$$
because $0<s<1$. Hence $\Gamma(js+s)/j!\to0$ super-exponentially, so $0<K_s<\infty$, and $\Psi$ is entire.

*(c)* Let $u\ge1$, so $z=u^{-s}\le 1$. By (2.1) and (2.2),
$q(u)=s\,u^{-1-s}\Psi(z)\le s\,u^{-1-s}\bigl(\Gamma(1-s)^{-1}+K_s\bigr)\le C^{(1)}_s u^{-1-s}$.

*(d)* Let $u\ge U_s\ge1$; then $z=u^{-s}\le1$ and, by (2.2),
$\Psi(z)\ge \Gamma(1-s)^{-1}-K_s z\ge \Gamma(1-s)^{-1}-K_s u^{-s}$.
Since $u\ge(2K_s\Gamma(1-s))^{1/s}$ we have $K_s u^{-s}\le (2\Gamma(1-s))^{-1}$, hence $\Psi(z)\ge(2\Gamma(1-s))^{-1}$, and (2.1) gives (2.4). $\square$

**Remark 2.1 (an elementary mass bound; not used below).** From (1.2), $e^{-\lambda^s}=\int_0^\infty e^{-\lambda u}q(u)du\le\int_0^b q+e^{-\lambda b}$ for all $b,\lambda>0$, so $\int_0^b q(u)du\ge e^{-\lambda^s}-e^{-\lambda b}$. Taking $b=1$ and $\lambda=2$ gives $\int_0^1q\ge e^{-2^s}-e^{-2}>0$ for every $s\in(0,1)$. This gives an alternative (weaker) lower bound; it is not needed in §5.

---

## 3. Lemma 2: an explicit bound on the small-$u$ contribution

**Lemma 2.** Let $d\ge1$, $0<s<1$ and $q=q_1$. Then
$$
\int_0^1 u^{-d/2}\,q(u)\,du\ \le\ \int_0^\infty u^{-d/2}\,q(u)\,du\ =\ \frac{\Gamma\!\left(\frac{d}{2s}\right)}{s\,\Gamma(d/2)}=:J_d .
\tag{3.1}
$$

**Proof.** For $d\ge1$ and $u>0$, $u^{-d/2}=\frac{1}{\Gamma(d/2)}\int_0^\infty t^{d/2-1}e^{-tu}\,dt$. Hence by Tonelli's theorem (the integrand is nonnegative, and $q\ge0$ by (A3))
$$
\int_0^\infty u^{-d/2}q(u)\,du
=\frac{1}{\Gamma(d/2)}\int_0^\infty t^{d/2-1}\Bigl(\int_0^\infty e^{-tu}q(u)\,du\Bigr)dt
=\frac{1}{\Gamma(d/2)}\int_0^\infty t^{d/2-1}e^{-t^s}\,dt
$$
by (1.2). Substituting $v=t^s$ ($t=v^{1/s}$, $dt=\tfrac1s v^{1/s-1}dv$) gives
$\int_0^\infty t^{d/2-1}e^{-t^s}dt=\frac1s\int_0^\infty v^{d/(2s)-1}e^{-v}dv=\frac1s\Gamma(\frac{d}{2s})$. $\square$

(The value in the middle is finite, which also shows $u\mapsto u^{-d/2}q(u)$ is integrable near $0$.)

---

## 4. Lemma 3: elementary computations

**Lemma 3.** (a) For $d\ge1$, $0<s<1$,
$$
\int_0^1 w^{-\frac d2-1-s}e^{-\frac{1}{4w}}\,dw\ \le\ 4^{\frac d2+s}\,\Gamma\!\bigl(\tfrac d2+s\bigr).
\tag{4.1}
$$
(b) For $y>0$,
$\displaystyle\int_{y^2}^{\infty}u^{-\frac d2-1-s}\,du=\frac{y^{-d-2s}}{d/2+s}$.
(c) For $0<s<1$, $b>0$,
$\displaystyle\int_b^{2b}u^{-1-s}\,du=\frac{1-2^{-s}}{s}\,b^{-s}$.
(d) For $d\ge1$, $0<s<1$,
$$
p(0)=\frac{\Gamma(\frac d{2s})}{2^{d}s\,\pi^{d/2}\Gamma(d/2)} .
\tag{4.2}
$$
(e) For $d\ge1$, $0<s<1$ and $y\ge1$,
$$
e^{-y^2/4}\ \le\ E_{d,s}\,y^{-d-2s},\qquad E_{d,s}:=\Bigl(\frac{2(d+2s)}{e}\Bigr)^{\frac{d+2s}{2}} .
\tag{4.3}
$$

**Proof.** (a) Substitute $t=1/(4w)$ ($w=1/(4t)$, $dw=-dt/(4t^2)$): with $w\in(0,1]$ corresponding to $t\in[1/4,\infty)$,
$$
\int_0^1w^{-\frac d2-1-s}e^{-\frac1{4w}}dw
=\int_{1/4}^{\infty}(4t)^{\frac d2+1+s}e^{-t}\frac{dt}{4t^2}
=4^{\frac d2+s}\int_{1/4}^{\infty}t^{\frac d2+s-1}e^{-t}dt
\le 4^{\frac d2+s}\Gamma\!\bigl(\tfrac d2+s\bigr).
$$
(b), (c) are immediate integrations. (d) Since $e^{-|\xi|^{2s}}$ is integrable,
$$
p(0)=(2\pi)^{-d}\int_{\mathbb R^d}e^{-|\xi|^{2s}}d\xi
=(2\pi)^{-d}\sigma_{d-1}\int_0^\infty e^{-r^{2s}}r^{d-1}dr,
$$
where $\sigma_{d-1}=2\pi^{d/2}/\Gamma(d/2)$ is the area of the unit sphere. With $v=r^{2s}$ ($r=v^{1/(2s)}$, $r^{d-1}dr=(2s)^{-1}v^{d/(2s)-1}dv$),
$\int_0^\infty e^{-r^{2s}}r^{d-1}dr=\frac{1}{2s}\Gamma(\frac{d}{2s})$, and
$$
p(0)=(2\pi)^{-d}\frac{2\pi^{d/2}}{\Gamma(d/2)}\cdot\frac1{2s}\Gamma\!\Bigl(\frac{d}{2s}\Bigr)
=\frac{\Gamma(\frac{d}{2s})}{2^d s\,\pi^{d/2}\Gamma(d/2)}.
$$
(e) The function $y\mapsto e^{-y^2/4}y^{d+2s}$ on $[1,\infty)$ is continuous, tends to $0$ as $y\to\infty$, and its only critical point is $y_*=\sqrt{2(d+2s)}\ge1$, where its value is $e^{-(d+2s)/2}(2(d+2s))^{(d+2s)/2}=E_{d,s}$. Hence $\max_{y\ge1}e^{-y^2/4}y^{d+2s}=E_{d,s}$, which is (4.3). $\square$

---

## 5. Proof of Theorem 1

By the scaling identity (A4) with $t=1$, writing $y:=|x|\,t^{-1/(2s)}$,
$$
p_{0,t}(x)=t^{-\frac d{2s}}\,p(y),\qquad\text{and}\qquad
\min\Bigl\{t^{-\frac d{2s}},\,t|x|^{-d-2s}\Bigr\}=t^{-\frac d{2s}}\min\bigl\{1,|y|^{-d-2s}\bigr\}.
$$
So (0.1) is **equivalent** to
$$
c_{d,s}\min\{1,y^{-d-2s}\}\ \le\ p(y)\ \le\ C_{d,s}\min\{1,y^{-d-2s}\},
\qquad y=|x|\ge0,
\tag{5.1}
$$
and it suffices to prove (5.1).

### 5.1 Upper bound

*Case $0\le y\le1$.* Since $e^{-|\xi|^{2s}}\in L^1(\mathbb R^d)$ and $\cos(y\,\cdot\,)$ is even and bounded by $1$,
$$
p(y)=(2\pi)^{-d}\int_{\mathbb R^d}\cos(x\cdot\xi)\,e^{-|\xi|^{2s}}d\xi
\le(2\pi)^{-d}\int_{\mathbb R^d}e^{-|\xi|^{2s}}d\xi=p(0)=:p_{d,s}(0)\le C_{d,s},
$$
using Lemma 3(d) and (0.6a). This proves the upper bound in (5.1) for $y\le1$.

*Case $y\ge1$.* By (1.1) with $t=1$,
$$
p(y)=\int_0^\infty (4\pi u)^{-d/2}e^{-y^2/(4u)}q(u)\,du .
$$
Split at $u=1$ and $u=y^2$ (recall $y^2\ge1$).

*(i) The piece $0<u\le1$.* Here $e^{-y^2/(4u)}\le e^{-y^2/4}$ and $(4\pi u)^{-d/2}=(4\pi)^{-d/2}u^{-d/2}$, so Lemma 2 and (4.3) give
$$
\int_0^1(4\pi u)^{-d/2}e^{-y^2/(4u)}q(u)\,du
\le (4\pi)^{-d/2}e^{-y^2/4}J_d
\le (4\pi)^{-d/2}J_d\,E_{d,s}\,y^{-d-2s}.
$$

*(ii) The piece $1\le u\le y^2$.* By Lemma 1(c) (valid since $u\ge1$) and the substitution $u=y^2w$ (so $w\in[1/y^2,1]\subset(0,1]$),
$$
\int_1^{y^2}(4\pi u)^{-d/2}e^{-y^2/(4u)}q(u)\,du
\le C^{(1)}_s(4\pi)^{-d/2}y^{-d-2s}\int_0^1w^{-\frac d2-1-s}e^{-\frac1{4w}}dw
\le C^{(1)}_s(4\pi)^{-d/2}4^{\frac d2+s}\Gamma\!\bigl(\tfrac d2+s\bigr)\,y^{-d-2s},
$$
by Lemma 3(a).

*(iii) The piece $u\ge y^2$.* By Lemma 1(c) and dropping $e^{-y^2/(4u)}\le1$,
$$
\int_{y^2}^{\infty}(4\pi u)^{-d/2}e^{-y^2/(4u)}q(u)\,du
\le C^{(1)}_s(4\pi)^{-d/2}\int_{y^2}^{\infty}u^{-\frac d2-1-s}du
=\frac{C^{(1)}_s(4\pi)^{-d/2}}{d/2+s}\,y^{-d-2s},
$$
by Lemma 3(b).

Adding (i)–(iii),
$$
p(y)\le (4\pi)^{-d/2}\Bigl[C^{(1)}_s\Bigl(4^{\frac d2+s}\Gamma\!\bigl(\tfrac d2+s\bigr)+\frac{1}{d/2+s}\Bigr)+J_d E_{d,s}\Bigr]y^{-d-2s}\le C_{d,s}\,y^{-d-2s},
$$
which is the upper bound in (5.1) for $y\ge1$.

### 5.2 Lower bound

Recall $U_s\ge1$ from (0.3) and set $b\ge U_s$ temporarily. By (1.1) with $t=1$ and Lemma 1(d) on $[b,2b]\subset[U_s,\infty)$,
$$
\begin{aligned}
p(y)&\ge\int_b^{2b}(4\pi u)^{-d/2}e^{-y^2/(4u)}q(u)\,du\\
&\ge (8\pi b)^{-d/2}\,e^{-y^2/(4b)}\frac{s}{2\Gamma(1-s)}\int_b^{2b}u^{-1-s}du\\
&=(8\pi b)^{-d/2}\,e^{-y^2/(4b)}\,\frac{(1-2^{-s})b^{-s}}{2\Gamma(1-s)},
\end{aligned}
\tag{5.2}
$$
where we used $(4\pi u)^{-d/2}\ge(8\pi b)^{-d/2}$ and $e^{-y^2/(4u)}\ge e^{-y^2/(4b)}$ for $u\in[b,2b]$, and Lemma 3(c).

*If $0\le y\le 2\sqrt{U_s}$*: take $b=U_s$ in (5.2). Then $y^2/(4b)\le1$, so $e^{-y^2/(4b)}\ge e^{-1}$, and
$$
p(y)\ \ge\ \frac{(8\pi U_s)^{-d/2}e^{-1}(1-2^{-s})U_s^{-s}}{2\Gamma(1-s)}=\beta_{d,s}\ \ge\ c_{d,s}.
$$
Since $\min\{1,y^{-d-2s}\}=1$ for $y\le1$ and $y^{-d-2s}\le1$ for $y\ge1$, this gives
$p(y)\ge c_{d,s}\ge c_{d,s}\min\{1,y^{-d-2s}\}$ for $0\le y\le 2\sqrt{U_s}$.

*If $y\ge 2\sqrt{U_s}$*: take $b=y^2/4\ge U_s$ in (5.2). Then $e^{-y^2/(4b)}=e^{-1}$, $(8\pi b)^{-d/2}=(2\pi y^2)^{-d/2}=(2\pi)^{-d/2}y^{-d}$ and $b^{-s}=4^s y^{-2s}$, so
$$
p(y)\ \ge\ \frac{(2\pi)^{-d/2}e^{-1}4^{s}(1-2^{-s})}{2\Gamma(1-s)}\,y^{-d-2s}
=c^{(1)}_{d,s}\,y^{-d-2s}\ \ge\ c_{d,s}\,y^{-d-2s}.
$$

This completes the proof of (5.1) and hence of Theorem 1. $\square$

---

## 6. Sharpness, endpoints, and consistency checks

**(6.1) The two exponents are sharp.**
By the archived tail theorem (A5) (Theorem 4.3 of Part VI), for fixed $t>0$,
$p_{0,t}(x)\sim C_{0,d,s}\,t\,|x|^{-d-2s}$ as $|x|\to\infty$ with
$C_{0,d,s}=s\,2^{2s}\Gamma(\frac d2+s)/(\pi^{d/2}\Gamma(1-s))>0$.
Hence the power $|x|^{-d-2s}$ in (0.1) cannot be replaced by any faster decay, and necessarily $C_{d,s}\ge C_{0,d,s}$; conversely $c_{d,s}\le C_{0,d,s}$. Both inequalities are checked numerically in `verify.py` (check S5). Also, by (5.1) and (A5),
$c_{d,s}\le C_{0,d,s}=\lim_{y\to\infty}p(y)y^{d+2s}\le C_{d,s}$.

**(6.2) The near-field constant $p_{d,s}(0)$ is optimal.**
The proof of the upper bound for $y\le1$ shows $\sup_{y}p(y)=p(0)=p_{d,s}(0)$ (attained at $y=0$). Hence the *smallest* constant that can replace $C_{d,s}$ in the region $|x|\le t^{1/(2s)}$ of (0.1) is exactly $p_{d,s}(0)$. Note that
$
\sup_{x\in\mathbb R^d}p_{0,t}(x)=p_{0,t}(0)=t^{-d/(2s)}p_{d,s}(0)
$
— the sharp $L^\infty$ decay rate of the semigroup.
Our $C_{d,s}$ is the maximum of this optimal near-field constant and a (non-optimal) far-field constant.

**(6.3) Where the branches meet.**
At $|x|=t^{1/(2s)}$ both branches of $\min\{t^{-d/(2s)},t|x|^{-d-2s}\}$ equal $t^{-d/(2s)}$. By (0.1) and (6.2), $c_{d,s}\le p(y)\le p(0)$ for $y$ in the unit ball.

**(6.4) Endpoint $s=\tfrac12$, $d=1$.**
Here the kernel is explicit (A6): $p(y)=1/[\pi(1+y^2)]$. Then $p(0)=1/\pi$ and $p(y)\sim(1/\pi)y^{-2}$, i.e. $C_{0,1,1/2}=1/\pi$; the exponents in (0.1) are exactly $t^{-1}$ and $t|x|^{-2}$. For the *tempered* kernel at $d=1$, $s=\tfrac12$ two-sided bounds with explicit constants are already archived (`results/fractional_pde_findings_ii/swarm_smy4zvbn2_m3/report.md`, Theorem 1(e), eq. (0.2)–(0.3)); (0.1) is the untempered counterpart and holds in every $d$ and every $s$.

**(6.5) Endpoint behaviour of the constants.**
The constants in (0.2)–(0.6) are *not* uniform in $s$ as $s\downarrow0$ or $s\uparrow1$.
* As $s\uparrow1$: for every fixed $N$, $\Gamma(js+s)/j!\to\Gamma(j+1)/j!=1$ as $s\uparrow1$, so $\liminf_{s\uparrow1}K_s\ge N/\pi$; hence $K_s\to\infty$ and $C^{(1)}_s\to\infty$. Also $\Gamma(1-s)\to\infty$, so $c^{(1)}_{d,s}\to0$ and $\beta_{d,s}\to0$. (Numerically $K_{0.999}\approx57.2$.)
* As $s\downarrow0$: the $j=1$ term gives $K_s\ge\Gamma(2s)/\pi\to\infty$ (numerically $K_{0.05}\approx4.32$), so $U_s=(2K_s\Gamma(1-s))^{1/s}\to\infty$ (numerically $U_{0.05}\approx9.9\times10^{18}$), hence $\beta_{d,s}\to0$ extremely fast; simultaneously $c^{(1)}_{d,s}\to0$ because $\Gamma(1-s)\to\infty$ and $1-2^{-s}\to0$. The bound degenerates because $p_{0,1}$ concentrates at the origin as $s\downarrow0$.
The statement of Theorem 1 is pointwise in $s$, and no uniformity in $s$ is claimed (see §8).

**(6.6) Consistency with the moment threshold.**
By Part VI, Theorem 5.2, $\int_{\mathbb R^d}|x|^q p_{0,t}(x)\,dx<\infty\iff q<2s$. This matches the tail exponent $d+2s$ in (1.5) and (0.1).

**(6.7) Consistency of the two branches.**
The two exponents in (0.1) match at $|x|=t^{1/(2s)}$ exactly, and both $c_{d,s}$ and $C_{d,s}$ are independent of $t$ and $x$ (only $d,s$ enter), as required by the scaling (1.4).

---

## 7. Deterministic verification

`verify.py` (Python 3, sympy + numpy + mpmath + scipy, **no randomness**) performs the following deterministic checks and reproduces `verify_output.txt`, which ends in `ALL CHECKS PASSED`:

* **S1.** Reflection identities $\Gamma(ks+1)\sin(\pi ks)=\pi ks/\Gamma(1-ks)$ (sympy, rational $s$), and the re-indexed Pollard identity (2.1): numerical agreement of the archived series (1.3) with $s u^{-1-s}\Psi(u^{-s})$ at a fixed grid.
* **S2.** Lemma 1(b): $|\Psi(z)-1/\Gamma(1-s)|\le K_s z$ on a grid $z\in(0,1]$; convergence of $K_s$ and positivity.
* **S3.** Lemma 1(c),(d): the bounds (2.3) ($u\ge1$) and (2.4) ($u\ge U_s$) for $q$ evaluated from (1.3)/(2.1) on deterministic $u$-grids, for several $s$.
* **S4.** Lemma 2: the Laplace-side representation $\frac{1}{\Gamma(d/2)}\int_0^\infty t^{d/2-1}e^{-t^s}dt=J_d$ checked by quadrature for $d=1,2,3$ and $s\in\{\frac12,\frac45\}$; the closed-form L\'evy density at $s=\frac12$ giving the same value (symbolic, $d=1,\dots,6$); the monotone approach of the truncated integral $\int_{u_{lo}}^{\infty}u^{-d/2}q$ to $J_d$ as $u_{lo}\downarrow0$; and Remark 2.1.
* **S5.** Lemma 3: the integral bound (4.1), the inequality (4.3), the formula (4.2) (against the direct Fourier integral), and the consistency chain $c_{d,s}\le c^{(1)}_{d,s}\le C_{0,d,s}\le C_{d,s}$, $\beta_{d,s}\le p_{d,s}(0)$ for a grid of $(d,s)$.
* **S6.** Theorem 1 itself: for $d=1$ a grid of $(s,y)$ with $p_{0,1}(y)$ computed **independently** of the proof — from the convergent Zolotarev series
  $p_{0,1}(y)=\frac1\pi\sum_{k\ge1}(-1)^{k+1}\frac{\Gamma(2sk+1)}{k!}\sin(\pi ks)\,y^{-2sk-1}$ (checked against high-precision oscillatory quadrature), from the exact closed form at $s=\frac12$, and from high-precision oscillatory quadrature for $2s>1$ — checking both inequalities of (5.1) at every grid point; plus the scaling identity (1.4) and exact values at $y=0$ for $d=1,2,3,4$.
* **S7.** Sharpness identities: (6.2) $\sup_y p(y)=p(0)$, and the archived tail constant at $s=\frac12,d=1$ where $C_{0,1,1/2}=1/\pi$; and the endpoint degeneration (6.5).

Numerical checks are corroborative only; they do not replace the proof of §§2–5.

---

## 8. Scope, limitations, and what is not claimed

**What is proved.** Theorem 1: for every $d\ge1$ and every $s\in(0,1)$, the two-sided bound (0.1) for the **untempered** ($\lambda=0$) symmetric $s$-stable heat kernel on $\mathbb R^d$, with the explicit constants (0.2)–(0.6). This settles the case $\lambda=0$ of Part VI, *Open points*, item 3 ("Sharp heat-kernel bounds") of `results/fractional_pde_findings.tex`.

**What is not proved / not claimed.**
* **The tempered case $\lambda>0$** of the same open point is **not** settled here. For $\lambda>0$ the kernel is $p_{\lambda,t}=\lambda^d p_{1,\lambda^{2s}t}(\lambda\cdot)$ (archived (2.7)); a uniform two-sided bound for $p_{\lambda,t}$ has to interpolate between the scaling limit $\tau=\lambda^{2s}t\downarrow0$, the Gaussian regime $\tau\to\infty$ (variance $\approx 2s\tau$), and the exponential tail $e^{-\lambda|x|}|x|^{-(d+1)/2-s}$ (archived Theorem 4.2), and is left open. For $d=1$, $s=\tfrac12$, $\lambda>0$ the archived Theorem 1(e) of `smy4zvbn2/m3` already gives explicit two-sided bounds.
* **The constants are not optimised.** In particular $c_{d,s}$ becomes extremely small as $s\downarrow0$ (because $U_s\to\infty$ and $\beta_{d,s}$ carries the factor $e^{-1}U_s^{-d/2-s}$) and as $s\uparrow1$; no claim of numerical efficiency is made, and no uniformity in $s$ is asserted. $c_{d,s}$ is a valid explicit lower constant but far from the sharp value $C_{0,d,s}$.
* **No claim is made for other operators** (restricted/integral fractional Laplacians on domains, spectral fractional Laplacians on intervals or tori, variable-coefficient or non-symmetric symbols), for $s\ge1$, or for $s\le0$.
* **No claim is made about nonlinear problems**, blow-up, or any application; the open point text only motivates the question by nonlinear needs.
* **No claim of literature priority** is made. Classical two-sided estimates for symmetric stable densities exist in the literature; the content here is a self-contained proof with explicit constants and the exact statement needed by the archive.
* No claim is made about the sharp constant in the "intermediate" regime $t^{1/(2s)} \asymp |x|$ beyond (6.2)–(6.3).
* The archived inputs (A1)–(A6) are used as quoted; no archived theorem is re-proved.
