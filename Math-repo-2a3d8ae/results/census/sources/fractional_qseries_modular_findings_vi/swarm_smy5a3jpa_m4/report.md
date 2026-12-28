# All zeros of the order-3/2 Mittag--Leffler determinant $E_{3/2,2}$ are non-real

**Swarm:** `smy5a3jpa`, member `m4` (direction `d5`).  
**Status:** unconditional; no literature-priority claim is made.

---

## 0. Summary and precise open point addressed

Let
\[
  \Phi(z):=E_{3/2,2}(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\frac32 n+2)}
  \qquad(z\in\mathbb C).
\tag{0.1}
\]
This is the classical ($q\to1^-$) characteristic determinant of the
order-$3/2$ Caputo fractional $q$-Sturm--Liouville Dirichlet problem
studied in archive `results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m6/report.md`
and in `results/fractional_qseries_modular_findings_v/swarm_smy591bsg_m1/report.md`.
The latter archive proved that $\Phi$ is entire of order $<1$, has
infinitely many distinct zeros, and satisfies $\Phi(x)>0$ for $x\ge0$; it
then explicitly recorded in its \S5, under **Classical zeros**, that it
did not classify all zeros or prove that all zeros are non-real. The exact
open sentence is quoted in \S1 below.

We settle that question completely:

> **Theorem 1 (no real zeros; every zero is non-real).**
> For every real $x>0$,
> \[
>   \Phi(-x)>0.
> \tag{0.2}
> \]
> Consequently $\Phi$ has no real zeros at all: every zero of $\Phi$ lies
> in $\mathbb C\setminus\mathbb R$. Since $\Phi$ has infinitely many
> distinct zeros (archived input (A1)), all its zeros are non-real and there
> are infinitely many of them.

The proof rests on the new exact Hankel--residue identity of Lemma 1,
which represents $\Phi(-x)$ as a positive integral plus an explicit
exponentially small residue term, and on three elementary positivity
regimes (Lemma 2). No zero-free region or asymptotic zero count is
imported or reproved. Constants are explicit throughout.

---

## 1. Archived inputs and the precise open statement

We separate archived material from the new proof.

- **(A1) Classical determinant: definition, order, infinite zero set, positivity on $[0,\infty)$.**
  In `results/fractional_qseries_modular_findings_v/swarm_smy591bsg_m1/report.md`,
  equations (0.4) and (2.1) define
  \[
    \Phi(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\frac32 n+2)}.
  \]
  Theorem 2.1 there proves: (1) $\Phi$ is entire of order $<1$ (in fact
  order $2/3$) and has infinitely many distinct zeros; (2) $\Phi(x)>0$ for
  every real $x\ge0$.
- **(A2) The open edge settled here.**
  In the same report, \S5 (Scope and limitations), the paragraph
  **Classical zeros** states verbatim:
  > “We prove that $\Phi$ has at least one non-real zero and infinitely
  > many zeros, but do not classify all zeros or prove that all zeros of
  > $\Phi$ are non-real.”
  Theorem 1 supplies the missing assertion that all zeros are non-real.
- **(A3) Context only (not used in the proof).**
  The definition $E_{\alpha,\beta}^{(q)}(z)=\sum_{n\ge0}z^n/\Gamma_q(\alpha n+\beta)$
  and the identification of $E_{\alpha,2}^{(q)}$ as the Dirichlet
  determinant occur in
  `results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m6/report.md`,
  equation (1.6) and Theorem 2.2; the local $q\to1^-$ limit
  $E_{3/2,2}^{(q)}\to\Phi$ is in
  `results/fractional_qseries_modular_findings_v/swarm_smy591bsg_m1/report.md`,
  Theorem 2.2. Neither statement is needed for the classical result below.

Classical tools used, listed in `sources.md`, are the Hankel contour
representation of $1/\Gamma(s)$ for $s>0$, Cauchy's residue theorem, the
Leibniz alternating-series estimate, strict monotonicity of the digamma
function on $(0,\infty)$, and the elementary inequality
$e^u>(1+u/n)^n$ for $u>0$.

---

## 2. Main new identity

### Lemma 1 (Hankel--residue representation of $\Phi(-x)$)

For every real $x>0$, put $\rho:=x^{2/3}>0$. Then
\[
  \Phi(-x)=I(x)+R(x),
\tag{2.1}
\]
where
\[
  I(x):=\frac{x}{\pi}\int_{0}^{\infty}
       \frac{e^{-r}r^{-1/2}}{x^{2}+r^{3}}\,dr
      =\frac{1}{\pi\rho}J(\rho),
  \qquad
  J(\rho):=\int_{0}^{\infty}\frac{e^{-\rho s}s^{-1/2}}{1+s^{3}}\,ds,
\tag{2.2}
\]
and
\[
  R(x):=\frac{4}{3}\operatorname{Re}\!\left(\frac{e^{\tau}}{\tau}\right)
       =\frac{4}{3}\frac{e^{-\rho/2}}{\rho}
          \cos\!\left(\frac{\sqrt3\,\rho}{2}-\frac{2\pi}{3}\right),
  \qquad \tau:=\rho e^{2\pi i/3}.
\tag{2.3}
\]
In particular $I(x)>0$ for every $x>0$.

*Proof.* Let $x>0$ and $\rho=x^{2/3}$. On the cut plane
$\Omega=\mathbb C\setminus(-\infty,0]$ use the principal powers
$t^\alpha=e^{\alpha(\log|t|+i\arg t)}$, $-\pi<\arg t<\pi$. Put
\[
  f(t):=\frac{e^{t}t^{-1/2}}{t^{3/2}+x}.
\]
For $a>\rho$ let $\mathcal H_a$ be the Hankel contour: lower lip from
$-\infty$ to $-a$ (argument $-\pi$), the circle $|t|=a$ traversed
counterclockwise from argument $-\pi$ to $\pi$, and upper lip from $-a$
to $-\infty$ (argument $\pi$). On this contour $|t|\ge a>\rho$, hence
$|x\,t^{-3/2}|<\rho^{3/2}/a^{3/2}<1$. Uniformly on $\mathcal H_a$,
\[
  t^{-1/2}\frac{1}{t^{3/2}+x}
  =t^{-1/2}\sum_{n=0}^{\infty}\frac{(-x)^n}{t^{3n/2+3/2}}
  =\sum_{n=0}^{\infty}(-x)^n\,t^{-2-3n/2}.
\]
The factor $e^t$ decays along both rays and is bounded on the arc, so
termwise integration is justified. Using the classical Hankel formula
\[
  \frac{1}{\Gamma(s)}=\frac{1}{2\pi i}\int_{\mathcal H_a}e^t t^{-s}\,dt
  \qquad(\operatorname{Re}s>0),
\]
which is independent of the radius $a>0$, we obtain
\[
  \Phi(-x)=\sum_{n=0}^{\infty}\frac{(-x)^n}{\Gamma(2+\frac32 n)}
  =\frac{1}{2\pi i}\int_{\mathcal H_a}f(t)\,dt.
\tag{2.4}
\]

We evaluate the two straight parts of (2.4). On the lower lip,
$t=r e^{-i\pi}$ ($r\ge a$), so $t^{-1/2}=i r^{-1/2}$ and
$t^{3/2}=i r^{3/2}$. On the upper lip, $t=r e^{i\pi}$, so
$t^{-1/2}=-i r^{-1/2}$ and $t^{3/2}=-i r^{3/2}$. Taking the orientation
into account gives
\[
  \frac{1}{2\pi i}\int_{\mathcal H_a\setminus\{|t|=a\}}f(t)\,dt
  =\frac{x}{\pi}\int_{a}^{\infty}
      \frac{e^{-r}r^{-1/2}}{x^{2}+r^{3}}\,dr.
\tag{2.5}
\]
For $0<b<\rho$ let $\mathcal H_b$ be the same contour with radius $b$.
Comparing the two contours a $a$ and $b$ by Cauchy's residue theorem in
the cut annulus $\{b<|t|<a\}\setminus(-\infty,0]$ gives
\[
  \frac{1}{2\pi i}\int_{\mathcal H_a}f(t)\,dt
  -\frac{1}{2\pi i}\int_{\mathcal H_b}f(t)\,dt
  =\operatorname*{Res}_{t=t_+}f+\operatorname*{Res}_{t=t_-}f,
\tag{2.6}
\]
where $t_\pm$ are the two poles of $f$ in the cut plane. Indeed, the
equation $t^{3/2}=-x$ with principal argument has the two solutions
\[
  t_\pm=\rho e^{\pm 2\pi i/3},\qquad \rho=x^{2/3}.
\]
As $b\downarrow0$, the circular part of $\mathcal H_b$ is
$O_b(b^{1/2})\to0$ (since $f(t)=O(t^{-1/2})$ near $0$ and
$|t^{3/2}+x|\ge x/2$ for small $b$), while by (2.5) with $a=b$ the
straight parts tend to the integral from $0$ to $\infty$. Hence
\[
  \lim_{b\downarrow0}\frac{1}{2\pi i}\int_{\mathcal H_b}f(t)\,dt
  =\frac{x}{\pi}\int_{0}^{\infty}
    \frac{e^{-r}r^{-1/2}}{x^{2}+r^{3}}\,dr=I(x).
\tag{2.7}
\]
It remains to compute the residues. At a simple pole
$t^{3/2}+x=0$, the derivative of the denominator is $\frac32 t^{1/2}$,
so
\[
  \operatorname*{Res}_{t=t_\pm}f
  =\frac{e^{t_\pm}t_\pm^{-1/2}}{\frac32 t_\pm^{1/2}}
  =\frac23\frac{e^{t_\pm}}{t_\pm}.
\]
Since $t_-=\overline{t_+}$, the two residues sum to
\[
  \operatorname*{Res}_{t=t_+}f+\operatorname*{Res}_{t=t_-}f
  =\frac43\operatorname{Re}\!\left(\frac{e^{t_+}}{t_+}\right)=R(x),
\]
which is (2.3) because
\[
  \frac{e^{t_+}}{t_+}
  =\frac{e^{-\rho/2}e^{i\sqrt3\rho/2}}{\rho e^{2\pi i/3}}
  =\frac{e^{-\rho/2}}{\rho}e^{i(\sqrt3\rho/2-2\pi/3)}.
\]
Finally, the substitution $r=\rho s$ in the integral defining $I(x)$, using
$x=\rho^{3/2}$ and $x^2=\rho^3$, yields
\[
  I(x)=\frac{\rho^{3/2}}{\pi}\int_0^\infty
       \frac{e^{-\rho s}(\rho s)^{-1/2}}{\rho^3(1+s^3)}\,\rho\,ds
      =\frac{1}{\pi\rho}J(\rho),
\]
which is the second equality in (2.2). Positivity of $I(x)$ is immediate
from the positive integrand. $\square$

---

## 3. Positivity on the negative real axis

### Lemma 2 (three-regime positivity)

For every real $x>0$, $\Phi(-x)>0$.

*Proof.* Put $\rho=x^{2/3}$ and write, by Lemma 1,
\[
  \Phi(-x)=\frac{J(\rho)}{\pi\rho}+R(x),
\tag{3.1}
\]
with $J(\rho)>0$ from (2.2) and
\[
  R(x)=\frac43\frac{e^{-\rho/2}}{\rho}
       \cos\!\left(\frac{\sqrt3\,\rho}{2}-\frac{2\pi}{3}\right).
\tag{3.2}
\]
We split the positive half-line into three regimes.

### Regime A: $0<x\le1$.

Write $a_n:=x^n/\Gamma(\frac32 n+2)$. Then
$\Phi(-x)=\sum_{n=0}^\infty(-1)^n a_n$. For $n\ge0$,
\[
  \frac{a_{n+1}}{a_n}
  =x\,\frac{\Gamma(\frac32 n+2)}{\Gamma(\frac32 n+\frac72)}
  \le \frac{\Gamma(2)}{\Gamma(\frac72)}
  =\frac{8}{15\sqrt\pi}.
\tag{3.3}
\]
Indeed $u\mapsto\log\Gamma(u+2)-\log\Gamma(u+\frac72)$ has derivative
$\psi(u+2)-\psi(u+\frac72)<0$ because the digamma function $\psi$ is
strictly increasing on $(0,\infty)$, so the ratio is maximal at
$u=\frac32 n=0$. Since $8/(15\sqrt\pi)<8/15<1$, the sequence $(a_n)$ is
strictly decreasing to $0$. By the Leibniz alternating-series estimate,
\[
  \Phi(-x)\ge a_0-a_1
  =1-\frac{x}{\Gamma(\frac72)}
  \ge 1-\frac{8}{15\sqrt\pi}
  >1-\frac{8}{15}>0.
\tag{3.4}
\]
This proves positivity for $0<x\le1$.

### Regime B: $1\le x\le x_1:=\rho_1^{3/2}$, where $\rho_1:=\dfrac{7\pi}{3\sqrt3}$.

Then $1\le\rho\le\rho_1$. Put
$\theta(\rho):=\frac{\sqrt3}{2}\rho-\frac{2\pi}{3}$. It is increasing and
\[
  \theta(1)=\frac{\sqrt3}{2}-\frac{2\pi}{3}>-\frac{\pi}{2}
  \quad\Longleftrightarrow\quad 3\sqrt3>\pi,
\]
which holds (e.g. $3\sqrt3>5.1>3.15>\pi$), while
\[
  \theta(\rho_1)=\frac{\sqrt3}{2}\cdot\frac{7\pi}{3\sqrt3}
  -\frac{2\pi}{3}=\frac{7\pi}{6}-\frac{4\pi}{6}=\frac{\pi}{2}.
\]
Hence $\theta(\rho)\in(-\pi/2,\pi/2]$ on this interval, so
$\cos\theta(\rho)\ge0$. Therefore $R(x)\ge0$ in (3.2), and $J(\rho)>0$,
giving $\Phi(-x)>0$.

### Regime C: $x\ge x_1$, i.e. $\rho\ge\rho_1$.

Here we bound the residue term absolutely:
\[
  |R(x)|\le \frac43\frac{e^{-\rho/2}}{\rho}.
\tag{3.5}
\]
For the positive integral we use only the part $0\le s\le1/\rho$.
Since $e^{-\rho s}\ge1-\rho s$ and $1+s^3\le1+\rho^{-3}$ there,
\[
  J(\rho)\ge \int_0^{1/\rho}\frac{e^{-\rho s}s^{-1/2}}{1+s^3}\,ds
  \ge \frac{1}{1+\rho^{-3}}\int_0^{1/\rho}(1-\rho s)s^{-1/2}\,ds.
\]
Substituting $u=\rho s$,
\[
  \int_0^{1/\rho}(1-\rho s)s^{-1/2}\,ds
  =\rho^{-1/2}\int_0^1(1-u)u^{-1/2}\,du
  =\rho^{-1/2}\Bigl(2-\frac23\Bigr)
  =\frac{4}{3\sqrt\rho}.
\]
Consequently
\[
  I(x)=\frac{J(\rho)}{\pi\rho}
  \ge \frac{4}{3\pi\,\rho^{3/2}(1+\rho^{-3})}.
\tag{3.6}
\]
Comparing (3.6) with (3.5), we have $I(x)>|R(x)|$ as soon as
\[
  \frac{e^{\rho/2}}{\pi\sqrt{\rho}\,(1+\rho^{-3})}>1,
  \quad\text{i.e.}\quad
  h(\rho):=\frac{\rho}{2}-\log\pi-\frac12\log\rho
  -\log(1+\rho^{-3})>0.
\tag{3.7}
\]
Now
\[
  h'(\rho)=\frac12-\frac{1}{2\rho}
  +\frac{3}{\rho(\rho^3+1)}>0
  \qquad(\rho>1),
\tag{3.8}
\]
so it suffices to verify $h(\rho_1)>0$, equivalently
\[
  e^{\rho_1/2}>\pi\sqrt{\rho_1}\,(1+\rho_1^{-3}).
\tag{3.9}
\]
Using the elementary bounds $3.14<\pi<3.15$ and $1.73<\sqrt3<1.74$,
\[
  4.21<\frac{7\cdot3.14}{3\cdot1.74}<\rho_1
  <\frac{7\cdot3.15}{3\cdot1.73}<4.25.
\]
Hence $\sqrt{\rho_1}<\sqrt{4.25}<2.07$, $\rho_1>4$ so
$1+\rho_1^{-3}<1+1/64=65/64$, and the right side of (3.9) is at most
\[
  3.15\cdot2.07\cdot\frac{65}{64}
  =6.6223828125<6.75.
\]
On the other hand, using $e^u>(1+u/10)^{10}$ for $u>0$ and
$\rho_1>4.21$,
\[
  e^{\rho_1/2}>e^{2.105}>\left(1+\frac{2.105}{10}\right)^{10}
  =1.2105^{10}>6.75.
\]
Thus (3.9) holds, so $h(\rho)>0$ for all $\rho\ge\rho_1$. Then (3.6)
and (3.5) yield $I(x)>|R(x)|$, and (3.1) gives $\Phi(-x)>0$.

The three regimes cover all $x>0$ and prove the lemma. $\square$

---

## 4. Proof of Theorem 1 and endpoint discussion

**Proof of Theorem 1.** For real $x>0$, Lemma 2 gives $\Phi(-x)>0$. For
$x\ge0$, $\Phi(x)>0$ by archived input (A1) (also immediate from the
positive coefficients for $x>0$, and $\Phi(0)=1$). Hence
\[
  \Phi(x)\ne0\qquad\text{for every }x\in\mathbb R.
\]
Thus every zero of $\Phi$ belongs to $\mathbb C\setminus\mathbb R$.
Archived input (A1) states that $\Phi$ has infinitely many distinct zeros;
therefore there are infinitely many non-real zeros (and in fact no zero is
real). $\square$

**Endpoint and sharpness comments.**

- The endpoint $x=0$ is included: $\Phi(0)=1>0$.
- As $x\to\infty$, (2.2)--(2.3) give
  $I(x)\sim x^{-1}\Gamma(1/2)/\pi=\pi^{-1/2}x^{-1}$ while
  $|R(x)|=O(\rho^{-1}e^{-\rho/2})$ with $\rho=x^{2/3}$, so
  $\Phi(-x)\sim(\sqrt\pi\,x)^{-1}>0$; this is consistent with the known
  algebraic leading term of $E_{3/2,2}$ on the negative axis.
- As $x\downarrow0$, the alternating-series bound (3.4) is uniform and
  gives $\Phi(-x)\ge7/15>0$; the actual limit is $\Phi(0)=1$.
- The theorem uses only the classical function $\Phi$. It does not assert
  the same real-zero exclusion for $E_{3/2,2}^{(q)}$ or for other orders
  $\alpha$; see \S5.

---

## 5. Scope, limitations, and what is not claimed

1. **Object.** Only the classical function
   $\Phi=E_{3/2,2}$ of (0.1) is treated. No claim is made for
   $E_{\alpha,\beta}^{(q)}$ at finite $q$, for $q\to1^-$ zero
   perturbations outside fixed compact sets, or for other pairs
   $(\alpha,\beta)$.
2. **Zero classification.** We prove that no zero is real, hence all zeros
   are non-real. We do not locate the zeros, count them in sectors, or
   determine their asymptotics. The statement that there are infinitely
   many distinct zeros is quoted from the archived report (A1), not
   reproved here.
3. **Method.** The exact representation of Lemma 1 is new in this note.
   The classical Hankel formula and residue theorem are standard and listed
   in `sources.md`; archived theorems are used only as quoted in \S1.
4. **Priority.** No literature-priority or novelty claim is made. No
   statement about RH or any other open conjecture is made.

---

## 6. Deterministic verification

`verify.py` (Python with `mpmath` and exact `fractions`) is deterministic,
uses no randomness, and reproduces `verify_output.txt` ending with
`ALL CHECKS PASSED`. It checks:

1. the exact rational inequalities used in (3.9)
   ($3.14<\pi<3.15$ certification is used only as numerical envelope;
   the rational arithmetic for $4.21<\rho_1<4.25$, $\sqrt{\rho_1}<2.07$,
   the right bound $6.6223828125<6.75$ and the Bernoulli bound
   $1.2105^{10}>6.75$ is exact with `Fraction`);
2. the Hankel--residue identity (2.1)--(2.3) against direct summation of
   the entire series (0.1) at several positive and large $x$ (agreement
   far beyond $10^{-20}$);
3. positivity $\Phi(-x)>0$ on a deterministic grid and the alternating
   bound (3.4);
4. the sign condition $\cos\theta(\rho)\ge0$ on $[1,\rho_1]$ and the
   monotonicity/inequality (3.7)--(3.9) for $\rho\ge\rho_1$;
5. a non-real zero illustration and the absence of real zeros on a
   deterministic grid (corroborative only, not part of the proof).

