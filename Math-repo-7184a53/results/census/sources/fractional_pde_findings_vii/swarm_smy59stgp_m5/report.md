# The origin value of the space–time fractional diffusion–wave fundamental solution, and failure of positivity for \(\alpha>2s\)

**Member:** `m5` (swarm `smy59stgp`), direction **d3** (time-fractional hyperbolic/diffusion–wave evolution).
**Target:** Part II, *Open points*, item 1 (“Positivity for \(2s>d\)”) of
`results/fractional_pde_findings.tex`;
in particular the strip \(1/2<s<1\) in \(d=1\) left open there.
**Status:** complete self-contained proofs of Lemma 1, Theorem 1, Theorem 2 and Corollary 3 below;
deterministic numerical corroboration in `verify.py` (saved output in `verify_output.txt`, ends in
`ALL CHECKS PASSED`). No literature-priority claim is made. Every archived input is quoted by exact
path and equation number in `sources.md` and marked **[archive]** below; everything else is proved here.

---

## 0. Result

Let \(d=1\), \(1<\alpha<2\), \(0<s\le 1\), \(t>0\). As in **[archive]** Part II, (6.1)–(6.2) of
`results/fractional_pde_findings.tex`, let \(G_{\alpha,s}(\cdot,t)\in\mathcal S'(\mathbb R)\) be the
fundamental solution of the Caputo time-fractional diffusion–wave equation with Riesz space operator
\((-\Delta)^s\), normalized by its Fourier transform
\[
\widehat G_{\alpha,s}(\xi,t)=E_\alpha\!\left(-|\xi|^{2s}t^\alpha\right),
\qquad
E_\alpha(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+1)} .
\tag{0.1}
\]

### Theorem 1 (exact origin value and its sign)

Let \(1<\alpha<2\), \(t>0\) and \(\tfrac12<s\le 1\). Put \(\beta:=\frac{1}{2s}\in[\tfrac12,1)\).
Then \(\widehat G_{\alpha,s}(\cdot,t)\in L^1(\mathbb R)\), hence \(G_{\alpha,s}(\cdot,t)\) is the
continuous, bounded, even function
\[
G_{\alpha,s}(x,t)=\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}E_\alpha\!\left(-|\xi|^{2s}t^\alpha\right)d\xi,
\]
and its value at the origin is
\[
\boxed{\;
G_{\alpha,s}(0,t)
=\frac{t^{-\alpha/(2s)}}{2\pi s}\,
 \frac{\Gamma\!\left(\frac1{2s}\right)\Gamma\!\left(1-\frac1{2s}\right)}
      {\Gamma\!\left(1-\frac{\alpha}{2s}\right)}
=\frac{t^{-\alpha/(2s)}}{2s\,\sin\!\bigl(\frac{\pi}{2s}\bigr)\,
      \Gamma\!\left(1-\frac{\alpha}{2s}\right)}\; }
\tag{0.2}
\]
with the convention \(1/\Gamma(0)=0\). Moreover \(G_{\alpha,s}(0,t)\) has the sign of
\(\Gamma\!\left(1-\frac{\alpha}{2s}\right)\); for \(\tfrac12<s<1\) this is equivalent to
\[
G_{\alpha,s}(0,t)\begin{cases}
>0,& 1<\alpha<2s,\\[1mm]
=0,& \alpha=2s,\\[1mm]
<0,& 2s<\alpha<2.
\end{cases}
\tag{0.3}
\]

### Theorem 2 (local and far-field asymptotics for \(\tfrac12<s<1\))

Let \(1<\alpha<2\), \(\tfrac12<s<1\) and \(t>0\). Then \(G_{\alpha,s}(\cdot,t)\) is real, even and
continuous on \(\mathbb R\), and:

**(a) Local expansion at the origin.** As \(x\to0\),
\[
G_{\alpha,s}(x,t)
=G_{\alpha,s}(0,t)
+\frac{\Gamma(1-2s)\,\sin(\pi s)}{\pi\,\Gamma(1-\alpha)}\;t^{-\alpha}\,|x|^{2s-1}
+o\!\left(|x|^{2s-1}\right).
\tag{0.4}
\]
The coefficient of \(|x|^{2s-1}\) is strictly positive (both Gamma factors are negative and
\(\sin(\pi s)>0\)). In particular, at the endpoint \(\alpha=2s\) of (0.3) one has \(G_{\alpha,s}(0,t)=0\)
and
\[
G_{\alpha,s}(x,t)=\frac{\sin(\pi s)}{\pi}\,t^{-2s}\,|x|^{2s-1}+o\!\left(|x|^{2s-1}\right)>0
\qquad (x\to0,\ x\ne0).
\tag{0.5}
\]

**(b) Far-field expansion.** As \(|x|\to\infty\),
\[
G_{\alpha,s}(x,t)
=\frac{\Gamma(2s+1)\,\sin(\pi s)}{\pi\,\Gamma(\alpha+1)}\;t^{\alpha}\,
 |x|^{-2s-1}\,\bigl(1+o(1)\bigr).
\tag{0.6}
\]
In particular \(G_{\alpha,s}(x,t)>0\) for all sufficiently large \(|x|\) and \(G_{\alpha,s}(x,t)\to0\)
as \(|x|\to\infty\).

### Corollary 3 (failure of positivity for \(2s>d\) in \(d=1\))

Let \(\tfrac12<s<1\), \(2s<\alpha<2\) and \(t>0\). Then \(G_{\alpha,s}(0,t)<0\) by (0.3), while
\(G_{\alpha,s}(x,t)>0\) for all sufficiently large \(|x|\) by (0.6). Hence \(G_{\alpha,s}(\cdot,t)\)
changes sign on \(\mathbb R\) and is **not** nonnegative. Therefore the answer to Part II,
*Open points*, item 1 of **[archive]** in the strip \(1/2<s<1\), \(d=1\), is **negative**: the
positivity that survives in the local case \(s=1\) (where \(2s=2>d=1\) for all \(\alpha\in(1,2)\))
does not persist once the spatial operator is made nonlocal.

A concrete counterexample is \(s=\tfrac34<\alpha=\tfrac74\):
\[
G_{7/4,\,3/4}(0,t)=-\frac{2}{9\sqrt3\,\Gamma\!\left(\frac56\right)}\;t^{-7/6}<0 ,
\tag{0.7}
\]
and the endpoint \(s=\tfrac34,\ \alpha=\tfrac32=2s\) has \(G_{3/2,\,3/4}(0,t)=0\) with
\(G_{3/2,\,3/4}(x,t)=\frac{1}{\pi\sqrt2}\,t^{-3/2}|x|^{1/2}+o(|x|^{1/2})\) as \(x\to0\)
(by (0.5), since \(\sin(3\pi/4)=1/\sqrt2\) and \(2s-1=\tfrac12\)).

---

## 1. Archived inputs (not claimed as new)

All statements of this section are quoted from the project archive; exact line numbers and full
formulas are collected in `sources.md`.

* **[archive-A] Definition of \(G_{\alpha,s}\).** `results/fractional_pde_findings.tex`, Part II,
  (6.1)–(6.2): \(G_{\alpha,s}(\cdot,t)\in\mathcal S'(\mathbb R^d)\) is defined by
  \(\widehat G_{\alpha,s}(\xi,t)=E_\alpha(-|\xi|^{2s}t^\alpha)\) with \(E_\alpha(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+1)\).
* **[archive-B] Large-argument Mittag–Leffler asymptotics.** Same file, Lemma 3.2, (3.3)–(3.4): for
  \(1<\alpha<2\) and every integer \(N\ge1\), as \(x\to+\infty\),
  \[
  E_\alpha(-x)=\sum_{k=1}^{N}\frac{(-1)^{k+1}}{x^k\,\Gamma(1-\alpha k)}+O(x^{-N-1}),
  \qquad\text{in particular}\qquad
  E_\alpha(-x)=\frac{1}{x\,\Gamma(1-\alpha)}+O(x^{-2}).
  \tag{1.1}
  \]
  Consequently, same file, (6.12): for \(c_t:=\frac{1}{t^\alpha\Gamma(1-\alpha)}<0\),
  \[
  \widehat G_{\alpha,s}(\xi,t)=c_t\,|\xi|^{-2s}+O\!\left(|\xi|^{-4s}\right),
  \qquad |\xi|\to\infty .
  \tag{1.2}
  \]
* **[archive-C] Restricted Mellin transform.** Same file, Lemma 6.1, (6.5)–(6.6): for \(1<\alpha<2\),
  \(0<\beta<1\) **with \(\alpha\beta<1\)**,
  \[
  \int_0^\infty v^{\beta-1}E_\alpha(-v)\,dv
  =\frac{\Gamma(\beta)\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)} .
  \tag{1.3}
  \]
  In particular for \(\beta=\tfrac12\), \(\int_0^\infty v^{-1/2}E_\alpha(-v)\,dv=\pi/\Gamma(1-\alpha/2)\).
  The restriction \(\alpha\beta<1\) is explicit in **[archive-C]** (its proof uses \(z=1-\alpha\beta>0\)).
* **[archive-D] Value at the source for \(s=1\).** Same file, Proposition 6.2, (6.7):
  \[
  G_{\alpha,1}(0,t)=\frac{1}{2\,\Gamma(1-\alpha/2)}\,t^{-\alpha/2}.
  \tag{1.4}
  \]
* **[archive-E] The open point.** Same file, Part II, *Open points*, item 1 (lines 1888–1897):
  “**Positivity for \(2s>d\).** Theorem 6.3 forces sign change for \(2s\le d\), but for \(2s>d\)
  the high-frequency leading term is continuous at the origin and does not decide positivity. In
  \(d=1\), \(s=1\) positivity is known in the literature cited by the survey, but we have not
  supplied a self-contained proof; the strip \(1/2<s<1\) in \(d=1\) (where \(2s>d\) for \(s>1/2\),
  but \(2s<2\) for \(s<1\)) remains an open positivity question within this report.”
* **[archive-F] Scope of the accepted follow-up.** `results/fractional_pde_findings_vi/swarm_smy56pqbi_m5/report.md`,
  §4 (“Not proved / not claimed”): the sharp far-field asymptotics proved there is for \(s=1\) only,
  and “no higher-dimensional kernel \(G_{\alpha,s}\) with \(d\ge2\) or \(s\ne1\) is treated; … no
  sharp bound on bounded intervals or global positivity is claimed”. Thus \(G_{\alpha,s}\) with
  \(s\ne1\) and the sign/positivity question above were not treated in the accepted follow-ups.

---

## 2. New Lemma 1: the Mellin transform of \(E_\alpha(-v)\) on the full strip \(0<\beta<1\)

**Lemma 1.** Fix \(1<\alpha<2\). For every \(\beta\) with \(0<\operatorname{Re}\beta<1\),
\[
\int_0^\infty v^{\beta-1}E_\alpha(-v)\,dv
=\frac{\Gamma(\beta)\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)}
=\frac{\pi}{\sin(\pi\beta)\,\Gamma(1-\alpha\beta)},
\tag{2.1}
\]
with the convention \(1/\Gamma(0)=0\). In particular the integral vanishes at \(\beta=1/\alpha\) and is
negative for \(1/\alpha<\beta<1\).

The case \(0<\beta<1/\alpha\) is **[archive-C]** (1.3). The new content is the range
\(\alpha\beta\ge1\), including the zero at \(\beta=1/\alpha\).

**Proof.**

*Step 1 (absolute convergence and holomorphy).* For \(y\ge0\), \(E_\alpha(-y)\) is continuous and
\(E_\alpha(0)=1\), so \(|E_\alpha(-y)|\le C_0\) on \([0,1]\); by (1.1) with \(N=1\),
\(|E_\alpha(-y)|\le C_1/y\) for \(y\ge1\). Hence
\[
|E_\alpha(-v)|\le C\min(1,v^{-1}),\qquad v>0.
\tag{2.2}
\]
For \(0<\operatorname{Re}\beta<1\),
\[
\int_0^\infty v^{\operatorname{Re}\beta-1}|E_\alpha(-v)|\,dv
\le C\int_0^1 v^{\operatorname{Re}\beta-1}dv+C\int_1^\infty v^{\operatorname{Re}\beta-2}dv<\infty,
\]
so \(I(\beta):=\int_0^\infty v^{\beta-1}E_\alpha(-v)\,dv\) is holomorphic on the strip
\(S:=\{0<\operatorname{Re}\beta<1\}\) by dominated convergence.

*Step 2 (Laplace transform of \(t\mapsto E_\alpha(-vt^\alpha)\)).* For every \(v>0\) and
\(\operatorname{Re} s>0\),
\[
\int_0^\infty e^{-st}E_\alpha(-vt^\alpha)\,dt=\frac{s^{\alpha-1}}{s^\alpha+v},
\tag{2.3}
\]
with the principal branch of \(s^\alpha\) (\(|\arg s|<\pi/2\)). Indeed, for
\(|v|<(\operatorname{Re}s)^\alpha\) the power series
\(E_\alpha(-vt^\alpha)=\sum_{n\ge0}(-v)^n t^{\alpha n}/\Gamma(\alpha n+1)\) may be integrated
termwise against \(e^{-st}\), because
\(\sum_{n\ge0}|v|^n\int_0^\infty e^{-\operatorname{Re}s\,t}t^{\alpha n}\,dt/\Gamma(\alpha n+1)
=\sum_{n\ge0}|v|^n(\operatorname{Re}s)^{-\alpha n-1}<\infty\); this gives
\(\sum_{n\ge0}(-v)^n s^{-\alpha n-1}=s^{\alpha-1}/(s^\alpha+v)\). For fixed \(v>0\) both sides of
(2.3) are holomorphic in \(\{\operatorname{Re}s>0\}\): the left side by (2.2) and dominated
convergence, the right side because the zeros of \(s^\alpha+v\) satisfy
\(|\arg s|=\pi/\alpha\in(\pi/2,\pi)\), outside \(\{\operatorname{Re}s>0\}\). By the identity
theorem in the connected half-plane \(\{\operatorname{Re}s>0\}\), (2.3) holds for all
\(\operatorname{Re}s>0\).

*Step 3 (the restricted identity, \(0<\beta<1/\alpha\)).* Suppose \(0<\beta<1/\alpha\), so
\(\alpha\beta<1\). Define \(F(t):=\int_0^\infty v^{\beta-1}E_\alpha(-vt^\alpha)\,dv\). The change of
variables \(v=t^{-\alpha}w\) gives
\[
F(t)=t^{-\alpha\beta}I(\beta),\qquad t>0.
\tag{2.4}
\]
For \(\operatorname{Re}s>0\), using (2.3) and Fubini after inserting \(e^{-st}\). The absolute
convergence of the double integral follows from (2.2): with \(\sigma=\operatorname{Re}s>0\),
\[
\int_0^\infty\!\!\int_0^\infty e^{-\sigma t}v^{\beta-1}|E_\alpha(-vt^\alpha)|\,dv\,dt
\le C\int_0^\infty e^{-\sigma t}t^{-\alpha\beta}\,dt\int_0^\infty w^{\beta-1}\min(1,w^{-1})\,dw<\infty,
\]
the last integral being finite for \(0<\beta<1\) and the \(t\)-integral for \(\alpha\beta<1\).
Hence
\[
\int_0^\infty e^{-st}F(t)\,dt
=\int_0^\infty v^{\beta-1}\frac{s^{\alpha-1}}{s^\alpha+v}\,dv
=s^{\alpha-1}(s^\alpha)^{\beta-1}\frac{\pi}{\sin(\pi\beta)}
=\frac{\pi}{\sin(\pi\beta)}\,s^{\alpha\beta-1}.
\tag{2.5}
\]
Here we used the Beta integral
\[
\int_0^\infty\frac{v^{\beta-1}}{a+v}\,dv=\frac{\pi\,a^{\beta-1}}{\sin(\pi\beta)},
\qquad 0<\beta<1,\quad a\in\mathbb C\setminus(-\infty,0],
\tag{2.6}
\]
with \(a=s^\alpha\) (valid since \(|\arg s^\alpha|\le \alpha|\arg s|<\alpha\pi/2<\pi\)), and the
principal-branch identity \(s^{\alpha-1}(s^\alpha)^{\beta-1}=s^{\alpha\beta-1}\) on
\(\{\operatorname{Re}s>0\}\) (both sides are analytic there and agree for \(s>0\)).

Since \(\alpha\beta<1\), the standard formula
\[
\int_0^\infty e^{-st}\,t^{-\alpha\beta}\,dt=\Gamma(1-\alpha\beta)\,s^{\alpha\beta-1},
\qquad \operatorname{Re}s>0,
\tag{2.7}
\]
rewrites (2.5) as
\[
\int_0^\infty e^{-st}F(t)\,dt
=\frac{\pi}{\sin(\pi\beta)\,\Gamma(1-\alpha\beta)}
\int_0^\infty e^{-st}\,t^{-\alpha\beta}\,dt .
\]
By (2.4) and (2.2), \(F\) is continuous on \((0,\infty)\) and locally integrable at \(0\) (with the
bound \(t^{-\alpha\beta}\)) and has at most exponential growth; the uniqueness theorem for Laplace
transforms therefore yields
\[
F(t)=\frac{\pi}{\sin(\pi\beta)\,\Gamma(1-\alpha\beta)}\,t^{-\alpha\beta},\qquad t>0 .
\]
Setting \(t=1\) and using the reflection formula
\(\Gamma(\beta)\Gamma(1-\beta)=\pi/\sin(\pi\beta)\) gives (2.1) for \(0<\beta<1/\alpha\).

*Step 4 (analytic continuation to all \(0<\beta<1\)).* Both \(I(\beta)\) and
\[
R(\beta):=\frac{\Gamma(\beta)\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)}
=\frac{\pi}{\sin(\pi\beta)\,\Gamma(1-\alpha\beta)}
\]
are holomorphic in the connected strip \(S=\{0<\operatorname{Re}\beta<1\}\): \(I\) by Step 1;
for \(R\), the factor \(\pi/\sin(\pi\beta)\) has no poles in \(S\) (its poles are at the integers)
and \(1/\Gamma(1-\alpha\beta)\) is entire in \(\beta\). By Step 3, \(I\) and \(R\) agree on the
nonempty open subset \(\{\beta\in(0,1):\beta<1/\alpha\}\subset S\). The identity theorem gives
\(I=R\) on \(S\). Finally \(R(1/\alpha)=0\), because \(1/\Gamma(0)=0\). \(\square\)

---

## 3. Proof of Theorem 1

Let \(1<\alpha<2\), \(t>0\), \(\tfrac12<s\le1\) and \(\beta=1/(2s)\in[\tfrac12,1)\).

*Step 1 (integrability and continuity).* By (1.2),
\(\widehat G_{\alpha,s}(\xi,t)=c_t|\xi|^{-2s}+O((1+|\xi|)^{-4s})\) as \(|\xi|\to\infty\), with
\(2s>1\), and \(\widehat G_{\alpha,s}(\cdot,t)\) is bounded on \(\mathbb R\) (it is a continuous
function of \(\xi\)). Hence \(\widehat G_{\alpha,s}(\cdot,t)\in L^1(\mathbb R)\), and the inversion
formula
\[
G_{\alpha,s}(x,t)=\frac{1}{2\pi}\int_{\mathbb R}e^{ix\xi}E_\alpha\!\left(-|\xi|^{2s}t^\alpha\right)d\xi,
\qquad x\in\mathbb R,
\tag{3.1}
\]
defines a bounded continuous function (Riemann–Lebesgue), which coincides with the element of
\(\mathcal S'(\mathbb R)\) defined by (0.1). It is even and real because the integrand is even in
\(\xi\) and real for real \(\xi\).

*Step 2 (value at the origin).* Setting \(x=0\) in (3.1) and using evenness,
\[
G_{\alpha,s}(0,t)=\frac1\pi\int_0^\infty E_\alpha\!\left(-u^{2s}t^\alpha\right)du .
\]
The substitution \(v=u^{2s}t^\alpha\), i.e. \(u=(v/t^\alpha)^{1/(2s)}\),
\(du=\frac1{2s}\,t^{-\alpha/(2s)}\,v^{1/(2s)-1}\,dv\), is a bijection of \((0,\infty)\) and gives
\[
G_{\alpha,s}(0,t)
=\frac{t^{-\alpha/(2s)}}{2\pi s}\int_0^\infty v^{\beta-1}E_\alpha(-v)\,dv,
\qquad \beta=\frac1{2s}\in[\tfrac12,1).
\tag{3.2}
\]
The integral is absolutely convergent since \(0<\beta<1\) (Step 1 of Lemma 1). Applying Lemma 1 and
the reflection formula \(\Gamma(\beta)\Gamma(1-\beta)=\pi/\sin(\pi\beta)\) yields
\[
G_{\alpha,s}(0,t)
=\frac{t^{-\alpha/(2s)}}{2\pi s}\frac{\Gamma(\beta)\Gamma(1-\beta)}{\Gamma(1-\alpha\beta)}
=\frac{t^{-\alpha/(2s)}}{2s\,\sin(\pi\beta)\,\Gamma(1-\alpha\beta)},
\]
which is (0.2).

*Step 3 (sign).* Since \(t^{-\alpha/(2s)}>0\) and, for \(\tfrac12<s<1\),
\[
1-\frac{\alpha}{2s}\in(-1,\tfrac12),
\]
\(\Gamma(1-\alpha/(2s))\) is positive on \((0,\tfrac12)\) and negative on \((-1,0)\), with the value
\(0\) of \(1/\Gamma\) at \(1-\alpha/(2s)=0\) (i.e. \(\alpha=2s\)). This gives (0.3). For \(s=1\),
\(\alpha/(2s)=\alpha/2\in(\tfrac12,1)\) so \(1-\alpha/(2s)\in(0,\tfrac12)\) and \(G_{\alpha,1}(0,t)>0\)
for every \(\alpha\in(1,2)\), consistent with **[archive-D]**: indeed (0.2) at \(s=1\) reduces to
\(\frac{1}{2\Gamma(1-\alpha/2)}t^{-\alpha/2}\), which is exactly (1.4). \(\square\)

---

## 4. Proof of Theorem 2

Assume \(1<\alpha<2\), \(\tfrac12<s<1\), \(t>0\). Continuity, evenness and reality were proved in
Step 1 of Theorem 1. Throughout we write \(\widehat G(\xi)=E_\alpha(-t^\alpha|\xi|^{2s})\) and use
the global bound (2.2) and the two asymptotics
\[
\widehat G(\xi)=c\,|\xi|^{-2s}+O\!\left(|\xi|^{-4s}\right)\quad (|\xi|\to\infty),
\qquad c:=\frac{1}{t^\alpha\Gamma(1-\alpha)}<0,
\tag{4.1}
\]
(which is (1.2)), and, from the entire Taylor expansion of \(E_\alpha\) at \(0\),
\[
\widehat G(\xi)=1-a\,|\xi|^{2s}+O\!\left(|\xi|^{4s}\right)\quad (\xi\to0),
\qquad a:=\frac{t^\alpha}{\Gamma(\alpha+1)}>0 .
\tag{4.2}
\]
Here the remainder in (4.2) is \(O(|\xi|^{4s})\): \(E_\alpha(z)=1+z/\Gamma(\alpha+1)+z^2R(z)\)
with \(R\) entire, and \(z=-t^\alpha|\xi|^{2s}\).

### Proof of (a): local expansion

Since \(\widehat G\in L^1(\mathbb R)\) by Theorem 1,
\[
G_{\alpha,s}(x,t)-G_{\alpha,s}(0,t)
=\frac1\pi\int_0^\infty\bigl(\cos(x\xi)-1\bigr)\widehat G(\xi)\,d\xi,
\qquad x\in\mathbb R .
\tag{4.3}
\]
The integral converges absolutely because \(\widehat G\in L^1\) and \(|\cos(x\xi)-1|\le2\).

Fix \(R_0\ge1\) such that (4.1) holds for \(\xi\ge R_0\). Split (4.3) at \(R_0\).

*Small frequencies \(\xi\in[0,R_0]\).* Choose \(\delta\in(0,R_0]\) so small that
\(t^\alpha\delta^{2s}\le1\). On \([0,\delta]\), (4.2) with the uniform bound \(|R(z)|\le C\) for
\(|z|\le1\) gives
\[
\widehat G(\xi)=1-a\xi^{2s}+O(\xi^{4s}),
\qquad \xi\in[0,\delta].
\]
Hence, using \(\int_0^\delta|\cos(x\xi)-1|\,\xi^{p}\,d\xi\le C_p\,x^2\int_0^\delta\xi^{p+2}\,d\xi=O(x^2)\)
for \(p\in\{0,2s,4s\}\) (all exponents \(>-1\)),
\[
\int_0^\delta\bigl(\cos(x\xi)-1\bigr)\widehat G(\xi)\,d\xi
=-a\int_0^\delta\bigl(\cos(x\xi)-1\bigr)\xi^{2s}\,d\xi
+\int_0^\delta\bigl(\cos(x\xi)-1\bigr)O(\xi^{4s})\,d\xi
=O(x^2).
\tag{4.4}
\]
On the compact interval \([\delta,R_0]\), \((\cos(x\xi)-1)\widehat G(\xi)\) is bounded by
\(C\min(2,x^2\xi^2)\le C'x^2\), so its integral is also \(O(x^2)\). Thus the whole frequency
range \([0,R_0]\) contributes \(O(x^2)\).

*High frequencies \(\xi\in[R_0,\infty)\).* By (4.1), \(\widehat G(\xi)=c\xi^{-2s}+\rho(\xi)\) with
\(|\rho(\xi)|\le C\xi^{-4s}\) on \([R_0,\infty)\). First,
\[
\left|\int_{R_0}^\infty\bigl(\cos(x\xi)-1\bigr)\rho(\xi)\,d\xi\right|
\le C\int_{R_0}^\infty\min(2,x^2\xi^2)\,\xi^{-4s}\,d\xi .
\]
For \(0<|x|<1/R_0\) split at \(\xi=1/|x|\):
\[
\int_{R_0}^{1/|x|}x^2\xi^{2-4s}\,d\xi+\int_{1/|x|}^{\infty}\xi^{-4s}\,d\xi
=O\!\left(|x|^{4s-1}\right)+O(x^2)
\]
(the first integral is \(O(|x|^{4s-1})\) if \(4s<3\), is \(O(x^2\log(1/|x|))\) if \(4s=3\), and is
\(O(x^2)\) if \(4s>3\); the second is \(O(|x|^{4s-1})\). Since \(4s-1>2s-1\), and
\(x^2\log(1/|x|)=o(|x|^{2s-1})\) and \(x^2=o(|x|^{2s-1})\) because \(2s-1<2\), the whole expression
is \(o(|x|^{2s-1})\)).

Second, with the standard absolutely convergent integral (see `sources.md`, classical inputs)
\[
\int_0^\infty\bigl(1-\cos(x\xi)\bigr)\xi^{-2s}\,d\xi
=-\Gamma(1-2s)\sin(\pi s)\,|x|^{2s-1},\qquad \tfrac12<s<1,
\tag{4.5}
\]
we have
\[
\int_{R_0}^\infty\bigl(\cos(x\xi)-1\bigr)c\,\xi^{-2s}\,d\xi
=c\,\Gamma(1-2s)\sin(\pi s)\,|x|^{2s-1}
+O(x^2),
\tag{4.6}
\]
because \(\int_0^{R_0}(1-\cos(x\xi))\xi^{-2s}d\xi\le Cx^2\int_0^{R_0}\xi^{2-2s}d\xi=O(x^2)\).

Combining (4.4), (4.6) and the remainder bound gives
\[
G_{\alpha,s}(x,t)-G_{\alpha,s}(0,t)
=\frac{c\,\Gamma(1-2s)\sin(\pi s)}{\pi}\,|x|^{2s-1}+o\!\left(|x|^{2s-1}\right),
\qquad x\to0,
\]
which is (0.4) since \(c=t^{-\alpha}/\Gamma(1-\alpha)\). The coefficient is strictly positive
because \(\Gamma(1-2s)<0\) for \(\tfrac12<s<1\), \(\Gamma(1-\alpha)<0\) for \(1<\alpha<2\), and
\(\sin(\pi s)>0\). At \(\alpha=2s\), (0.2) gives \(G_{\alpha,s}(0,t)=0\), and
\(\Gamma(1-2s)/\Gamma(1-\alpha)=1\), so (0.4) becomes (0.5). \(\square\)

### Proof of (b): far-field expansion

Choose \(\rho\in C^\infty(\mathbb R)\) with \(0\le\rho\le1\), \(\rho(\xi)=1\) for
\(|\xi|\le1\), and \(\rho(\xi)=0\) for \(|\xi|\ge2\); write
\(g(\xi):=\widehat G(\xi)-\rho(\xi)(1-a\xi^{2s})\) and \(a=t^\alpha/\Gamma(\alpha+1)\). Then
\[
G_{\alpha,s}(x,t)=\frac1\pi\int_0^\infty\cos(x\xi)\bigl(\rho(\xi)(1-a\xi^{2s})+g(\xi)\bigr)\,d\xi .
\tag{4.7}
\]
We estimate the three pieces.

1. \(\int_0^\infty\cos(x\xi)\rho(\xi)\,d\xi=O(x^{-N})\) for every \(N\ge1\): \(\rho\) is smooth and
   compactly supported.
2. By (4.2), \(g(\xi)=O(\xi^{4s})\) as \(\xi\to0\); \(g\) is smooth on \((0,\infty)\); and for
   \(\xi\ge2\), \(g(\xi)=\widehat G(\xi)=O(\xi^{-2s})\) with derivatives
   \(O(\xi^{-2s-j})\) (differentiating the archived integral representation (3.1) in \(x\) gives
   the same decay for the derivatives of \(E_\alpha(-x)\) as for \(E_\alpha(-x)\) itself).
   Hence \(g^{(j)}\in L^1(0,\infty)\) for \(j=0,1,2,3\) (near \(0\), \(g^{(j)}(\xi)=O(\xi^{4s-j})\)
   and \(4s-3>-1\) because \(s>\tfrac12\); at \(\infty\), \(\xi^{-2s-3}\) is integrable). Three
   integrations by parts, using \(g(0)=g'(0)=g''(0)=0\) (as \(g=O(\xi^{4s})\) with \(4s>2\)), give
   \[
   \left|\int_0^\infty\cos(x\xi)\,g(\xi)\,d\xi\right|=O(x^{-3})
   =o\!\left(|x|^{-2s-1}\right)
   \tag{4.8}
   \]
   because \(2s+1<3\) as \(s<1\).
3. For the remaining term we use the following elementary lemma.

   **Cutoff-power lemma.** Let \(\tfrac12<s<1\) and let \(\chi\in C_c^\infty([0,\infty))\) with
   \(\chi=1\) on \([0,1]\). Then, as \(|x|\to\infty\),
   \[
   \int_0^\infty\cos(x\xi)\,\chi(\xi)\,\xi^{2s}\,d\xi
   =\Gamma(2s+1)\cos\!\left(\frac{\pi(2s+1)}{2}\right)|x|^{-2s-1}+O(|x|^{-3}).
   \tag{4.9}
   \]
   *Proof of the lemma.* Set \(f(\xi):=\chi(\xi)\xi^{2s}\) on \([0,\infty)\); then
   \(f\in C_c^\infty([0,\infty))\), \(f(\xi)=\xi^{2s}\) for \(0\le\xi\le1\), \(f(0)=f'(0)=0\)
   (since \(2s>1\)), and \(f\) is compactly supported. Two integrations by parts, using
   \(\cos(x\xi)=\frac1x(\sin(x\xi))'\) and \(\sin(x\xi)=-\frac1x(\cos(x\xi))'\), give for \(x\ne0\)
   \[
   \int_0^\infty\cos(x\xi)\,f(\xi)\,d\xi
   =-\frac1{x^2}\int_0^\infty\cos(x\xi)\,f''(\xi)\,d\xi ;
   \]
   all boundary terms vanish (at \(\xi=0\) because \(f(0)=f'(0)=0\), at \(\infty\) because \(f\) is
   compactly supported). Choose \(\chi_1\in C_c^\infty([0,\infty))\) with \(\chi_1=1\) on
   \([0,\tfrac12]\) and \(\operatorname{supp}\chi_1\subset[0,1]\). Then
   \(h(\xi):=f''(\xi)-2s(2s-1)\chi_1(\xi)\xi^{2s-2}\) belongs to \(C_c^\infty([0,\infty))\) (it
   vanishes on \([0,\tfrac12]\), where \(f''(\xi)=2s(2s-1)\xi^{2s-2}\)), so its cosine transform is
   \(O(|x|^{-N})\) for every \(N\). Next, \(g(\xi):=\chi_1(\xi)\xi^{2s-2}-\xi^{2s-2}\) is smooth on
   \([0,\infty)\), vanishes near \(0\), satisfies \(g(\xi)\to0\) as \(\xi\to\infty\), and has
   \(g'\in L^1(0,\infty)\) (at infinity \(g=-\xi^{2s-2}\to0\),
   \(g'=-(2s-2)\xi^{2s-3}\) with \(2s-3<-1\)); one more integration by parts (its boundary term
   \(g(\xi)\sin(x\xi)/x\) vanishes at \(0\) and at \(\infty\)) gives
   \(\int_0^\infty g(\xi)\cos(x\xi)\,d\xi=O(|x|^{-1})\). Since the classical formula
   \[
   \int_0^\infty\xi^{2s-2}\cos(x\xi)\,d\xi
   =\Gamma(2s-1)\cos\!\left(\frac{\pi(2s-1)}{2}\right)|x|^{1-2s}
   \qquad \left(\tfrac12<s<1\right)
   \]
   holds as a conditionally convergent integral (the standard formula
   \(\int_0^\infty t^{\mu-1}\cos(xt)\,dt=\Gamma(\mu)\cos(\pi\mu/2)x^{-\mu}\) with
   \(\mu=2s-1\in(0,1)\)), we obtain
   \[
   \int_0^\infty f''(\xi)\cos(x\xi)\,d\xi
   =2s(2s-1)\Gamma(2s-1)\cos\!\left(\frac{\pi(2s-1)}{2}\right)|x|^{1-2s}+O(|x|^{-1}),
   \]
   hence (4.9), because \(2s(2s-1)\Gamma(2s-1)=\Gamma(2s+1)\) and
   \(-\cos(\pi(2s-1)/2)=-\sin(\pi s)=\cos(\pi(2s+1)/2)\). \(\square\)

   Since \(\rho=1\) on \([0,1]\), the lemma applies with \(\chi=\rho|_{[0,\infty)}\); and
   \(\cos(\pi(2s+1)/2)=-\sin(\pi s)\). Therefore
   \[
   -\frac{a}{\pi}\int_0^\infty\cos(x\xi)\,\rho(\xi)\,\xi^{2s}\,d\xi
   =\frac{a\,\Gamma(2s+1)\sin(\pi s)}{\pi}\,|x|^{-2s-1}+O(|x|^{-3}),
   \]
   and \(O(|x|^{-3})=o(|x|^{-2s-1})\) because \(2s+1<3\).

Combining items 1–3, namely \(\int_0^\infty\cos(x\xi)\rho(\xi)\,d\xi=O(|x|^{-N})\) (smooth compact
support), (4.8) and (4.9), gives (0.6), with \(a=t^\alpha/\Gamma(\alpha+1)\). \(\square\)

---

## 5. Proof of Corollary 3, endpoint discussion and consistency checks

* **Failure of positivity.** For \(\tfrac12<s<1\) and \(2s<\alpha<2\), Theorem 1 gives
  \(G_{\alpha,s}(0,t)<0\) and Theorem 2(b) gives \(G_{\alpha,s}(x,t)>0\) for all sufficiently large
  \(|x|\). By continuity, \(G_{\alpha,s}(\cdot,t)\) is strictly negative on a neighbourhood of \(0\)
  and positive on \(\{|x|\ge R\}\), so it changes sign on \(\mathbb R\) (in particular it is not
  nonnegative). This settles Part II, *Open points*, item 1 in the strip \(\tfrac12<s<1\), \(d=1\),
  in the negative.
* **Sharpness of the threshold \(\alpha=2s\).** At \(\alpha=2s\), Theorem 1 gives the exact value
  \(G_{2s,s}(0,t)=0\), and Theorem 2(a) gives (0.5): \(G_{2s,s}(x,t)>0\) for all small \(x\ne0\).
  For \(\alpha<2s\), Theorem 1 gives \(G_{\alpha,s}(0,t)>0\) and, by (0.4), \(G_{\alpha,s}(x,t)>0\)
  for all sufficiently small \(|x|\) as well. Thus the threshold \(\alpha=2s\) is exactly where the
  origin value changes sign, and at the endpoint the kernel is locally nonnegative around its zero
  at the origin.
* **Concrete counterexample and endpoint values.** At \(s=\tfrac34\), \(\alpha=\tfrac74\):
  \(\beta=\tfrac23\), \(1-\alpha\beta=1-\tfrac76=-\tfrac16\), and
  \(\Gamma(-\tfrac16)=\Gamma(\tfrac56)/(-\tfrac16)=-6\Gamma(\tfrac56)\), so (0.2) gives (0.7).
  At \(s=\tfrac34\), \(\alpha=\tfrac32=2s\): \(1-\alpha\beta=0\), hence \(G_{3/2,3/4}(0,t)=0\).
* **Consistency with the archive.** For \(s=1\), (0.2) reduces to
  \(G_{\alpha,1}(0,t)=t^{-\alpha/2}/(2\Gamma(1-\alpha/2))\), which is exactly the archived
  **[archive-D]** (6.7). Also, in Theorem 2(b) the coefficient contains the factor
  \(\Gamma(2s+1)\sin(\pi s)\), which vanishes as \(s\uparrow1\); this is consistent with the
  different (stretched-exponential) far-field asymptotic of the local case \(s=1\) proved in
  `results/fractional_pde_findings_vi/swarm_smy56pqbi_m5/report.md`. Finally, as \(s\downarrow\tfrac12\),
  the formula (0.2) has \(\sin(\pi/(2s))\to\sin(\pi)=0\) with \(\Gamma(1-\alpha/(2s))\to\Gamma(1-\alpha)<0\),
  so \(G_{\alpha,s}(0,t)\to-\infty\), consistent with the negative logarithmic singularity at the
  origin proved in the archived Theorem 6.3 for \(2s=d\).
* **No claim for \(\alpha<2s\) beyond the origin and a neighbourhood of it.** Whether
  \(G_{\alpha,s}(\cdot,t)\ge0\) on all of \(\mathbb R\) when \(1<\alpha\le2s\) (in particular for
  \(s\to1\)) is not decided here; see §7.

---

## 6. Numerical verification (corroborative only)

`verify.py` runs deterministic checks (sympy, numpy, mpmath, scipy; no randomness) and prints
`ALL CHECKS PASSED` at the end. The numerical quadratures corroborate, but are not used in, the
proofs above. The script checks:

1. Exact symbolic identities: the \(s=1\) reduction of (0.2) to (1.4); the exact value (0.7) and its
   \(\alpha=\tfrac54\) counterpart; the cancellation \(\Gamma(1-2s)/\Gamma(1-\alpha)=1\) at
   \(\alpha=2s\); the reflection identity at rational arguments (high-precision mpmath).
2. The floating-point evaluator of \(E_\alpha(-v)\) (derived from the real integral representation
   (3.1) of `results/fractional_pde_findings.tex`) against the defining Taylor series of
   \(E_\alpha(-v)\).
3. The Mellin identity (2.1) by numerical quadrature for parameters with \(\alpha\beta<1\),
   \(\alpha\beta=1\) and \(\alpha\beta>1\), including the exact zero at \(\beta=1/\alpha\).
4. The sign table (0.3) on a rational grid in \((1,2)\times(\tfrac12,1]\), and the formula (0.2).
5. One independent high-precision mpmath quadrature of the Mellin integral for an \(\alpha\beta>1\)
   parameter pair.
6. Corroboration of the local expansion (0.5), the far-field constant (0.6) and the sign change of
   Corollary 3 at a concrete pair \((s,\alpha)\).

---

## 7. Scope, limitations, and what is not claimed

* **Settled here.** For \(d=1\), \(1<\alpha<2\), \(\tfrac12<s\le1\): the exact value \(G_{\alpha,s}(0,t)\)
  in (0.2), its complete sign classification (0.3), the local expansion (0.4)–(0.5) and the far-field
  expansion (0.6) for \(\tfrac12<s<1\), and consequently the failure of positivity of
  \(G_{\alpha,s}(\cdot,t)\) whenever \(\tfrac12<s<1\) and \(2s<\alpha<2\) (Corollary 3). This
  answers Part II, Open point 1 of `results/fractional_pde_findings.tex` in the negative.
* **Archived input.** The definition (6.1)–(6.2), the asymptotics (3.3)–(3.4)/(6.12), the restricted
  Mellin identity (6.5) for \(\alpha\beta<1\), the value (6.7) for \(s=1\), and the open-point
  statement itself are archived and are not claimed as new; only the extension of the Mellin
  identity to \(\alpha\beta\ge1\), the resulting formula (0.2), and Theorems 1–2/Corollary 3 are
  proved here.
* **Not claimed / left open.** (i) No statement is made in \(d\ge2\); no statement is made for
  \(s\le\tfrac12\) beyond what is already archived. (ii) For \(\tfrac12<s<1\) and
  \(1<\alpha<2s\) we prove \(G_{\alpha,s}(0,t)>0\) and \(G_{\alpha,s}(x,t)>0\) for all sufficiently
  small \(|x|\); at the endpoint \(\alpha=2s\) we prove \(G_{2s,s}(0,t)=0\) and \(G_{2s,s}(x,t)>0\)
  for all sufficiently small \(x\ne0\) (0.5). Numerical scans are consistent with positivity on all
  of \(\mathbb R\) in both cases, but **global nonnegativity of \(G_{\alpha,s}\) for
  \(1<\alpha\le2s\) is not proved here**; nor is it proved that positivity fails somewhere else in
  that range. (iv) No statement about
  \(s=1\) positivity is reproved (it is quoted as known in **[archive]**). (v) No higher-order
  asymptotic terms, no statements about the zero set away from \(x=0\), and no literature-priority
  claims are made. (vi) The numerics in `verify.py` are corroborative only.
