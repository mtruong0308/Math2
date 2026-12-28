# Full algebraic tail for the power potential in the fractional convex inclusion

Member `m3` of swarm `smy56pqk6`, direction `d3`.

## 0. Scope and main result

Let \(0<\alpha<1\) and \(p>1\), and set
\[
q:=p-1,\qquad \gamma:=\frac{\alpha}{p-1}=\frac{\alpha}{q},\qquad
C:=\left(\frac{u_0}{\Gamma(1-\alpha)}\right)^{1/q}
=\left(\frac{u_0}{\Gamma(1-\alpha)}\right)^{1/(p-1)} .
\tag{0.1}
\]
On \(\mathbb R\) let \(\varphi_p(u)=|u|^p/p\), so \(\partial\varphi_p(u)=\{|u|^{p-2}u\}\).
We consider the homogeneous power-potential fractional convex inclusion
\[
{}^C D_{0+}^{\alpha}u(t)+\partial\varphi_p(u(t))\ni 0,\quad 0<t\le T,
\qquad u(0)=u_0>0,
\tag{0.2}
\]
in the mild (Volterra) sense used in the accepted report `smy54hzfw/m3`:
\(u\in C([0,\infty))\) solves (0.2) iff
\[
u(t)=u_0-\frac1{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}u(s)^q\,ds
=:u_0-I^\alpha(u^q)(t)\qquad(t\ge0).
\tag{0.3}
\]
For this problem the accepted report `smy54hzfw/m3` proved existence, uniqueness,
positivity, monotonicity, \(AC\)-regularity, the upper bound
\(u(t)\le C_*t^{-\gamma}\) with \(C_*=(u_0\Gamma(1+\alpha))^{1/q}\), the exact
identity (0.6) below and the lower tail bound
\(\liminf_{t\to\infty}t^\gamma u(t)\ge C\). It explicitly left open the matching
upper limsup \(\limsup_{t\to\infty}t^\gamma u(t)\le C\) for \(p\ne2\) (item (i) of
§9 of that report; see also Remark 6.1 there).

**Theorem 1 (new; full limit for all \(p>1\)).**
For every \(0<\alpha<1\), every \(p>1\) and every \(u_0>0\), the unique global mild
solution \(u\) of (0.2) satisfies
\[
\boxed{\ \lim_{t\to\infty}t^{\gamma}u(t)=C
=\left(\frac{u_0}{\Gamma(1-\alpha)}\right)^{1/(p-1)} .
\ }
\tag{0.4}
\]
In particular \(t^\gamma u(t)\) has a limit, not merely a liminf; the remaining
upper half of the open point of `smy54hzfw/m3` is settled for every \(p>1\).
For \(p=2\) this recovers the known Mittag--Leffler tail
\(u(t)=u_0E_\alpha(-t^\alpha)\sim u_0\,\Gamma(1-\alpha)^{-1}t^{-\alpha}\) of the
archived Proposition 5.1.

The proof of Theorem 1 is self-contained given the archived facts (A1)--(A5)
listed in §1; it uses only monotonicity of \(u\), the Volterra identity (0.3), the
archived upper bound and the archived identity/lower liminf.

---

## 1. Archived and classical inputs (not reproved here)

The following facts are taken from the accepted report
`results/friction_findings_ii/swarm_smy54hzfw_m3/report.md` (swarm `smy54hzfw`,
member `m3`); they are quoted here only to fix notation.

* **(A1) Existence, uniqueness, positivity, monotonicity (Theorem A (1),(2)).**
  For every \(T>0\), (0.3) has exactly one solution \(u\in C([0,T])\); the
  solution is global, \(0<u(t)\le u_0\) for all \(t\ge0\), \(u\) is nonincreasing
  and \(u(t)\to0\) as \(t\to\infty\).
* **(A2) Upper order bound (Theorem A (4)).** With
  \(C_*:=(u_0\Gamma(1+\alpha))^{1/(p-1)}\),
  \[
  u(t)\le \min\{u_0,\ C_*\,t^{-\gamma}\}\qquad\text{for all }t>0.
  \tag{1.1}
  \]
* **(A3) Absolute continuity and the measure identity (Theorem A (3),(5)).**
  \(u\in AC([0,T])\) for every \(T>0\). Writing \(\rho:=-u'\ge0\) a.e., one has
  \(\rho\in L^1(0,\infty)\), \(\int_0^\infty\rho=u_0\), and for a.e. \(t>0\)
  \[
  \Gamma(1-\alpha)\,t^\alpha u(t)^q
  =\int_0^t\Bigl(1-\frac{s}{t}\Bigr)^{-\alpha}\rho(s)\,ds
  \ \ge\ u_0-u(t/2).
  \tag{1.2}
  \]
* **(A4) Lower tail bound (Theorem A (6)).**
  \[
  \liminf_{t\to\infty}t^\gamma u(t)\ \ge\ C.
  \tag{1.3}
  \]
* **(A5) The mild identity (0.3) holds for every \(t\ge0\)** (definitions and
  Theorem A (1)).

We also use the classical Euler Beta integral: for \(0<\alpha<1\)
\[
\int_0^1(1-y)^{\alpha-1}y^{-\alpha}\,dy
=B(1-\alpha,\alpha)=\Gamma(1-\alpha)\Gamma(\alpha),
\tag{1.4}
\]
and the consequence, obtained by the substitution \(s=ty\),
\[
\int_0^t(t-s)^{\alpha-1}s^{-\alpha}\,ds
=\Gamma(\alpha)\Gamma(1-\alpha)\quad\text{for every }t>0.
\tag{1.5}
\]
The integrands in (1.4)--(1.5) are integrable at both endpoints because
\(0<\alpha<1\).

---

## 2. Two new lemmas

Set \(w(t):=t^\gamma u(t)\) for \(t>0\). By (1.1), \(0<w(t)\le C_*\), and by
(1.3), \(l:=\liminf_{t\to\infty}w(t)\ge C>0\).

### Lemma 1 (the liminf is at most \(C\))

\[
\liminf_{t\to\infty}w(t)\ \le\ C.
\tag{2.1}
\]
Combined with (1.3), this gives \(\liminf_{t\to\infty}w(t)=C\).

*Proof.* Let \(l:=\liminf_{t\to\infty}w(t)\). If \(l=0\), (2.1) is immediate, so
assume \(l>0\). Fix \(\varepsilon\in(0,l)\). By definition of the liminf there is
\(T=T(\varepsilon)>0\) such that
\[
w(s)\ge l-\varepsilon\qquad\text{for all }s\ge T.
\]
Since \(w(s)=s^\gamma u(s)\) and \(\gamma q=\alpha\),
\[
u(s)^q=w(s)^q s^{-\alpha}\ge (l-\varepsilon)^q s^{-\alpha}
\qquad(s\ge T).
\]
For \(t>T\), using the mild identity (0.3),
\[
u_0-u(t)=I^\alpha(u^q)(t)
\ge \frac{(l-\varepsilon)^q}{\Gamma(\alpha)}
 \int_T^t(t-s)^{\alpha-1}s^{-\alpha}\,ds .
\]
By (1.5),
\[
\int_T^t(t-s)^{\alpha-1}s^{-\alpha}\,ds
=\Gamma(\alpha)\Gamma(1-\alpha)
-\int_0^T(t-s)^{\alpha-1}s^{-\alpha}\,ds,
\]
and, since \(0<\alpha<1\) and \(t-s\ge t-T\) on \((0,T)\),
\[
\int_0^T(t-s)^{\alpha-1}s^{-\alpha}\,ds
\le (t-T)^{\alpha-1}\int_0^T s^{-\alpha}\,ds
\xrightarrow[t\to\infty]{}0 .
\]
Letting \(t\to\infty\) in the preceding lower bound (and using
\(u_0-u(t)\to u_0\) from (A1)) yields
\[
u_0\ \ge\ (l-\varepsilon)^q\,\Gamma(1-\alpha).
\]
Letting \(\varepsilon\downarrow0\) gives \(l^q\Gamma(1-\alpha)\le u_0\), i.e.
\(l\le(u_0/\Gamma(1-\alpha))^{1/q}=C\). \(\square\)

### Lemma 2 (no upward excess over \(C\))

\[
\limsup_{t\to\infty}w(t)\ \le\ C.
\tag{2.2}
\]

*Proof.* Assume for contradiction that
\(L:=\limsup_{t\to\infty}w(t)>C\); by (1.1), \(L\le C_*<\infty\).
For \(0<c\le C\) and \(L>C\) define the excess integral
\[
\Delta(c,L):=\frac1{\Gamma(\alpha)}
\int_0^1(1-y)^{\alpha-1}
\Bigl[\max\{c^q y^{-\alpha},\,L^q\}-C^q y^{-\alpha}\Bigr]\,dy .
\tag{2.3}
\]
It converges because \(y^{-\alpha}\) is integrable at \(0\) (as \(\alpha<1\)) and
\((1-y)^{\alpha-1}\) is integrable at \(1\) (as \(\alpha>0\)). Put
\[
y_0:=\Bigl(\frac{C}{L}\Bigr)^{q/\alpha}
=\Bigl(\frac{C}{L}\Bigr)^{1/\gamma}\in(0,1).
\]
At \(c=C\), one has \(C^qy^{-\alpha}\ge L^q\) for \(0<y\le y_0\) and
\(C^qy^{-\alpha}<L^q\) for \(y_0<y<1\). Hence
\[
\Delta(C,L)
=\frac1{\Gamma(\alpha)}\int_{y_0}^1(1-y)^{\alpha-1}
\bigl(L^q-C^qy^{-\alpha}\bigr)\,dy>0,
\tag{2.4}
\]
the integrand being strictly positive on the nonempty interval \((y_0,1)\).
For fixed \(L\), the integrand in (2.3) is nondecreasing in \(c\); by monotone
convergence, \(\Delta(c,L)\uparrow\Delta(C,L)>0\) as \(c\uparrow C\). Choose
therefore \(c\in(0,C)\) such that
\[
\Delta(c,L)>0.
\tag{2.5}
\]
By Lemma 1, \(\liminf_{t\to\infty}w(t)=C>c\), so there is \(T>0\) such that
\[
w(s)\ge c\qquad\text{for all }s\ge T.
\tag{2.6}
\]

Choose a sequence \(t_j\to\infty\) with \(t_j>T\) and \(w(t_j)\to L\). Fix \(j\)
and write \(t:=t_j\), \(w_j:=w(t)\). Since \(u\) is nonincreasing (A1),
for every \(s\in[0,t]\) one has \(u(s)\ge u(t)\), hence
\[
w(s)=s^\gamma u(s)\ge s^\gamma u(t)=\Bigl(\frac{s}{t}\Bigr)^\gamma w_j .
\tag{2.7}
\]
For \(s\in[T,t]\), combine (2.6) and (2.7):
\[
u(s)^q=w(s)^q s^{-\alpha}
\ge s^{-\alpha}\max\Bigl\{c,\ w_j\Bigl(\frac{s}{t}\Bigr)^\gamma\Bigr\}^{q}
=t^{-\alpha}\max\{c^q(s/t)^{-\alpha},\,w_j^q\},
\tag{2.8}
\]
where the last equality uses \(\gamma q=\alpha\). For \(s\in[0,T]\) we only use
\(u(s)^q\ge u(t)^q=t^{-\alpha}w_j^q\) from (2.7). Inserting these bounds into
(0.3) and splitting the integral at \(T\) gives
\[
u_0-u(t)
=\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}u(s)^q\,ds
\ge \frac{t^{-\alpha}w_j^q}{\Gamma(\alpha)}
 \int_0^T(t-s)^{\alpha-1}\,ds
\]
\[
\qquad\qquad +\frac1{\Gamma(\alpha)}
 \int_{T/t}^1(1-y)^{\alpha-1}
 \max\{c^qy^{-\alpha},\,w_j^q\}\,dy ,
\tag{2.9}
\]
after the substitution \(s=ty\) in the second integral. For the first term of
(2.9), using \(w_j\le C_*\) from (1.1),
\[
\frac{t^{-\alpha}w_j^q}{\Gamma(\alpha)}
\int_0^T(t-s)^{\alpha-1}\,ds
\le \frac{C_*^q\,T\,(t-T)^{\alpha-1}t^{-\alpha}}{\Gamma(\alpha)}
\longrightarrow0\qquad(t\to\infty),
\]
because \((t-T)^{\alpha-1}t^{-\alpha}\sim t^{-1}\). In the second integral,
the integrands are bounded uniformly for large \(j\) by the integrable function
\[
(1-y)^{\alpha-1}\max\{c^qy^{-\alpha},\,C_*^q\}
\]
(recall \(c>0\) and \(0<\alpha<1\)). Therefore dominated convergence applies
along \(t_j\to\infty\), with \(w_j\to L\), and (2.9) yields
\[
u_0\ \ge\ \frac1{\Gamma(\alpha)}
\int_0^1(1-y)^{\alpha-1}
\max\{c^qy^{-\alpha},\,L^q\}\,dy .
\tag{2.10}
\]
On the other hand, by (1.4) and \(C^q=u_0/\Gamma(1-\alpha)\),
\[
\frac1{\Gamma(\alpha)}
\int_0^1(1-y)^{\alpha-1}C^q\,y^{-\alpha}\,dy
=\frac{C^q}{\Gamma(\alpha)}\,\Gamma(1-\alpha)\Gamma(\alpha)
=C^q\Gamma(1-\alpha)=u_0 .
\]
Subtracting this identity from (2.10) gives
\[
0\ \ge\ u_0-\frac1{\Gamma(\alpha)}
\int_0^1(1-y)^{\alpha-1}
\max\{c^qy^{-\alpha},\,L^q\}\,dy
=-\Delta(c,L),
\]
i.e. \(\Delta(c,L)\le0\), contradicting (2.5). Hence \(L\le C\), proving
(2.2). \(\square\)

---

## 3. Proof of Theorem 1

By Lemma 1 and (1.3),
\[
\liminf_{t\to\infty}w(t)=C.
\]
By Lemma 2, \(\limsup_{t\to\infty}w(t)\le C\). Since the liminf equals \(C\) and
the limsup is at most \(C\), the limit exists and equals \(C\). Recalling
\(w(t)=t^\gamma u(t)\) and (0.1) gives (0.4). \(\square\)

---

## 4. Immediate corollaries (same proof)

* **(Coefficient \(c>0\).)** If \(\varphi(u)=c|u|^p/p\) with \(c>0\) (the
  symmetric homogeneous case of Corollary C of `smy54hzfw/m3`), the same proof,
  replacing \(u^q\) by \(c u^q\), gives
  \[
  \lim_{t\to\infty}t^\gamma u(t)=\left(\frac{u_0}{c\,\Gamma(1-\alpha)}
  \right)^{1/(p-1)} .
  \tag{4.1}
  \]
  Indeed all constants rescale by \(c\) in (1.2), (1.3); equivalently use the
  scaling in Corollary C of `smy54hzfw/m3`.
* **(\(\mathbb R^d\), radial.)** For \(\varphi(u)=|u|_2^p/p\) on \(\mathbb R^d\)
  and \(u_0\in\mathbb R^d\setminus\{0\}\), Theorem B of `smy54hzfw/m3` gives
  \(u(t)=v(t)u_0/|u_0|\) with \(v\) the scalar solution of initial value
  \(|u_0|\). Hence
  \[
  \lim_{t\to\infty}t^{\alpha/(p-1)}|u(t)|
  =\left(\frac{|u_0|}{\Gamma(1-\alpha)}\right)^{1/(p-1)} .
  \tag{4.2}
  \]

These corollaries are consequences of the same argument and contain no
additional analysis.

---

## 5. What is new, what is archived, what is not claimed

**Archived inputs (not reproved).** All of (A1)--(A5) above, i.e. existence,
uniqueness, positivity, monotonicity, \(AC\)-regularity, the upper order bound
\(u\le C_*t^{-\gamma}\), the exact identity (1.2), and the lower liminf bound
(1.3), are taken from `smy54hzfw/m3` (and the archived references inside it).
The case \(p=2\) exact Mittag--Leffler tail is also archived there.

**Proved here (new).** Lemmas 1 and 2, Theorem 1 (the full limit (0.4) for every
\(p>1\), including \(p\ne2\)), and the short corollaries (4.1)--(4.2). The key
new point is the strict excess integral (2.3)--(2.5): a hypothetical upward
excursion \(L=\limsup w>C\) is incompatible with monotonicity of \(u\) and the
known liminf \(C\), because monotonicity forces the lower bound (2.8) on the
recent past and hence forces the excess integral to be nonpositive, whereas at
\(c=C\) it is strictly positive.

**Not claimed.** No rate of convergence of \(t^\gamma u(t)\) to \(C\), no
second-order asymptotic expansion, and no uniformity in \(\alpha\) or \(p\) is
claimed. Nothing is claimed here for general lower-semicontinuous convex
potentials with polynomial growth that are not homogeneous powers, for nonzero
forcing, for moving-set sweeping, for non-symmetric potentials acting on
negative values, for orders \(\alpha\ge1\), or for general Sonine kernels.
The numerical checks below are consistent with (0.4) but are not part of the
proof. No claim of priority in the external literature is made; the result
settles the open item stated in `smy54hzfw/m3`.

---

## 6. Deterministic verification

The file `verify.py` in this directory contains a deterministic verification
script (fixed grids, no randomness). It checks:

* **V1** the Beta identity (1.4) and the convolution identity (1.5) to high
  precision on a grid of \(\alpha\);
* **V2** the strict positivity (2.4) of the excess integral and the
  monotonicity-in-\(c\) selection (2.5) on a grid of \((\alpha,q,L/C)\);
* **V3** the decay of the truncation error
  \(\int_0^T(t-s)^{\alpha-1}s^{-\alpha}ds\) used in Lemma 1;
* **V4** the exact \(p=2\), \(\alpha=1/2\) Mittag--Leffler solution
  \(u(t)=e^t\operatorname{erfc}(\sqrt t)\): convergence
  \(t^{1/2}u(t)\to 1/\sqrt\pi=C\) and the archived identity (1.2);
* **V5** an L1 implicit discretization of (0.3) on a fixed grid of ten
  \((\alpha,p)\) pairs (including \(p<2\), \(p>2\), \(p<1+\alpha\) and
  \(p>1+\alpha\)): positivity, monotonicity, archived upper bound, archived
  lower bound (1.2), and convergence of \(t^\gamma u(t)\) to the predicted
  constant \(C\) as \(t\) increases;
* **V6** the log-log slope of \(u\) at large time agrees with \(-\gamma\).

The saved output is in `verify_output.txt` and ends with
`ALL CHECKS PASSED`.
