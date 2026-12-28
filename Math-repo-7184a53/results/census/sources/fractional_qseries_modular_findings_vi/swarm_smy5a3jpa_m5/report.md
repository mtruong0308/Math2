# Twisted Epstein zeta values on the square torus beyond the two half-twists: exact evaluations at the 3- and 4-torsion twists, and the dimension-four all-half twist

**Member:** `m5` (swarm `smy5a3jpa`, direction `d7`).
**Topic:** the open point of archive `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m2/report.md`,
§5, third bullet:

> *"Rational or complex twist $E_\alpha(w)$ in $d\ge2$ beyond the two half-twists of the
> square torus; no general closed form is claimed."*

**Status.** All statements below are unconditional. The archived results that are used are
quoted by exact path and equation number in `sources.md`; everything else is proved here.
No literature-priority claim is made. Deterministic numerical corroboration is in
`verify.py` / `verify_output.txt` (last line `ALL CHECKS PASSED`); the proof is in the text.

---

## 0. Setting and results

Identify $\mathbb Z^2$ with the Gaussian integers $\mathbb Z[i]$ by
$m=(m_1,m_2)\leftrightarrow z=m_1+im_2$, so that $|m|^2=N(z)=m_1^2+m_2^2$ and
$|m|^{-w}=N(z)^{-w/2}$. For $\alpha=(\alpha_1,\alpha_2)\in(\mathbb R/\mathbb Z)^2$ put
\[
  \chi_\alpha(z):=\exp\bigl(2\pi i(\alpha_1 m_1+\alpha_2 m_2)\bigr),
  \qquad
  E_\alpha(w):=\sum_{z\in\mathbb Z[i]\setminus\{0\}}\chi_\alpha(z)\,|z|^{-w},
  \qquad \operatorname{Re}w>2,
\tag{0.1}
\]
the twisted Epstein zeta function of the square lattice with additive twist $\alpha$
(archive `smy4wuytj_m2`, (0.2) with $d=2$). Throughout
\[
  s:=\tfrac w2,\qquad
  \beta(s)=L(s,\chi_{-4}),\qquad
  \chi_{-3}=\Bigl(\frac{\cdot}{3}\Bigr),\quad
  \chi_8=\Bigl(\frac 2\cdot\Bigr),\quad
  \chi_{-8}=\chi_8\chi_{-4},\quad
  \chi_{12}=\chi_{-3}\chi_{-4},
\tag{0.2}
\]
are the Riemann zeta function and the indicated primitive Dirichlet $L$-functions
(conductors $4,3,8,8,12$). We write $E_\alpha(2s)$ for $E_\alpha(w)$ with $w=2s$.

The two *half-twists* $\alpha=(\tfrac12,\tfrac12)$ and $(\tfrac12,0)$ were evaluated in the
archive (`smy4wuytj_m2`, Theorem 2.2, (2.5) and (2.7)):
\[
  E_{(1/2,1/2)}(2s)=4\bigl(2^{1-s}-1\bigr)\zeta(s)\beta(s),
  \qquad
  E_{(1/2,0)}(2s)=2^{-s}E_{(1/2,1/2)}(2s).
\tag{0.3}
\]
We settle the next two levels, the twists of exact order $3$ and $4$, and we exhibit the
general mechanism.

### Theorem 1 (3-torsion twists)
For $w=2s\in\mathbb C$ (both sides entire in $s$),
\[
  E_{(1/3,0)}(2s)
   =-\frac12\,\zeta(s)\beta(s)+\frac92\,9^{-s}\,\zeta(s)\beta(s)
     +\frac32\,L(s,\chi_{-3})\,L(s,\chi_{12}),
\tag{T1}
\]
\[
  E_{(1/3,1/3)}(2s)
   =-\frac12\,\zeta(s)\beta(s)+\frac92\,9^{-s}\,\zeta(s)\beta(s)
     -\frac32\,L(s,\chi_{-3})\,L(s,\chi_{12}).
\tag{T2}
\]
In particular
\[
  E_{(1/3,0)}(2s)+E_{(1/3,1/3)}(2s)=\bigl(9^{1-s}-1\bigr)\zeta(s)\beta(s),
  \qquad
  E_{(1/3,0)}(2s)-E_{(1/3,1/3)}(2s)=3\,L(s,\chi_{-3})L(s,\chi_{12}).
\tag{0.4}
\]

### Theorem 2 (4-torsion twists)
For $w=2s\in\mathbb C$,
\[
  E_{(1/4,0)}(2s)
   =2\,L(s,\chi_{8})L(s,\chi_{-8})+2^{-3s}E_{(1/2,1/2)}(2s),
\tag{T3}
\]
\[
  E_{(1/2,1/4)}(2s)
   =-2\,L(s,\chi_{8})L(s,\chi_{-8})+2^{-3s}E_{(1/2,1/2)}(2s),
\tag{T4}
\]
\[
  E_{(1/4,1/4)}(2s)=2^{-2s}E_{(1/2,1/2)}(2s).
\tag{T5}
\]
Here $E_{(1/2,1/2)}$ is the archived quantity (0.3).

### Theorem 3 (completeness of the list)
The symmetries
\[
  E_{-\alpha}(w)=\overline{E_\alpha(w)}=E_\alpha(w)\quad(\alpha\in\mathbb R^2),
  \qquad
  E_{(\alpha_1,\alpha_2)}(w)=E_{(\alpha_2,-\alpha_1)}(w)
\tag{0.5}
\]
(proved in Lemma 2) partition the $24$ twists in $(3^{-1}\mathbb Z/\mathbb Z)^2\cup
(4^{-1}\mathbb Z/\mathbb Z)^2$ into the trivial twist and exactly seven orbits:
\[
\begin{array}{lll}
\{(1,0),(2,0),(0,1),(0,2)\}/3, & \{(1,1),(1,2),(2,1),(2,2)\}/3, &
\{(1,0),(3,0),(0,1),(0,3)\}/4,\\
\{(1,1),(1,3),(3,1),(3,3)\}/4, &
\{(1,2),(2,1),(2,3),(3,2)\}/4, &
\{(2,0),(0,2)\}/4,\quad \{(2,2)\}/4 .
\end{array}
\]
They are represented by $(1/3,0)$, $(1/3,1/3)$, $(1/4,0)$, $(1/4,1/4)$, $(1/2,1/4)$ (new,
Theorems 1–2) and $(1/2,1/2)$, $(1/2,0)$ (archived, (0.3)). Hence Theorems 1–2 together
with (0.3) determine $E_\alpha(w)$ in closed form for **all $23$ nonzero twists of order
dividing $3$ or $4$**.

### Theorem 4 (general twist formula; the mechanism behind Theorems 1–3)
Let $N\ge1$, $\alpha\in(N^{-1}\mathbb Z/\mathbb Z)^2\setminus\{0\}$,
$G_N=(\mathbb Z[i]/N)^\times$ and let $U=\{1,-1,i,-i\}\subset G_N$ be the image of the
units. For $\psi\in\widehat{G_N}$ put
\[
  c_\psi(\alpha):=|G_N|^{-1}\sum_{x\in G_N}\chi_\alpha(x)\,\overline{\psi(x)},
  \qquad
  L_M(s,\psi):=\prod_{P\nmid M}\bigl(1-\psi(P)N(P)^{-s}\bigr)^{-1},
\tag{0.6}
\]
the product being over the prime ideals of $\mathbb Z[i]$ not dividing $(M)$, with
$\psi(P):=\psi(\pi \bmod M)$ for a generator $\pi$ of $P$ (well defined for
$\psi\in\widehat{G_M}$ with $\psi|_U\equiv1$); we write $L(s,\psi):=L_N(s,\psi)$ in
(0.7). Then for $\operatorname{Re}s>1$:
\[
  \sum_{\substack{z\in\mathbb Z[i]\\ (z,N)=1}}\chi_\alpha(z)\,|z|^{-2s}
   =4\sum_{\substack{\psi\in\widehat{G_N}\\ \psi|_U\equiv 1}}
        c_\psi(\alpha)\,L(s,\psi),
\tag{0.7}
\]
and, more generally, for every $N\ge1$
\[
  E_\alpha(2s)\;=\;\sum_{d\mid (N)}|d_0|^{-2s}\cdot
     4\!\!\sum_{\substack{\psi\in\widehat{G_{N_d}}\\ \psi|_U\equiv1}}\!\!
        c_\psi(\alpha_d)\,L_{N_d}(s,\psi),
\tag{0.8}
\]
where the sum runs over the finitely many ideals $d\mid(N)$ with chosen generators
$d_0\in\mathbb Z[i]$, $N_d=\prod_{P:\,v_P(d)<v_P(N)}P$, and $\alpha_d$ is defined by
$\chi_\alpha(d_0 z)=\chi_{\alpha_d}(z)$. In particular **every rational twist on the
square torus is an explicit finite $\mathbb Q(\zeta_N)$-linear combination of Hecke
$L$-functions of $\mathbb Q(i)$ attached to finite-order characters of conductor dividing
$N$**; all these $L$-functions are Euler products, and for $N=3$, $4$ only the two
characters $1$ and $\chi_{-3}\circ N$, resp.\ $1$ and $\chi_8\circ N$, occur.

### Theorem 5 (dimension four: the all-half twist)
For $w=2s\in\mathbb C$,
\[
  E^{(4)}_{(1/2,1/2,1/2,1/2)}(w)
   :=\sum_{m\in\mathbb Z^4\setminus\{0\}}(-1)^{m_1+m_2+m_3+m_4}|m|^{-w}
   =8\bigl(1-2^{1-s}\bigr)\bigl(2^{2-s}-1\bigr)\zeta(s)\zeta(s-1),
\tag{T6}
\]
both sides entire.

### Theorem 6 (special values at $w=2$)
\[
\begin{aligned}
  E_{(1/3,0)}(2)&=-\frac{\pi}{4}\log 3+\frac{\pi}{6}\log\bigl(2+\sqrt3\bigr),&
  E_{(1/3,1/3)}(2)&=-\frac{\pi}{4}\log 3-\frac{\pi}{6}\log\bigl(2+\sqrt3\bigr),\\
  E_{(1/4,0)}(2)&=\frac{\pi}{2}\log\bigl(1+\sqrt2\bigr)-\frac{\pi}{8}\log 2,&
  E_{(1/2,1/4)}(2)&=-\frac{\pi}{2}\log\bigl(1+\sqrt2\bigr)-\frac{\pi}{8}\log 2,\\
  E_{(1/4,1/4)}(2)&=-\frac{\pi}{4}\log 2,&
  E_{(1/2,1/2)}(2)&=-\pi\log 2,\qquad
  E_{(1/2,0)}(2)=-\frac{\pi}{2}\log 2 .
\end{aligned}
\tag{0.9}
\]
Moreover each of the seven closed forms gives $E_\alpha(0)=-1$ and, termwise by trivial
zeros of $\zeta,\beta,L(\cdot,\chi)$, $E_\alpha(-2k)=0$ for $k\ge1$, in agreement with the
universal values of the archive (`smy4wuytj_m2`, Theorem 1.3, (1.18)).

### Proposition 7 (obstruction to Euler products)
Write $E_\alpha(2s)=\sum_{n\ge1}c_\alpha(n)\,n^{-s}$ with
$c_\alpha(n)=\sum_{N(z)=n}\chi_\alpha(z)$. Among the $23$ nonzero twists of order $3$ or
$4$, the normalized coefficient sequence $n\mapsto c_\alpha(n)/c_\alpha(1)$ is
multiplicative (equivalently $E_\alpha$ is, up to a constant, an Euler product) **only for
$\alpha\equiv(\tfrac12,\tfrac12)$**. Explicit coprime witness pairs for the new orbits:
\[
\begin{array}{c|cccc}
\alpha & c(1)&c(2),c(5),c(10) & c(5),c(8),c(40)&\text{verdict for }(m,n)\\ \hline
(1/3,0)   & 1  & -2,\,-4,\,2  &   & c(2)c(5)=8\neq c(1)c(10)=2 \\
(1/3,1/3) & -2 & 1,\,2,\,-4   &   & c(2)c(5)=2\neq c(1)c(10)=8 \\
(1/4,0)   & 2  &              & -4,\,-4,\,-8 & c(5)c(8)=16\neq c(1)c(40)=-16\\
(1/2,1/4) & -2 &             & 4,\,-4,\,-8  & c(5)c(8)=-16\neq c(1)c(40)=16\\
(1/4,1/4) & 0  &              &   & c(1)=0\Rightarrow\text{no Euler product}\\
(1/2,0)   & 0  &              &   & c(1)=0\Rightarrow\text{no Euler product}.
\end{array}
\]
For $\alpha=(\tfrac12,\tfrac12)$ one has $c_\alpha(n)=(-1)^nr_2(n)
=-4\,(-1)^{n+1}(\chi_{-4}*1)(n)$, which is $-4$ times a multiplicative function, and
(0.3) is indeed an Euler product up to the constant $-4$.

---

## 1. Elementary identities

**Lemma 1 (Mellin representation).** *For $\operatorname{Re}s>1$ and
$\alpha\in(\mathbb R/\mathbb Z)^2$,*
\[
  E_\alpha(2s)=\frac{\pi^s}{\Gamma(s)}\int_0^\infty u^{s-1}\bigl(\theta_\alpha(u)-1\bigr)\,du,
  \qquad
  \theta_\alpha(u):=\sum_{z\in\mathbb Z[i]}\chi_\alpha(z)e^{-\pi u|z|^2},
\tag{1.1}
\]
*and (this is the archived Poisson identity `smy4wuytj_m2` (1.15) in $d=2$, after the
substitution $n\mapsto-n$)*
\[
  \theta_\alpha(u)=u^{-1}\sum_{k\in\mathbb Z[i]}e^{-\pi|k+\alpha|^2/u},
  \qquad u>0 .
\tag{1.2}
\]
*The right-hand side of (1.1) extends (via (1.2)) to an entire function of $s$ and equals
$E_\alpha(2s)$ for all $s\in\mathbb C$; this is the representation underlying the archived
Theorem 1.3, and it is used in `verify.py` for the numerical evaluation of $E_\alpha(2s)$.*

*Proof.* For $\operatorname{Re}s>1$, absolute convergence allows termwise integration:
$\int_0^\infty u^{s-1}e^{-\pi u|z|^2}du=\Gamma(s)(\pi|z|^2)^{-s}$. For (1.2) see archive
(1.15). The entire continuation is the archived Theorem 1.3; splitting (1.1) at
$u=1$ and inserting (1.2) on $(0,1)$ gives the absolutely convergent
incomplete-gamma representation used in `verify.py`. $\square$

**Lemma 2 (symmetries).** *For every $\alpha\in\mathbb R^2$ and every $w$,*
\[
  E_{-\alpha}(w)=\overline{E_\alpha(w)}=E_\alpha(w),
  \qquad
  E_{\alpha}(w)=E_{(\alpha_2,-\alpha_1)}(w).
\tag{1.3}
\]
*In particular $E_\alpha(w)\in\mathbb R$.*

*Proof.* $z\mapsto-z$ maps $\mathbb Z[i]$ bijectively onto itself and
$\chi_\alpha(-z)=\overline{\chi_\alpha(z)}$, while $|{-z}|=|z|$; pairing $z$ with $-z$
shows that $E_\alpha(w)$ is real (for $\operatorname{Re}w>2$, and by continuation). With
$z=m_1+im_2$, $iz=-m_2+im_1$, hence
$\chi_\alpha(iz)=e^{2\pi i(\alpha_2m_1-\alpha_1m_2)}
=\chi_{(\alpha_2,-\alpha_1)}(z)$; the map $z\mapsto iz$ is a bijection of
$\mathbb Z[i]\setminus\{0\}$ preserving $|z|$. $\square$

**Lemma 3 (Dirichlet series).** *For $\operatorname{Re}s>1$,*
\[
  E_\alpha(2s)=\sum_{n\ge1}c_\alpha(n)\,n^{-s},
  \qquad c_\alpha(n):=\sum_{\substack{z\in\mathbb Z[i]\\ N(z)=n}}\chi_\alpha(z),
\tag{1.4}
\]
*and $|c_\alpha(n)|\le r_2(n)=4\sum_{d\mid n}\chi_{-4}(d)=O_\varepsilon(n^\varepsilon)$
(archive `smy4wuytj_m2`, (2.8)).*

*Proof.* Insert $|z|^{-2s}=N(z)^{-s}$ into (0.1) and group by $N(z)=n$. $\square$

---

## 2. Coprime sums and the general formula

For $N\ge1$ we write $(z,N)=1$ if $z$ is invertible modulo $N$, and
$G_N:=(\mathbb Z[i]/N)^\times$; $U$ denotes the image of $\{\pm1,\pm i\}$ in $G_N$.
If $N\alpha\in\mathbb Z^2$ then $\chi_\alpha(z+Nw)=\chi_\alpha(z)$, so $\chi_\alpha$ (and
the characters of $G_N$) are functions on $\mathbb Z[i]/N$; for $x\in G_N$ we write
$\chi_\alpha(x)$ for $\chi_\alpha$ evaluated at any lift.

**Lemma 4 (character decomposition of coprime sums).** *Let $N\ge1$,
$\alpha\in(N^{-1}\mathbb Z/\mathbb Z)^2$. Then for $\operatorname{Re}s>1$:*
\[
  \sum_{\substack{z\in\mathbb Z[i]\\ (z,N)=1}}\psi(z)\,|z|^{-2s}
  = \begin{cases}
       4\,L(s,\psi), & \psi|_U\equiv1,\\[1mm]
       0,            & \psi|_U\not\equiv1,
    \end{cases}
  \qquad \psi\in\widehat{G_N},
\tag{2.1}
\]
*with $L(s,\psi)$ as in (0.6) for $\psi|_U\equiv1$; consequently*
\[
  \sum_{\substack{z\in\mathbb Z[i]\\ (z,N)=1}}\chi_\alpha(z)\,|z|^{-2s}
   =4\sum_{\substack{\psi\in\widehat{G_N}\\ \psi|_U\equiv1}}
        c_\psi(\alpha)\,L(s,\psi),
\tag{2.2}
\]
*where $c_\psi(\alpha)$ is defined in (0.6). Both sides of (2.2) are absolutely convergent
for $\operatorname{Re}s>1$.*

*Proof.* If $\psi|_U\not\equiv1$, choose a unit $u\in\{\pm1,\pm i\}$ with $\psi(u)\ne1$;
the substitution $z\mapsto uz$ is a bijection of $\{z:(z,N)=1\}$ with $|uz|=|z|$ and
$\psi(uz)=\psi(u)\psi(z)$, so the left-hand side $S$ satisfies $S=\psi(u)^{-1}S$, hence
$S=0$. If $\psi|_U\equiv1$, then $\psi(z)$ depends only on the principal ideal $(z)$, so
$\psi$ induces a function $\psi$ on the ideals coprime to $N$ and
\[
  \sum_{\substack{z:(z,N)=1}}\psi(z)|z|^{-2s}
   =\Bigl(\sum_{u\in U}\psi(u)\Bigr)\sum_{\substack{A\subset\mathbb Z[i]\\ (A,N)=1}}\psi(A)N(A)^{-s}
   =4\,L(s,\psi),
\]
because each ideal $A$ coprime to $N$ has exactly the four generators $\pm z,\pm iz$, all
coprime to $N$ and all carrying the same $\psi$-value. Unique factorization in the PID
$\mathbb Z[i]$ gives $L(s,\psi)=\prod_{P\nmid N}(1-\psi(P)N(P)^{-s})^{-1}$, absolutely
convergent for $\operatorname{Re}s>1$. Finally, Fourier inversion on the finite abelian
group $G_N$ gives $\chi_\alpha(x)=\sum_{\psi\in\widehat{G_N}}c_\psi(\alpha)\psi(x)$ for
$x\in G_N$; inserting it into the left-hand side of (2.2) and using (2.1) yields (2.2). $\square$

**Lemma 5 (layer decomposition).**
(i) *Let $N\ge1$, $\alpha\in(N^{-1}\mathbb Z/\mathbb Z)^2$. Then for
$\operatorname{Re}s>1$,*
\[
  E_\alpha(2s)=4\sum_{\substack{\psi\in\widehat{G_N}\\ \psi|_U\equiv1}}
        c_\psi(\alpha)\,L(s,\psi)
   + \sum_{\substack{z\in\mathbb Z[i]\setminus\{0\}\\ (z,N)\ne1}}\chi_\alpha(z)|z|^{-2s}.
\tag{2.3}
\]
(ii) *For $N=3$ (3 is inert in $\mathbb Z[i]$) and $\alpha\in(3^{-1}\mathbb Z/\mathbb Z)^2$:*
\[
  \sum_{\substack{z\ne0\\ (z,3)\ne1}}\chi_\alpha(z)|z|^{-2s}
   =9^{-s}\sum_{w\ne0}|w|^{-2s}=4\cdot9^{-s}\zeta(s)\beta(s).
\tag{2.4}
\]
(iii) *For $N=4$ (so $(1+i)$ is the only prime ideal dividing $4$) and
$\alpha\in(4^{-1}\mathbb Z/\mathbb Z)^2$, with $\alpha':=(\alpha_1+\alpha_2,\,
\alpha_2-\alpha_1)$:*
\[
  \sum_{\substack{z\ne0\\ (z,4)\ne1}}\chi_\alpha(z)|z|^{-2s}
   =2^{-s}E_{\alpha'}(2s).
\tag{2.5}
\]

*Proof.* (i) is (2.2) combined with $E_\alpha(2s)=\sum_{(z,N)=1}+\sum_{(z,N)\ne1}$.
(ii) Since $3$ is prime in $\mathbb Z[i]$, $(z,3)\ne1\iff 3\mid z$; write $z=3w$. Because
$3\alpha\in\mathbb Z^2$, $\chi_\alpha(3w)=\chi_\alpha(0)=1$, and
$|3w|^{-2s}=9^{-s}|w|^{-2s}$. Moreover
$\sum_{w\ne0}|w|^{-2s}=\sum_{n\ge1}r_2(n)n^{-s}=4\zeta(s)\beta(s)$ by the
two-squares formula $r_2(n)=4\sum_{d\mid n}\chi_{-4}(d)$ (archive (2.8)).
(iii) Since $4=-\,(1+i)^4$, a Gaussian integer is coprime to $4$ iff $(1+i)\nmid z$;
write $z=(1+i)w$. For $w=m+il$ one has $(1+i)w=(m-l)+i(m+l)$, so
\[
  \chi_\alpha\bigl((1+i)w\bigr)
   =e^{2\pi i(\alpha_1(m-l)+\alpha_2(m+l))}
   =e^{2\pi i((\alpha_1+\alpha_2)m+(\alpha_2-\alpha_1)l)}
   =\chi_{\alpha'}(w),
\]
and $|(1+i)w|^{-2s}=(\sqrt2)^{-2s}|w|^{-2s}=2^{-s}|w|^{-2s}$. $\square$

**Proof of Theorem 4.** Formula (0.7) is (2.2). For (0.8), let $P_1,\dots,P_r$ be the
prime ideals dividing $(N)$ and $e_j=v_{P_j}(N)$. For $z\ne0$ put
$g(z):=\prod_j P_j^{\min(v_{P_j}(z),e_j)}$, an ideal dividing $(N)$. Then
$\mathbb Z[i]\setminus\{0\}$ is the disjoint union of the sets
$S_d=\{z\ne0:g(z)=d\}$, $d\mid(N)$. Fix a generator $d_0$ of $d$ and write $z=d_0w$;
then $v_{P_j}(w)=0$ for every $j$ with $v_{P_j}(d)<e_j$ and $v_{P_j}(w)$ arbitrary
otherwise, that is $(z\in S_d)\iff (w,N_d)=1$ with $N_d=\prod_{j:\,v_{P_j}(d)<v_{P_j}(N)}P_j$.
Hence
\[
  E_\alpha(2s)=\sum_{d\mid(N)}\ \sum_{(w,N_d)=1}\chi_\alpha(d_0w)\,|d_0w|^{-2s}
   =\sum_{d\mid(N)}|d_0|^{-2s}\sum_{(w,N_d)=1}\chi_{\alpha_d}(w)|w|^{-2s},
\]
and (2.2) applied with $N=N_d$ gives (0.8). Here $\alpha_d\in(N^{-1}\mathbb Z/\mathbb Z)^2$
(because $\alpha\mapsto\alpha_d$ is a $\mathbb Z$-linear map on $(\mathbb Q/\mathbb Z)^2$)
and $N_d\mid N$ implies $N_d\alpha_d\in\mathbb Z^2$, so Lemma 4 applies. $\square$

---

## 3. The two character tables and the Euler products

### 3.1 The modulus $3$

Since $3\equiv3\pmod4$, $3$ is inert in $\mathbb Z[i]$ and
$\mathbb Z[i]/3\cong\mathbb F_9$; hence $G_3=\mathbb F_9^\times$ is cyclic of order $8$.
The units $U=\{\pm1,\pm i\}$ form the subgroup $\langle i\rangle=\{1,2,i,2i\}$ of order
$4$. Therefore exactly two characters of $G_3$ are trivial on $U$: the trivial character
$1$ and the character
\[
  \psi_1(z):=\chi_{-3}\bigl(N(z)\bigr)\qquad(z\in G_3).
\tag{3.1}
\]
Indeed $\psi_1$ is a homomorphism ($N$ is multiplicative), trivial on units
($N(\pm1)=N(\pm i)=1$, $\chi_{-3}(1)=1$) and nontrivial
($\psi_1(1+i)=\chi_{-3}(2)=-1$); since $|G_3/U|=2$, it is the unique nontrivial one.

**Fourier coefficients of $\chi_\alpha$ on $G_3$.** Using
$\chi_\alpha(x)=e^{2\pi i(\alpha_1a+\alpha_2b)/3}$ for $x=a+bi$ and
$G_3=\{1,2,i,2i,1+i,1+2i,2+i,2+2i\}$ (the nine residue classes modulo $3$ with the zero
class removed), and writing $\omega=e^{2\pi i/3}$:
\[
\begin{array}{c|cccccccc}
x&1&2&i&2i&1+i&1+2i&2+i&2+2i\\ \hline
\chi_{(1/3,0)}(x)&\omega&\omega^2&1&1&\omega&\omega&\omega^2&\omega^2\\
\chi_{(1/3,1/3)}(x)&\omega&\omega^2&\omega&\omega^2&\omega^2&1&1&\omega\\
\psi_1(x)&1&1&1&1&-1&-1&-1&-1
\end{array}
\]
Summing, with $\omega+\omega^2=-1$:
\[
  c_1\bigl((1/3,0)\bigr)=-\frac18,\quad c_{\psi_1}\bigl((1/3,0)\bigr)=\frac38,
  \qquad
  c_1\bigl((1/3,1/3)\bigr)=-\frac18,\quad c_{\psi_1}\bigl((1/3,1/3)\bigr)=-\frac38.
\tag{3.2}
\]
(These numbers are recomputed exactly in `verify.py`, Part 3.)

**Euler products.** For the trivial character, the Dedekind zeta of $\mathbb Q(i)$ is
$\zeta(s)\beta(s)$ (from $r_2(n)=4\sum_{d\mid n}\chi_{-4}(d)$, i.e.
$\sum_{A}N(A)^{-s}=\frac14\sum_{z\ne0}|z|^{-2s}=\zeta(s)\beta(s)$), and the only prime
ideal above $3$ is $(3)$ with norm $9$; hence
\[
  L(s,1)=\zeta(s)\beta(s)\bigl(1-9^{-s}\bigr).
\tag{3.3}
\]
Next we claim
\[
  L(s,\psi_1)=L(s,\chi_{-3})\,L(s,\chi_{12}).
\tag{3.4}
\]
Both sides are Euler products; it suffices to compare the local factor at each rational
prime $p$ (the factor at $p$ of the left side is the product over prime ideals above $p$;
recall $2$ ramifies, $2=-i(1+i)^2$, and $N(1+i)=2$):
* $p=3$: no factor on either side ( $3\mid N=3$ and $\chi_{-3}(3)=\chi_{12}(3)=0$ ).
* $p=2$: the only prime ideal above $2$ is $(1+i)$ with $N=2$ and
  $\psi_1(1+i)=\chi_{-3}(2)=-1$, giving $(1+2^{-s})^{-1}$; on the right
  $\chi_{-3}(2)=-1$ gives $(1+2^{-s})^{-1}$ and $\chi_{12}(2)=0$ gives $1$.
* $p\equiv1\ (4)$: $p=\pi\bar\pi$ splits, $N(\pi)=N(\bar\pi)=p$, and
  $\psi_1(\pi)=\psi_1(\bar\pi)=\chi_{-3}(p)$, giving $(1-\chi_{-3}(p)p^{-s})^{-2}$; on
  the right $\chi_{12}(p)=\chi_{-3}(p)\chi_{-4}(p)=\chi_{-3}(p)$ because
  $\chi_{-4}(p)=1$, hence again $(1-\chi_{-3}(p)p^{-s})^{-2}$.
* $p\equiv3\ (4)$, $p\ne3$: $p$ is inert, the only prime ideal is $(p)$ with $N(p)=p^2$
  and $\psi_1(p)=\chi_{-3}(p^2)=1$, giving $(1-p^{-2s})^{-1}$; on the right
  $\chi_{-4}(p)=-1$, so $\chi_{12}(p)=-\chi_{-3}(p)$ and the product of the two local
  factors is $(1-\chi_{-3}(p)p^{-s})^{-1}(1+\chi_{-3}(p)p^{-s})^{-1}=(1-p^{-2s})^{-1}$.
This proves (3.4).

### 3.2 The modulus $4$

$G_4=(\mathbb Z[i]/4)^\times$ consists of the residue classes $a+bi$ with $a+b$ odd (the
condition $(1+i)\nmid z$), hence has order $8$; the units form $U=\{1,3,i,3i\}$ of order
$4$, so again exactly two characters of $G_4$ are trivial on $U$: the trivial character and
\[
  \psi_0(z):=\chi_8\bigl(N(z)\bigr)\qquad(z\in G_4),
\tag{3.5}
\]
which is a homomorphism, trivial on units ($N(1)=N(i)=1$, $N(3)=N(3i)=9\equiv1\pmod 8$,
$\chi_8(1)=\chi_8(9)=1$) and nontrivial ($\psi_0(1+2i)=\chi_8(5)=-1$). Note that
$N(z)=a^2+b^2\bmod 8$ depends only on $z\bmod 4$, so (3.5) is well defined.

**Fourier coefficients on $G_4$.** With $G_4=\{1,3,i,3i,1+2i,3+2i,2+i,2+3i\}$ and
$\zeta_4=i$:
\[
\begin{array}{c|cccccccc}
x&1&3&i&3i&1+2i&3+2i&2+i&2+3i\\ \hline
\chi_{(1/4,0)}(x)&i&-i&1&1&i&-i&-1&-1\\
\chi_{(1/2,1/4)}(x)&-1&-1&i&-i&1&1&i&-i\\
\chi_{(1/4,1/4)}(x)&i&-i&i&-i&-i&i&-i&i\\
\psi_0(x)&1&1&1&1&-1&-1&-1&-1
\end{array}
\]
Summing:
\[
\begin{aligned}
 c_1\bigl((1/4,0)\bigr)&=0,& c_{\psi_0}\bigl((1/4,0)\bigr)&=\tfrac12,\\
 c_1\bigl((1/2,1/4)\bigr)&=0,& c_{\psi_0}\bigl((1/2,1/4)\bigr)&=-\tfrac12,\\
 c_1\bigl((1/4,1/4)\bigr)&=0,& c_{\psi_0}\bigl((1/4,1/4)\bigr)&=0.
\end{aligned}
\tag{3.6}
\]
**Euler products.** As above, the only prime ideal above $2$ is $(1+i)$ with norm $2$, so
\[
  L(s,1)=\zeta(s)\beta(s)\bigl(1-2^{-s}\bigr),
\tag{3.7}
\]
and
\[
  L(s,\psi_0)=L(s,\chi_8)\,L(s,\chi_{-8}).
\tag{3.8}
\]
Indeed, comparing local factors at a rational prime $p$: for $p=2$ neither side has a
factor ($2\mid N=4$, $\chi_8(2)=\chi_{-8}(2)=0$); for $p\equiv1\ (4)$ split we get
$(1-\chi_8(p)p^{-s})^{-2}$ on both sides because $\chi_{-8}(p)=\chi_8(p)\chi_{-4}(p)
=\chi_8(p)$; for $p\equiv3\ (4)$ inert we get $(1-p^{-2s})^{-1}$ on both sides because
$\psi_0(p)=\chi_8(p^2)=1$ and $\chi_{-8}(p)=-\chi_8(p)$. $\square$

---

## 4. Proofs of Theorems 1, 2, 3

### 4.1 Theorem 1

By (2.3), (2.4) with $N=3$ and (3.2),
\[
  E_\alpha(2s)=4\bigl[c_1(\alpha)L(s,1)+c_{\psi_1}(\alpha)L(s,\psi_1)\bigr]
     +4\cdot 9^{-s}\zeta(s)\beta(s)
\]
for $\operatorname{Re}s>1$ (absolutely convergent sums). For $\alpha=(1/3,0)$ this gives,
using (3.3)–(3.4),
\[
  E_{(1/3,0)}(2s)
   =4\Bigl[-\tfrac18\zeta\beta(1-9^{-s})+\tfrac38 L(s,\chi_{-3})L(s,\chi_{12})\Bigr]
     +4\cdot9^{-s}\zeta\beta
   =-\tfrac12\zeta\beta+\tfrac92\,9^{-s}\zeta\beta+\tfrac32 L(s,\chi_{-3})L(s,\chi_{12}),
\]
which is (T1); the computation for $(1/3,1/3)$ is identical with $c_{\psi_1}=-\tfrac38$
and gives (T2). (0.4) follows by adding and subtracting.

*Analytic continuation.* Both sides of (T1)–(T2) are entire: the left side by the archived
Theorem 1.3 (`smy4wuytj_m2`) since $\alpha\notin\mathbb Z^2$; on the right side
$L(s,\chi_{-3})$ and $L(s,\chi_{12})$ are entire Dirichlet $L$-functions of nonprincipal
characters, and the only possible pole, that of $\zeta(s)$ at $s=1$, is cancelled because
$-\tfrac12+\tfrac92\,9^{-1}=0$. Since the identity holds for $\operatorname{Re}s>1$, it
holds for all $s$ by analytic continuation. $\square$

### 4.2 Theorem 2

We first record the rescaling identity
\[
  E_{(1/4,1/4)}(2s)=2^{-2s}E_{(1/2,1/2)}(2s).
\tag{4.1}
\]
*Proof.* For $q=e^{\pi i\tau}$, $\sum_{m\in\mathbb Z}i^mq^{m^2}
=\sum_{m\ \mathrm{even}}i^mq^{m^2}$ (the odd terms cancel in the pairs
$m\leftrightarrow-m$), $=\sum_{k\in\mathbb Z}(-1)^kq^{4k^2}=\theta_4(4\tau)$ in the
notation of the archive (2.1). Hence, using
$\theta_{1/2}(\tau)=\sum_m(-1)^mq^{m^2}=\theta_4(\tau)$,
\[
  \sum_{z\in\mathbb Z[i]}i^{m_1+m_2}q^{|z|^2}=\theta_4(4\tau)^2
   =\sum_{z\in\mathbb Z[i]}(-1)^{m_1+m_2}q^{4|z|^2}.
\]
Comparing coefficients of $q^n$: $c_{(1/4,1/4)}(n)=c_{(1/2,1/2)}(n/4)$ if $4\mid n$ and
$0$ otherwise. Inserting into (1.4) gives
$E_{(1/4,1/4)}(2s)=\sum_{4\mid n}c_{(1/2,1/2)}(n/4)n^{-s}=4^{-s}E_{(1/2,1/2)}(2s)$. $\square$

Now let $\alpha\in\{(1/4,0),(1/2,1/4),(1/4,1/4)\}$. By (2.3), (2.5) and (3.6),
\[
  E_\alpha(2s)=4c_{\psi_0}(\alpha)L(s,\psi_0)+2^{-s}E_{\alpha'}(2s),
  \qquad \alpha'=(\alpha_1+\alpha_2,\alpha_2-\alpha_1),
\tag{4.2}
\]
and by (3.8) the first term equals $\pm 2L(s,\chi_8)L(s,\chi_{-8})$
($+$ for $(1/4,0)$, $-$ for $(1/2,1/4)$, $0$ for $(1/4,1/4)$).

* $\alpha=(1/4,0)$: $\alpha'=(1/4,-1/4)\equiv(1/4,3/4)$. By Lemma 2 (applied to
  $(1/4,1/4)$, whose image under $(\alpha_1,\alpha_2)\mapsto(\alpha_2,-\alpha_1)$ is
  $(1/4,-1/4)$),
  $E_{\alpha'}=E_{(1/4,3/4)}=E_{(1/4,1/4)}$. Hence by (4.1)
  $2^{-s}E_{\alpha'}(2s)=2^{-s}\cdot2^{-2s}E_{(1/2,1/2)}(2s)=2^{-3s}E_{(1/2,1/2)}(2s)$,
  which is (T3).
* $\alpha=(1/2,1/4)$: $\alpha'=(3/4,-1/4)\equiv(3/4,3/4)=-(1/4,1/4)$, so
  $E_{\alpha'}=E_{(1/4,1/4)}$ by Lemma 2 and the same computation gives (T4).
* $\alpha=(1/4,1/4)$: $c_{\psi_0}=0$ and $\alpha'=(1/2,0)$, so
  $E_{(1/4,1/4)}(2s)=2^{-s}E_{(1/2,0)}(2s)=2^{-s}\cdot2^{-s}E_{(1/2,1/2)}(2s)$ by the
  archived (2.7); this is (T5) and agrees with (4.1).

Finally the right-hand sides are entire: $L(s,\chi_8)$, $L(s,\chi_{-8})$ are entire, and
$\bigl(2^{1-s}-1\bigr)\zeta(s)\beta(s)$ is entire (the zero of $2^{1-s}-1$ at $s=1$
cancels the pole of $\zeta$). Hence (T3)–(T5) hold for all $s$ by analytic continuation
from $\operatorname{Re}s>1$. $\square$

*Remark (case $N=2$; consistency with the archive).* The same mechanism with $N=2$
reproduces (0.3): $G_2=\{1,i\}$, only the trivial character is trivial on $U$, and
$c_1((1/2,1/2))=-1$, $c_1((1/2,0))=0$ (verify.py, Part 3), so (2.3), (2.5) give
$E_{(1/2,1/2)}=-4\zeta\beta(1-2^{-s})+4\cdot2^{-s}\zeta\beta
=4(2^{1-s}-1)\zeta\beta$ and $E_{(1/2,0)}=2^{-s}E_{(1/2,1/2)}$.

### 4.3 Theorem 3

Since $(\alpha_1,\alpha_2)\mapsto(\alpha_2,-\alpha_1)$ has order $4$ and commutes with
$\alpha\mapsto-\alpha$, direct enumeration in $(3^{-1}\mathbb Z/\mathbb Z)^2$ and
$(4^{-1}\mathbb Z/\mathbb Z)^2$ gives the five new orbits listed in Theorem 3 (sizes
$4,4$ for $N=3$ and $4,4,4$ for the order-$4$ twists) together with the two orbits
$\{(2,0),(0,2)\}/4$ and $\{(2,2)\}/4$ coming from the archived half-twists. Counting:
$(3^{-1}\mathbb Z/\mathbb Z)^2\cup(4^{-1}\mathbb Z/\mathbb Z)^2$ has
$9+16-1=24$ elements (the intersection is $\{0\}$), among them $23$ nonzero ones, and
$4+4+4+4+4+2+1=23$. The exact verification is in `verify.py`, Part 2. $\square$

---

## 5. Proof of Theorem 5 (dimension four)

Put $\alpha=(\tfrac12,\tfrac12,\tfrac12,\tfrac12)$ and
$E^{(4)}_\alpha(w)=\sum_{m\in\mathbb Z^4\setminus\{0\}}(-1)^{m_1+m_2+m_3+m_4}|m|^{-w}$.
Since $m_i\equiv m_i^2\pmod 2$,
\[
  (-1)^{m_1+m_2+m_3+m_4}=(-1)^{|m|^2}=(-1)^n\quad\text{if }|m|^2=n,
\]
so, for $\operatorname{Re}s>2$, $E^{(4)}_\alpha(2s)=\sum_{n\ge1}(-1)^nr_4(n)n^{-s}$ with
$r_4(n)=\#\{m\in\mathbb Z^4:|m|^2=n\}$. Jacobi's four-squares theorem
\[
  r_4(n)=8\sum_{\substack{d\mid n\\ 4\nmid d}}d
\tag{5.1}
\]
(checked directly for $n\le150$ in `verify.py`, Part 8) gives, with absolute convergence
for $\operatorname{Re}s>2$,
\[
\begin{aligned}
  \sum_{n\ge1}(-1)^nr_4(n)n^{-s}
   &=8\sum_{4\nmid d}d^{\,1-s}\sum_{k\ge1}(-1)^{dk}k^{-s}\\
   &=8\Bigl[\Bigl(\sum_{d\ \mathrm{odd}}d^{1-s}\Bigr)\Bigl(\sum_{k\ge1}(-1)^kk^{-s}\Bigr)
      +\Bigl(\sum_{d\equiv2(4)}d^{1-s}\Bigr)\zeta(s)\Bigr].
\end{aligned}
\]
Here $\sum_{d\ \mathrm{odd}}d^{1-s}=(1-2^{1-s})\zeta(s-1)$,
$\sum_{d\equiv2(4)}d^{1-s}=2^{1-s}(1-2^{1-s})\zeta(s-1)$ and
$\sum_{k\ge1}(-1)^kk^{-s}=-(1-2^{1-s})\zeta(s)$. Hence
\[
  \sum_n(-1)^nr_4(n)n^{-s}
   =8(1-2^{1-s})\bigl[-(1-2^{1-s})+2^{1-s}\bigr]\zeta(s-1)\zeta(s)
   =8(1-2^{1-s})(2^{2-s}-1)\zeta(s)\zeta(s-1),
\]
which is (T6) for $\operatorname{Re}s>2$. Both sides are entire in $s$: the left side by
the archived Theorem 1.3 in dimension $4$, the right side because $1-2^{1-s}$ vanishes
simply at $s=1$ (cancelling the pole of $\zeta(s)$) and $2^{2-s}-1$ vanishes simply at
$s=2$ (cancelling the pole of $\zeta(s-1)$). Analytic continuation gives (T6) for all
$s$. $\square$

---

## 6. Proof of Theorem 6 (special values at $w=2$) and universal values

We use the classical special values
\[
  \beta(1)=\frac\pi4,\qquad
  L(1,\chi_{-3})=\frac{\pi}{3\sqrt3},\qquad
  L(1,\chi_{12})=\frac{\log(2+\sqrt3)}{\sqrt3},\qquad
  L(1,\chi_{8})=\frac{\log(1+\sqrt2)}{\sqrt2},\qquad
  L(1,\chi_{-8})=\frac{\pi}{2\sqrt2},
\tag{6.1}
\]
together with the limits, as $s\to1$,
\[
  \zeta(s)\beta(s)\Bigl(-\frac12+\frac92\,9^{-s}\Bigr)\longrightarrow -(\log 3)\,\beta(1)
  =-\frac{\pi}{4}\log 3,
  \qquad
  4\bigl(2^{1-s}-1\bigr)\zeta(s)\beta(s)\longrightarrow -\pi\log 2 .
\tag{6.2}
\]
Indeed $-\frac12+\frac92 9^{-s}=-\frac12\bigl(1-9^{1-s}\bigr)
=-\frac12\bigl(1-e^{-(s-1)\log 9}\bigr)=(s-1)\log3+O((s-1)^2)$ and
$2^{1-s}-1=-(s-1)\log2+O((s-1)^2)$, while $\zeta(s)=\frac1{s-1}+O(1)$; this gives
$-\frac12(1-9^{1-s})\zeta(s)\beta(s)\to-(\log3)\beta(1)=-\frac\pi4\log3$ and
$4(2^{1-s}-1)\zeta(s)\beta(s)\to-4(\log2)\beta(1)=-\pi\log2$.

* $(1/3,0)$: insert (6.2) and $L(1,\chi_{-3})L(1,\chi_{12})=\frac{\pi\log(2+\sqrt3)}{9}$
  into (T1):
  $E_{(1/3,0)}(2)=-\frac\pi4\log3+\frac32\cdot\frac{\pi\log(2+\sqrt3)}{9}
   =-\frac\pi4\log3+\frac\pi6\log(2+\sqrt3)$.
* $(1/3,1/3)$: same with $-\frac32$, giving (0.9)₂.
* $(1/4,0)$: (T3) with $s=1$ and (6.2):
  $E_{(1/4,0)}(2)=2\cdot\frac{\log(1+\sqrt2)}{\sqrt2}\cdot\frac{\pi}{2\sqrt2}
   +\frac18(-\pi\log2)=\frac\pi2\log(1+\sqrt2)-\frac\pi8\log2$.
* $(1/2,1/4)$: same with the opposite sign of the first term.
* $(1/4,1/4)$: (T5) gives $2^{-2}(-\pi\log2)=-\frac\pi4\log2$.
* $(1/2,1/2)$ and $(1/2,0)$: these two lines of (0.9) are the archived Corollary 2.3 of
  `smy4wuytj_m2` and (0.3) at $s=1$; they are reproduced here for completeness.

**Values at $s=0$ and negative even integers.** Inserting $s=0$ into (T1)–(T5) and using
$\zeta(0)=-\frac12$, $\beta(0)=\frac12$, $L(0,\chi_{-3})=\frac13$,
$L(0,\chi_{12})=L(0,\chi_8)=0$ (even nonprincipal characters) gives
$E_\alpha(0)=-1$ for all seven twists, e.g.
$E_{(1/3,0)}(0)=\bigl(-\frac12+\frac92\bigr)\zeta(0)\beta(0)+0=-1$.
For $s=-k$, $k\ge1$, at every $w=-2k$ one of $\zeta(-k),\beta(-k)$ vanishes
($\zeta(-2m)=0$, $\beta(-(2m-1))=0$) and one of $L(-k,\chi_{-3}),L(-k,\chi_{12})$,
resp.\ $L(-k,\chi_8),L(-k,\chi_{-8})$, vanishes by parity of the character (trivial
zeros), so every term of (T1)–(T5) vanishes termwise. This is consistent with the
archived Theorem 1.3, (1.18). $\square$

---

## 7. Proof of Proposition 7

An Euler product $\prod_p(1+a_1p^{-s}+\dots)$ has Dirichlet coefficients
$c(n)=c(1)f(n)$ with $f$ multiplicative and $f(1)=1$; consequently, if $c_\alpha$ is to be
an Euler product up to a constant, necessarily $c_\alpha(1)\ne0$ and
$c_\alpha(mn)c_\alpha(1)=c_\alpha(m)c_\alpha(n)$ for all coprime $m,n$. The coefficients
$c_\alpha(n)$ are computed exactly (integer arithmetic on the lattice) in `verify.py`,
Part 9; the witness pairs of the table in the introduction give the failure of this
identity for the four new orbits, and $c_\alpha(1)=0$ excludes $(1/4,1/4)$ and $(1/2,0)$.
For $\alpha=(1/2,1/2)$, $c_\alpha(n)=(-1)^nr_2(n)=(-1)^n\cdot4(\chi_{-4}*1)(n)
=-4\,(-1)^{n+1}(\chi_{-4}*1)(n)$; here $(-1)^{n+1}$ is multiplicative (it equals $1$ on
odd integers and $-1$ on even integers, and is easily checked on coprime products) and
$\chi_{-4}*1$ is multiplicative, so $c_\alpha(n)/c_\alpha(1)$ is multiplicative; this is
the Euler product (0.3). Since $E_{u\alpha}=E_\alpha$ for units $u$ (Lemma 2), the
statement is constant on orbits. $\square$

---

## 8. Scope, limitations, and what is not claimed

* **What is proved.** The closed forms (T1)–(T6) with explicit constants and exact
  hypotheses; the general decomposition (0.7)–(0.8) (every rational twist on the square
  torus is a finite combination of Hecke $L$-functions of $\mathbb Q(i)$ with finite-order
  characters); the completeness statement Theorem 3; the special values (0.9); the
  Euler-product obstruction Proposition 7; the dimension-four formula (T6).
* **What is not claimed.** (i) *Complex* twists $\alpha\in\mathbb C^2$ (mentioned in the
  archived open point) are not treated; only $\alpha\in(\mathbb Q/\mathbb Z)^2$.
  (ii) Closed forms are given only for the twists of order dividing $3$ or $4$; for a
  general $N$ Theorem 4 gives the structural reduction to Hecke $L$-functions but no
  evaluation of those $L$-values at general $s$ (their arithmetic is as hard as that of
  the corresponding Hecke $L$-values). (iii) No transcendence or algebraic-independence
  statement about the special values (0.9) is made; the L-values $L(2,\chi_8)$ etc.\ are
  left unevaluated. (iv) The other open item of archive §5 (closed forms of the spectral
  fractional Green kernel on $S^d$ for general $s$ and $d\ge4$) is not addressed.
  (v) Nothing is asserted about irrational twists $\alpha\notin\mathbb Q^2$.
  (vi) No literature-priority claim is made.
* **Status of the numerical checks.** `verify.py` uses exact integer lattice enumeration
  for all coefficient sequences and for the multiplicativity witnesses, exact rational
  arithmetic for the character values $c_\psi$ and for the coefficient-level identities
  (T1)–(T5) (exact for all $n\le500$, `verify.py` Part 5b), exact Bernoulli polynomials
  for the trivial zeros, Jacobi's $r_4$ for $d=4$, and mpmath at 40 decimal digits
  (deterministic, fixed truncations, with truncation-stability checks) for the values
  $E_\alpha(2s)$ and the Dirichlet $L$-values. The numerical agreement (relative error
  $<10^{-13}$ in all main identities, $<10^{-38}$ for the $N=4$ twists) is corroborative;
  the proofs are in §§1–7.
* **Relation to the archived open point.** `smy4wuytj_m2` §5 lists as open: *"Rational or
  complex twist $E_\alpha(w)$ in $d\ge2$ beyond the two half-twists of the square torus;
  no general closed form is claimed."* Theorems 1–4 supply explicit closed forms
  beyond the two half-twists (all twists of order $3$ and $4$ on the square torus) and the
  general reduction behind them; Theorem 5 gives a $d=4$ rational twist with a closed
  Euler product; Proposition 7 explains why no Euler product can be expected beyond
  $(1/2,1/2)$.
