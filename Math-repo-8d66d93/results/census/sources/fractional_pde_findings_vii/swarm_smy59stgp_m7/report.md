# The fractional obstacle problem on balls for every integer power obstacle $A(R^2-|x|^2)_+^p$: exact solution, free-boundary polynomial, and sharp threshold

**Member:** m7 (swarm `smy59stgp`), direction **d7**.
**Files:** `report.md` (this file, complete proof), `sources.md` (separation of archived, classical and new material), `verify.py`, `verify_output.txt`.

**Status.** Complete, self-contained proof of Theorem 1 below for every integer power
$p\ge 1$ (the new cases are $p\ge 2$; $p=1$ and $p=2$ are archived results recalled only
for comparison). The deterministic script `verify.py` reproduces `verify_output.txt`,
which ends in `ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 0. The open point and what is settled

The archived volume (`results/fractional_pde_findings.tex`, Part III, *Open points*,
item 2) lists the higher-order power obstacles
$$
\varphi_{A,R,p}(x)=A(R^2-|x|^2)_+^p,\qquad A,R>0,\quad p>0,\quad p\ne 1,
$$
and states that *“the free-boundary radius and source density will involve higher
hypergeometric moments; it is open here whether a similarly elementary formula and sharp
$s$-threshold exist.”* The quadratic case $p=1$ was solved in Part III (one dimension)
and in `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m6/report.md` (all balls in
$\mathbb R^n$); the quartic case $p=2$ was solved in
`results/fractional_pde_findings_iii/swarm_smy52eqrp_m3/report.md` (all balls).

This note settles the open point for **all positive integers $p\ge 2$** on balls in every
dimension. For each such $p$ the free-boundary radius is
$$
a_p=R\sqrt{\rho_p},
$$
where $\rho_p\in(0,1)$ is the unique root of an explicit hypergeometric polynomial
$G_p$ (defined below), the source density is an explicit finite linear combination of
powers $(a_p^2-|x|^2)^{k-s}$, and the resulting complementarity solution is the unique
decaying solution. For $p=1,2$ the root $\rho_p$ has the archived elementary
expressions; for $p\ge3$ it is characterized exactly as the unique root in $(0,1)$ of
the explicit polynomial $G_p$ (no radical formula is claimed).

---

## 1. Definitions and imported facts

Let $n\ge1$ and $0<s<\min(1,n/2)$. Put
$$
q:=\frac n2,\qquad \beta:=q-s>0.
$$
Let $(-\Delta)^s$ be the fractional Laplacian with Fourier multiplier $|\xi|^{2s}$ under
$\widehat f(\xi)=\int_{\mathbb R^n}e^{-ix\cdot\xi}f(x)\,dx$. We use the Riesz kernel and
the ball potentials of the archived report
`results/fractional_pde_findings_ii/swarm_smy4zvbn2_m6/report.md` (quoted in full in
`sources.md`):
$$
c_{n,s}:=\frac{\Gamma(q-s)}{2^{2s}\pi^q\Gamma(s)}>0,\qquad
R_n:=\frac1{c_{n,s}}>0,\qquad
G_s(x)=c_{n,s}|x|^{2s-n},\qquad (-\Delta)^sG_s=\delta_0 .
$$
For $a>0$ and $\gamma>-1$ define
$$
V_\gamma(x):=\int_{B_a}|x-y|^{2s-n}(a^2-|y|^2)^\gamma\,dy ,
\qquad B_a=\{y\in\mathbb R^n:|y|<a\}.
\tag{1.1}
$$
The archived master ball identities (Theorem 1 of the report `smy4zvbn2/m6`, equations
(3.1)–(3.2)) give, for $|x|<a$ and $|x|>a$ respectively,
$$
V_\gamma(x)=\frac{\pi^q\Gamma(s)\Gamma(\gamma+1)}
 {\Gamma(q)\Gamma(1+\gamma+s)}\,
 a^{2s+2\gamma}\,
 {}_2F_1\!\Big(q-s,-(\gamma+s);q;\frac{|x|^2}{a^2}\Big),
\tag{1.2}
$$
$$
V_\gamma(x)=\frac{\pi^q\Gamma(\gamma+1)}
 {\Gamma(q+\gamma+1)}\,a^{n+2\gamma}r^{2s-n}\,
 {}_2F_1\!\Big(q-s,1-s;q+\gamma+1;\frac{a^2}{r^2}\Big),
 \qquad r=|x|>a.
\tag{1.3}
$$
Moreover $V_\gamma=P[(a^2-|\cdot|^2)^\gamma\mathbf 1_{B_a}]$, where
$P[f](x)=\int_{\mathbb R^n}|x-y|^{2s-n}f(y)\,dy$ satisfies
$(-\Delta)^sP[f]=R_nf$ (report `smy4zvbn2/m6`, §1.2 and (1.4)). In particular
$$
(-\Delta)^sV_\gamma=R_n\,(a^2-|x|^2)^\gamma\mathbf 1_{B_a}(x).
\tag{1.4}
$$

We also use the archived no-go and uniqueness theorems from the same report:

* **(No-go)** If $n=1$ and $\frac12\le s<1$, or $n=2$ and $s=1$, there is no decaying
  complementarity solution with finite compactly supported nonnegative source for any
  nonnegative obstacle $\varphi$ with $\varphi(0)>0$ (Theorem 3 of `smy4zvbn2/m6`;
  see also `smy52eqrp/m3`, item (A2), which records that the proof uses only
  $\varphi\ge0$ and $\varphi(0)>0$).
* **(Uniqueness)** For $0<s<n/2$, there is at most one decaying complementarity solution
  with finite compactly supported source, for any obstacle (Theorem 4 of `smy4zvbn2/m6`).

We use the following standard classical hypergeometric identities (all listed again in
`sources.md`): the series, the derivative formula, the Euler integral representation, the
connection formula at $z=1$, Euler's transformation, Gauss's summation theorem and the
Pochhammer/gamma identities. For $x\in(0,1)$ and positive parameters for which the
integrals converge,
$$
{}_2F_1(a,b;c;x)=\sum_{j=0}^\infty\frac{(a)_j(b)_j}{(c)_j\,j!}x^j,
\qquad
\frac{d}{dx}{}_2F_1(a,b;c;x)=\frac{ab}{c}\,{}_2F_1(a+1,b+1;c+1;x),
\tag{1.5}
$$
$$
{}_2F_1(a,b;c;x)=\frac{\Gamma(c)}{\Gamma(a)\Gamma(c-a)}
 \int_0^1 t^{a-1}(1-t)^{c-a-1}(1-xt)^{-b}\,dt
 \quad(\operatorname{Re}c>\operatorname{Re}a>0),
\tag{1.6}
$$
and, with $d=c-a-b\notin\mathbb Z$,
$$
{}_2F_1(a,b;c;x)=
\frac{\Gamma(c)\Gamma(d)}{\Gamma(c-a)\Gamma(c-b)}
 {}_2F_1(a,b;1-d;1-x)
+\frac{\Gamma(c)\Gamma(-d)}{\Gamma(a)\Gamma(b)}
 (1-x)^d{}_2F_1(c-a,c-b;d+1;1-x).
\tag{1.7}
$$
We also use Euler's transformation
${}_2F_1(a,b;c;x)=(1-x)^{c-a-b}{}_2F_1(c-a,c-b;c;x)$ and Gauss's value
${}_2F_1(a,b;c;1)=\frac{\Gamma(c)\Gamma(c-a-b)}{\Gamma(c-a)\Gamma(c-b)}$ when
$\operatorname{Re}(c-a-b)>0$.

For an integer $p\ge1$ define the polynomial
$$
G_p(x):={}_2F_1(-p,q;q-s;x)
=\sum_{j=0}^{p}(-1)^j\binom pj\frac{(q)_j}{(q-s)_j}x^j .
\tag{1.8}
$$
For $m\ge0$ we also write
$G_m(x;Q,s):={}_2F_1(-m,Q;Q-s;x)$ (so $G_p(x)=G_p(x;q,s)$ and $G_0\equiv1$).

---

## 2. Main theorem

**Theorem 1 (integer-power obstacle on balls).** Let $n\ge1$,
$0<s<\min(1,n/2)$, $p\in\mathbb N_{\ge1}$, $A>0$, $R>0$, and set $q=n/2$. Let
$G_p$ be as in (1.8).

1. **(Root.)** $G_p$ has exactly one zero $\rho_p\in(0,1)$. It is simple,
   $G_p>0$ on $[0,\rho_p)$ and $G_p<0$ on $(\rho_p,1]$.

2. **(Coefficients.)** Define for $k=1,\dots,p$
   $$
   e_k:=\frac{(-\rho_p)^k}{k!}\,G_p^{(k)}(\rho_p)
       =\binom pk\rho_p^k\frac{(q)_k}{(q-s)_k}\,
         G_{p-k}(\rho_p;q+k,s)>0 .
   \tag{2.1}
   $$
   Then, with $E(z):=\sum_{k=1}^p e_kz^k=G_p(\rho_p(1-z))$, one has $E(0)=0$,
   $E(1)=1$ and $e_k>0$ for all $k$.

3. **(Free radius, source and solution.)** Put
   $$
   a:=R\sqrt{\rho_p},\qquad
   P_k:=\frac{\pi^q\Gamma(s)\Gamma(k-s+1)}{\Gamma(q)\Gamma(k+1)}>0,
   \qquad
   C_k:=\frac{A R^{2p-2k}e_k}{P_k\rho_p^k}>0 .
   \tag{2.2}
   $$
   Define
   $$
   u(x):=\sum_{k=1}^p C_k\,V_{k-s}(x),\qquad
   \mu(x):=R_n\sum_{k=1}^p C_k\,(a^2-|x|^2)^{k-s}\mathbf 1_{B_a}(x).
   \tag{2.3}
   $$
   Then $\mu$ is a nonnegative finite compactly supported function, positive on $B_a$,
   and $(-\Delta)^su=\mu$ in $\mathcal S'(\mathbb R^n)$.

4. **(Obstacle and contact set.)** Let $\varphi(x):=A(R^2-|x|^2)^p$ for $|x|\le R$
   and $\varphi(x):=0$ for $|x|>R$. Then $u\in C^1(\mathbb R^n)$,
   $$
   u(x)=\varphi(x)\quad (|x|\le a),\qquad
   u(x)>\varphi(x)\quad (|x|>a),
   \tag{2.4}
   $$
   the exact contact set is $\{u=\varphi\}=\overline{B_a}$, the free boundary is the
   sphere $\{|x|=a\}$, and
   $$
   |x|^{n-2s}u(x)\longrightarrow
   \frac{A R^{2p}\,a^{\,n-2s}\,\Gamma(q)}{\Gamma(s)}
   \sum_{k=1}^p e_k
   \frac{\Gamma(k+1)}{\Gamma(q+k-s+1)}
   \quad (|x|\to\infty).
   \tag{2.5}
   $$
   In particular $u$ is a decaying complementarity solution.

5. **(Uniqueness and sharp threshold.)** For $0<s<n/2$, $u$ is the unique decaying
   complementarity solution with finite compactly supported source for the obstacle
   $\varphi$. For $n=1$ and $\frac12\le s<1$, no decaying complementarity solution
   exists (archived no-go), so the threshold $s=n/2$ is sharp in $n=1$. For $n\ge2$,
   every $0<s<1$ lies strictly below $n/2$, so part 4 applies for all $0<s<1$ (the
   endpoint $n=2,s=1$ is excluded by $s<1$ and is also covered by the archived no-go).

**Corollary 2 (consistency with $p=1,2$).**
For $p=1$, $\rho_1=(q-s)/q=1-2s/n$, $e_1=1$, and the formulas in (2.2)–(2.3) reduce
exactly to Theorem 4.1 of `results/fractional_pde_findings.tex` (and to Theorem 2 of
`smy4zvbn2/m6` for all $n$). For $p=2$, $\rho_2$ is the smaller root of
$$
G_2(\rho)=1-2\frac q{q-s}\rho+\frac{q(q+1)}{(q-s)(q-s+1)}\rho^2=0,
$$
namely
$$
\rho_2=\frac{m(m-2\lambda)}{n+2},\qquad
m=\sqrt{n-2s+2},\quad \lambda=\sqrt{\frac sn},
\tag{2.6}
$$
and with $d_1,d_2$ exactly as in `results/fractional_pde_findings_iii/swarm_smy52eqrp_m3/report.md` (2.1), one has
$C_1=AR^2d_1$ and $C_2=Ad_2$. Thus the $p=1,2$ archived results are recovered; the new
content is the simultaneous proof for every integer $p\ge2$ (in particular all
$p\ge3$).

---

## 3. Proof of the root lemma and positivity of $e_k$

### 3.1 One-dimensional root structure

We first record the derivative identity, valid for integers $p\ge2$:
$$
\frac{d}{dx}G_p(x)
=\frac{(-p)q}{q-s}\,G_{p-1}(x;q+1,s)
=-\frac{pq}{q-s}\,G_{p-1}(x;q+1,s).
\tag{3.1}
$$
This is (1.5) with $(a,b,c)=(-p,q,q-s)$.

**Lemma 3.1.** For every integer $p\ge1$ and $q>s>0$, $s<1$:

(a) $G_p(1)<0$;

(b) $G_p$ has exactly one zero $\rho_p(q,s)\in(0,1)$; it is simple, $G_p>0$ on
$[0,\rho_p(q,s))$ and $G_p<0$ on $(\rho_p(q,s),1]$;

(c) for $p\ge2$,
$$
\rho_p(q,s)<\rho_{p-1}(q+1,s).
\tag{3.2}
$$

**Proof.** (a) Since $p\ge1>s$, Gauss's formula applies with $c-a-b=p-s>0$:
$$
G_p(1)=\frac{\Gamma(q-s)\Gamma(p-s)}
 {\Gamma(q-s+p)\Gamma(-s)}<0,
$$
because $\Gamma(-s)<0$ for $s\in(0,1)$ and the other Gamma factors are positive.

(b) For $p=1$,
$G_1(x)=1-\frac{q}{q-s}x$, so $\rho_1=(q-s)/q\in(0,1)$ and the assertions are
immediate. Assume $p\ge2$ and the result known for $p-1$ with parameter $q+1$.
By (3.1),
$$
G_p'(x)=-\frac{pq}{q-s}\,G_{p-1}(x;q+1,s).
$$
By the induction hypothesis applied to $G_{p-1}(\cdot;q+1,s)$, $G_p'<0$ on
$(0,\rho_{p-1}(q+1,s))$ and $G_p'>0$ on $(\rho_{p-1}(q+1,s),1)$. Hence $G_p$ is
strictly decreasing on $(0,\rho_{p-1}(q+1,s))$ and strictly increasing on
$(\rho_{p-1}(q+1,s),1)$. Since $G_p(0)=1>0>G_p(1)$ by (a), the increasing branch
remains strictly negative on $[\rho_{p-1}(q+1,s),1]$ (its maximum there is $G_p(1)<0$).
Therefore $G_p$ has a unique zero $\rho_p(q,s)$ in $(0,\rho_{p-1}(q+1,s))$, it is
simple ($G_p'<0$ there), and the signs are as stated. This also proves (c). $\square$

Note that $G_p$ may have other real zeros outside $(0,1)$ (for even $p$), and complex
zeros; Lemma 3.1 only concerns $(0,1)$, which is all that is needed.

### 3.2 Positivity of the coefficients $e_k$

Let $\rho_p=\rho_p(q,s)$. By the derivative formula (1.5) iterated $k$ times,
$$
G_p^{(k)}(x)=(-1)^k\frac{p!}{(p-k)!}\frac{(q)_k}{(q-s)_k}
\,G_{p-k}(x;q+k,s),\qquad 0\le k\le p.
\tag{3.3}
$$
Hence $e_k$ in (2.1) equals
$$
e_k=\binom pk\rho_p^k\frac{(q)_k}{(q-s)_k}\,
G_{p-k}(\rho_p;q+k,s).
\tag{3.4}
$$
For $k=p$ this is $>0$ since $G_0\equiv1$. For $1\le k<p$, iterating (3.2) gives
$$
\rho_p(q,s)<\rho_{p-1}(q+1,s)<\cdots<\rho_{p-k}(q+k,s).
$$
By Lemma 3.1(b) applied to $G_{p-k}(\cdot;q+k,s)$, this function is positive on
$[0,\rho_{p-k}(q+k,s))$. Therefore $G_{p-k}(\rho_p;q+k,s)>0$. All prefactors in (3.4)
are positive, so $e_k>0$. Finally,
$$
E(z):=\sum_{k=1}^{p}e_kz^k=G_p(\rho_p(1-z))-G_p(\rho_p)=G_p(\rho_p(1-z)),
$$
because $G_p(\rho_p)=0$; thus $E(0)=0$ and
$E(1)=G_p(0)=1$, so $\sum_{k=1}^p e_k=1$. $\square$

---

## 4. Interior matching: $u=\varphi$ on $B_a$

By (1.2) with $\gamma=k-s$ (admissible since $\gamma=k-s>0>-1$) and
$-(k-s+s)=-k$,
$$
V_{k-s}(x)=P_k\,a^{2k}\,
{}_2F_1\!\Big(q-s,-k;q;\frac{|x|^2}{a^2}\Big)
\qquad (|x|<a),
\tag{4.1}
$$
where $P_k$ is as in (2.2). Put $t=|x|^2/a^2\in[0,1]$. From (2.2),
$C_kP_ka^{2k}=C_kP_kR^{2k}\rho_p^k=AR^{2p}e_k$. Hence, using (2.1),
$$
\frac{u(x)}{AR^{2p}}
=\sum_{k=1}^p e_k\,{}_2F_1(q-s,-k;q;t).
\tag{4.2}
$$
The series in (1.5) gives, since $(-k)_j=(-1)^j k!/(k-j)!$,
$$
{}_2F_1(q-s,-k;q;t)
=\sum_{j=0}^{k}\binom kj(-1)^j\frac{(q-s)_j}{(q)_j}t^j .
\tag{4.3}
$$
On the other hand, $E(1+z)=G_p(\rho_p(1-(1+z)))=G_p(-\rho_p z)$; expanding both
sides with $E(z)=\sum_k e_kz^k$ yields, for $j=1,\dots,p$,
$$
\sum_{k=j}^{p}\binom kj e_k
=\binom pj\rho_p^j\frac{(q)_j}{(q-s)_j}.
\tag{4.4}
$$
(The case $j=0$ is $\sum_{k=1}^p e_k=1$, already proved.) Inserting (4.4) into the
coefficient of $t^j$ in (4.2)–(4.3) gives
$$
[t^j]\sum_{k=1}^p e_k\,{}_2F_1(q-s,-k;q;t)
=(-1)^j\frac{(q-s)_j}{(q)_j}
 \sum_{k=j}^{p}\binom kj e_k
=\binom pj(-\rho_p)^j .
$$
These are exactly the coefficients of $(1-\rho_pt)^p$. Therefore
$$
\frac{u(x)}{AR^{2p}}=(1-\rho_pt)^p
=\Bigl(1-\frac{\rho_p|x|^2}{a^2}\Bigr)^p
=\Bigl(1-\frac{|x|^2}{R^2}\Bigr)^p
=\frac{\varphi(x)}{AR^{2p}}
$$
for $|x|\le a$ (as $a^2=R^2\rho_p$). Thus $u=\varphi$ on $\overline{B_a}$. In
particular $u|_{\overline{B_a}}$ is the polynomial $A(R^2-|x|^2)^p$ and is smooth up
to the boundary.

Because $C_k>0$ and $k-s\ge1-s>0$ for all $k=1,\dots,p$, the density
$\sum_{k=1}^pC_k(a^2-|x|^2)^{k-s}$ is strictly positive on $B_a$ and integrable
(indeed bounded by $\sum C_k(2R^2)^{k-s}$). From (1.4),
$(-\Delta)^su=\mu\ge0$ with
$\operatorname{supp}\mu\subseteq\overline{B_a}$, proving part 3 of Theorem 1. $\square$

---

## 5. Exterior formula, strict inequality, decay and $C^1$ regularity

Let $r=|x|>a$ and put
$$
y:=\frac{a^2}{r^2}\in(0,1).
$$
By (1.3) with $\gamma=k-s$,
$$
V_{k-s}(x)=\frac{\pi^q\Gamma(k-s+1)}{\Gamma(q+k-s+1)}
 \,a^{n+2k-2s}r^{2s-n}\,
 {}_2F_1(q-s,1-s;q+k-s+1;y).
$$
Since $n+2k-2s=(n-2s)+2k$ and $a^{n-2s}r^{2s-n}=(a/r)^{n-2s}=y^{q-s}=y^\beta$,
and $C_kP_k a^{2k}=AR^{2p}e_k$ with
$P_k=\pi^q\Gamma(s)\Gamma(k-s+1)/(\Gamma(q)\Gamma(k+1))$, we obtain
$$
\frac{u(x)}{AR^{2p}}
=\frac{y^\beta}{\Gamma(s)}
 \sum_{k=1}^p e_k\,\frac{\Gamma(q)\Gamma(k+1)}
 {\Gamma(q+k-s+1)}\,
 {}_2F_1(q-s,1-s;q+k-s+1;y).
\tag{5.1}
$$

### 5.1 Positivity of $u$ for $r>a$

For $y\in(0,1)$ and $k\ge1$, the Euler integral (1.6) applies with
$a=q-s>0$, $c=q+k-s+1=(q-s)+(k+1)$:
$$
{}_2F_1(q-s,1-s;q+k-s+1;y)
=\frac{\Gamma(q+k-s+1)}{\Gamma(q-s)\Gamma(k+1)}
 \int_0^1 \tau^{q-s-1}(1-\tau)^k(1-y\tau)^{s-1}\,d\tau .
$$
Substituting this into (5.1) and using $E(1-\tau)=\sum_{k=1}^pe_k(1-\tau)^k$ gives
$$
\frac{u(x)}{AR^{2p}}
=\frac{\Gamma(q)}{\Gamma(s)\Gamma(q-s)}\,
 y^\beta\int_0^1 \tau^{q-s-1}(1-y\tau)^{s-1}E(1-\tau)\,d\tau .
\tag{5.2}
$$
Now $E(1-\tau)=G_p(\rho_p\tau)$; for $0<\tau<1$ the argument $\rho_p\tau$ lies in
$(0,\rho_p)$, where $G_p>0$ by Lemma 3.1. All other factors in (5.2) are positive.
Consequently $u(x)>0$ for every $r>a$. In particular for $r\ge R$ one has
$\varphi(x)=0$ and hence $u(x)>\varphi(x)$.

### 5.2 Strict inequality on $a<r<R$

Let now $r\in(a,R)$, so $y\in(\rho_p,1)$ and $t:=1-y\in(0,1-\rho_p)$.
Apply the connection formula (1.7) to each term of (5.1) with
$a=q-s$, $b=1-s$, $c=q+k-s+1$, $d=c-a-b=k+s\notin\mathbb Z$. This yields
$$
{}_2F_1(q-s,1-s;c;y)
=\frac{\Gamma(c)\Gamma(k+s)}{\Gamma(k+1)\Gamma(q+k)}
 \,{}_2F_1(q-s,1-s;1-k-s;t)
+\frac{\Gamma(c)\Gamma(-k-s)}{\Gamma(q-s)\Gamma(1-s)}
 \,t^{k+s}{}_2F_1(k+1,q+k;k+s+1;t).
\tag{5.3}
$$
We split (5.1) accordingly as
$\frac{u(x)}{AR^{2p}}=R_p(\rho_p,1/y)+\mathcal F(t)$.

#### 5.2.1 The regular part equals $\varphi$.

Using Euler's transformation
$$
{}_2F_1(q-s,1-s;1-k-s;t)
=y^{-(q-s+k)}\,{}_2F_1(1-k-q,-k;1-k-s;t),
$$
the first part of (5.1) becomes
$$
R_p(\rho_p,w)
=\sum_{k=1}^p e_k\,\lambda_k\,w^k\,
 {}_2F_1(1-k-q,-k;1-k-s;1-w^{-1}),
\tag{5.4}
$$
where $w:=1/y$ and
$$
\lambda_k:=\frac{\Gamma(q)\Gamma(k+s)}{\Gamma(s)\Gamma(q+k)}.
\tag{5.5}
$$
We need the following finite polynomial identity.

**Lemma 5.1.** For every integer $p\ge1$ and indeterminates $q,s,\rho,w$ (with the
gamma factors defined by analytic continuation, or simply rational functions of $q,s$),
let $e_k(\rho)=[z^k]G_p(\rho(1-z))$ for $1\le k\le p$ (equivalently (3.4) with
$\rho_p$ replaced by $\rho$). Then
$$
\sum_{k=1}^{p}e_k(\rho)\,\lambda_k\,w^k\,
 {}_2F_1(1-k-q,-k;1-k-s;1-w^{-1})
 +G_p(\rho)=(1-\rho w)^p.
\tag{5.6}
$$
In particular, at $\rho=\rho_p$ (where $G_p(\rho_p)=0$),
$R_p(\rho_p,w)=(1-\rho_pw)^p$.

**Proof of Lemma 5.1.** Write $h:=1/w$ and expand
$$
P_k(h):={}_2F_1(1-k-q,-k;1-k-s;1-h)
=\sum_{m=0}^{k}c_{k,m}h^{k-m}.
\tag{5.7}
$$
(Equivalently, $c_{k,m}=[w^m]\,w^k{}_2F_1(1-k-q,-k;1-k-s;1-1/w)$.) We claim
$$
c_{k,m}=\frac{(q)_k}{(s)_k}\,(-1)^m\binom km\frac{(q-s)_m}{(q)_m},
\qquad 1\le m\le k,
\tag{5.8}
$$
and $c_{k,0}=(q)_k/(s)_k$. To verify (5.8), put $a'=1-k-q$, $b'=-k$, $c'=1-k-s$
and differentiate $n=k-m$ times:
$$
\frac{d^n}{dz^n}{}_2F_1(a',b';c';z)\Big|_{z=1}
=\frac{(a')_n(b')_n}{(c')_n}\,
 {}_2F_1(a'+n,b'+n;c'+n;1).
$$
Here $b'+n=-m$ and $c'+n=1-s-m$. For $m\ge1$, Gauss's formula gives
$$
{}_2F_1(a'+n,-m;c'+n;1)
=\frac{(c'+n-a'-n)_m}{(c'+n)_m}
=\frac{(q-s)_m}{(1-s-m)_m}
=\frac{(-1)^m(q-s)_m}{(s)_m};
$$
the remaining Pochhammer ratios simplify to
$c_{k,m}=(-1)^m\binom km (q)_k(q-s)_m/((s)_k(q)_m)$, and the case $m=0$ is direct.
Now multiply by $\lambda_k$ using
$\lambda_k\,(q)_k/(s)_k
=\frac{\Gamma(q)\Gamma(k+s)}{\Gamma(s)\Gamma(q+k)}
 \frac{\Gamma(q+k)}{\Gamma(q)}\frac{\Gamma(s)}{\Gamma(s+k)}=1$.
Thus the coefficient of $w^m$ in the sum in (5.6) is, for $1\le m\le p$,
$$
(-1)^m\frac{(q-s)_m}{(q)_m}\sum_{k=m}^{p}\binom{k}{m}e_k
=(-1)^m\frac{(q-s)_m}{(q)_m}
 \binom pm\rho^m\frac{(q)_m}{(q-s)_m}
=\binom pm(-\rho)^m,
$$
where we used (4.4) with $\rho$ in place of $\rho_p$ (the identity
$E(1+z)=G_p(-\rho z)$ holds for every $\rho$). The constant term ($m=0$) of the sum in
(5.6) is $\sum_{k=1}^pe_k(\rho)=G_p(0)-G_p(\rho)=1-G_p(\rho)$; adding $G_p(\rho)$ gives
$1$. Hence the left side of (5.6) is
$1+\sum_{m=1}^p\binom pm(-\rho w)^m=(1-\rho w)^p$. $\square$

Applying Lemma 5.1 at $\rho=\rho_p$ gives
$$
R_p(\rho_p,1/y)=(1-\rho_p/y)^p
=\Bigl(1-\frac{r^2}{R^2}\Bigr)^p
=\frac{(R^2-r^2)^p}{R^{2p}}
=\frac{\varphi(x)}{AR^{2p}}
\tag{5.9}
$$
for $a<r<R$.

#### 5.2.2 The fractional part is strictly positive.

From (5.1) and the second line of (5.3),
$$
\mathcal F(t)=\frac{y^\beta}{\Gamma(s)}
 \sum_{k=1}^{p}e_k
 \frac{\Gamma(q)\Gamma(k+1)\Gamma(-k-s)}
 {\Gamma(q-s)\Gamma(1-s)}\,
 t^{k+s}\,{}_2F_1(k+1,q+k;k+s+1;t).
\tag{5.10}
$$
Use the Euler integral (1.6) with $a=k+1$, $c=k+s+1$:
$$
{}_2F_1(k+1,q+k;k+s+1;t)
=\frac{\Gamma(k+s+1)}{\Gamma(k+1)\Gamma(s)}
 \int_0^1 \tau^k(1-\tau)^{s-1}(1-t\tau)^{-(q+k)}\,d\tau .
$$
Insert this into (5.10), use
$\Gamma(k+s+1)\Gamma(-k-s)=(-1)^{k+1}\pi/\sin(\pi s)$ and
$\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)$. After cancellation one obtains
$$
\mathcal F(t)=
\frac{y^\beta\Gamma(q)}{\Gamma(s)\Gamma(q-s)}\,
t^{s}\int_0^1 (1-\tau)^{s-1}(1-t\tau)^{-q}
 \Bigl[-E\!\left(\frac{t\tau}{1-t\tau}\right)\Bigr]\,d\tau .
\tag{5.11}
$$
Here $t^{1+s}/t=t^s$. For $\tau\in(0,1)$, put $v:=t\tau/(1-t\tau)$; then
$0<v\le t/(1-t)<(1-\rho_p)/\rho_p$ because $t<1-\rho_p$. Hence
$$
\rho_p< \rho_p(1+v)<1,
$$
and Lemma 3.1 gives
$$
-E(-v)=-G_p(\rho_p(1+v))>0.
\tag{5.12}
$$
All other factors in (5.11) are positive. Therefore $\mathcal F(t)>0$, and by (5.9)
$$
u(x)-\varphi(x)=AR^{2p}\,\mathcal F(t)>0,\qquad a<r<R.
\tag{5.13}
$$
Together with §5.1 this proves $u>\varphi$ outside $\overline{B_a}$ and the exact
contact set is $\overline{B_a}$.

### 5.3 Smooth fit and decay

As $t=1-y\downarrow0$, i.e. $r\downarrow a$, one has $v=O(t)$ uniformly in the
integration variable, so
$-E(-v)=e_1v+O(v^2)=O(t)$ (recall $E(0)=0$). The integral in (5.11) is therefore
$O(t)$; since $t^s\,O(t)=O(t^{1+s})$,
$$
u(r)-\varphi(r)=O\bigl((1-a^2/r^2)^{1+s}\bigr)=O\bigl((r-a)^{1+s}\bigr)
\qquad(r\downarrow a).
\tag{5.14}
$$
Because $1+s>1$, this is $o(r-a)$. Since $u=\varphi$ on $\{|x|\le a\}$ and both sides
are smooth away from $|x|=a$, (5.14) implies that $u$ is $C^1$ across the sphere
$|x|=a$ with $\nabla u(a)=\nabla\varphi(a)$; in the radial variable,
$\partial_ru(a+)=\varphi'(a)$. Thus $u\in C^1(\mathbb R^n)$.

Finally, as $r\to\infty$ we have $y=a^2/r^2\to0$ and
${}_2F_1(q-s,1-s;q+k-s+1;0)=1$; (5.1) gives
$$
u(x)\sim AR^{2p}\,y^\beta\,
\frac{\Gamma(q)}{\Gamma(s)}\sum_{k=1}^p e_k
\frac{\Gamma(k+1)}{\Gamma(q+k-s+1)}
=\frac{AR^{2p}a^{n-2s}\Gamma(q)}{\Gamma(s)}
 \sum_{k=1}^p e_k\frac{\Gamma(k+1)}{\Gamma(q+k-s+1)}\,|x|^{2s-n}.
$$
This is (2.5), and since $2s-n<0$ we have $u(x)\to0$. $\square$

---

## 6. Sharpness, uniqueness and consistency with the archive

**Sharp threshold.** Existence holds for all $0<s<\min(1,n/2)$. For $n=1$, the
archived no-go theorem (`smy4zvbn2/m6`, Theorem 3; `smy52eqrp/m3`, item (A2)) excludes
decaying complementarity solutions with finite compactly supported source for every
$\frac12\le s<1$, because the obstacle in (2.4) is nonnegative and
$\varphi(0)=AR^{2p}>0$. Hence $s=\frac12=n/2$ is the exact critical order in $n=1$.
For $n\ge2$, $n/2\ge1$, so every $s\in(0,1)$ satisfies $s<n/2$ (the endpoint
$(n,s)=(2,1)$ is outside $s<1$); the archived no-go theorem covers it as well.

**Uniqueness.** Our $u$ is continuous, decays at infinity, and satisfies
$u\ge\varphi$ with $\mu=(-\Delta)^su\ge0$ compactly supported and
$\operatorname{supp}\mu\subseteq\{u=\varphi\}$. It is therefore a decaying
complementarity solution in the sense of `smy4zvbn2/m6` (1.5). Theorem 4 of that report
(for $0<s<n/2$) gives uniqueness for any obstacle. Thus $u$ is the unique decaying
complementarity solution.

**Consistency with $p=1,2$.** For $p=1$, $G_1(x)=1-\frac q{q-s}x$ gives
$\rho_1=(q-s)/q=1-2s/n$; (2.1) gives $e_1=1$, and $C_1=A/(P_1\rho_1)$ with
$P_1=\pi^q\Gamma(s)\Gamma(2-s)/\Gamma(q)$; for $n=1$ this is
$P_1(1-2s)=(1-s)I_0(1-2s)=I_0D_s$, matching (4.1)–(4.3) of Part III. For $p=2$,
solving $G_2(\rho)=0$ gives (2.6), and using (2.1) with
$G_1(\rho;q+1,s)=1-\frac{q+1}{q+1-s}\rho$ and $G_0=1$ gives
$$
e_1=2\rho\frac q{q-s}\Bigl(1-\frac{q+1}{q+1-s}\rho\Bigr),\qquad
e_2=\rho^2\frac{q(q+1)}{(q-s)(q-s+1)} .
$$
Substituting $\rho=\rho_2$ from (2.6) yields $C_1=AR^2d_1$ and $C_2=Ad_2$ of
`smy52eqrp/m3` (2.1)–(2.2); this algebraic reduction is also checked symbolically and
numerically in `verify.py`. The $p=1,2$ results are archived and are not claimed as
new.

---

## 7. Deterministic verification

`verify.py` runs with fixed-precision `mpmath` (`dps=40`) and `sympy`, uses no
randomness, is self-contained, and produces `verify_output.txt` with 1138 checks ending
in `ALL CHECKS PASSED`. It checks:

1. the derivative relation (3.1), the series formulas for $e_k$ (2.1), the triangular
   identities (4.4), the coefficient formula (5.8), and the polynomial identity (5.6)
   symbolically (for $p=1,2,3$; high-precision numeric spot checks for $p=4,5$);
2. $G_p(1)<0$ and the unique sign pattern of $G_p$ on $(0,1)$ for $p=1,\dots,7$ on a
   grid of $(n,s)$ with $0<s<n/2$;
3. positivity of all $e_k$, $\sum e_k=1$, and the root-interlacing inequality (3.2);
4. positivity of $C_k$ and of the source density, and the exact interior identity
   $u=\varphi$ on $B_a$ by high-precision evaluation of the ball potentials (1.1)–(1.2);
5. the strict exterior inequality $u>\varphi$ and the positivity of $-E(-v)$ on
   $(0,(1-\rho_p)/\rho_p]$ on a grid of radii, including $r<a\to R$ and $r>R$;
6. the absence of roots of $G_p$ in $(0,1)$ when $n=1$, $s\ge1/2$ (sharp threshold);
7. the exact fractional-part integral representation (5.11) against the connection
   formula (5.3) and its positivity;
8. the $p=1$ and $p=2$ reductions to the archived formulas.

The numerics corroborate the proof and are not used as a substitute for it.

---

## 8. Scope, limitations, and what is not claimed

* **Integer powers only.** The theorem treats integer $p\ge1$. The non-integer case
  $p>0$ in Part III Open point 2 is not addressed here; for non-integer $p$ the matching
  polynomial $G_p$ is no longer a polynomial and the finite construction (2.3) does not
  apply.
* **Decaying class only.** As in the archived results, the solution is constructed in
  the decaying class with finite compactly supported source. Non-decaying growth classes,
  unbounded contact sets, non-compact or infinite sources, and the one-sided half-line
  formulations are outside this note (some are treated in other archived reports).
* **No radical formula for $p\ge3$.** For $p\ge3$ the radius is expressed exactly as the
  unique root in $(0,1)$ of the explicit polynomial $G_p$; no formula in radicals or
  elementary functions is claimed (and none is expected for general $p$). For $p=1,2$
  the archived elementary formulas are recovered.
* **No new uniqueness/no-go proof.** The no-go at $s\ge n/2$ and the global uniqueness
  in the decaying class are imported archived theorems, quoted in `sources.md`; they are
  not re-proved. The existence construction and all exterior analysis are new.
* **Operator and geometry.** Only the restricted (integral) fractional Laplacian on
  balls in $\mathbb R^n$ (or on $\mathbb R$ for $n=1$) is treated. Spectral fractional
  Laplacians, general bounded domains, variable coefficients, $s\ge1$, weighted
  operators, and non-radial obstacles are not treated.
* **Numerics.** Numerical checks are finite-precision corroboration only.
* **No literature-priority claim** is made.
