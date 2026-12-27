# Continuum non-uniqueness for the linear-growth half-line fractional obstacle problem ($s\in[1/2,1)$)

**Member:** `m7` (swarm `smy550zgn`, direction `d5`, target PDE3).  
**Files of this directory:** `report.md` (this file, complete proof), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. Scope and main result

The accepted report `results/fractional_pde_findings_iv/swarm_smy53rnyl_m4` constructed, for every $s\in[1/2,1)$, a family of explicit non-decaying complementarity solutions of the one-dimensional restricted fractional obstacle problem on the half-line, with linear growth at $+\infty$ and compact contact interval. It explicitly left uniqueness in that class unproved (`report.md`, §4.3: “No claim of uniqueness”). It also noted that the construction has free parameters and that the contact topology in the linear-growth class is not classified.

This note settles the uniqueness question negatively, in the strongest elementary form: for the **same** compactly supported quadratic obstacle and the **same** prescribed linear slope at $+\infty$, there is a whole continuous interval of distinct complementarity solutions, with nested contact intervals and strictly positive source densities in the interior of their contact sets. Hence no uniqueness theorem or selection rule based only on linear growth and the slope at infinity can hold in the class $s\in[1/2,1)$.

The proof uses the archived construction as a black box; the new content is the variation of the free contact half-width $a$ while compensating the free constant $b$ so that the obstacle remains fixed, together with the continuity/positivity argument that keeps all archived hypotheses valid on an open interval of $a$.

No literature-priority claim is made.

---

## 1. Archived construction used as input

We use the following objects and theorem from the accepted report
`results/fractional_pde_findings_iv/swarm_smy53rnyl_m4/report.md` (Theorem 3.1 and Lemmas 1.1, 2.1). They are stated here to make the notation self-contained; they are **not** reproved in this note.

### 1.1 Operator and profile

Let $0<s<1$, and let $(-\Delta)^s$ be the fractional Laplacian with Fourier multiplier $|\xi|^{2s}$ under $\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx$. Its inverse Riesz kernel is
$$
G_s(x)=c_s|x|^{2s-1}\quad(s\neq\tfrac12),\qquad c_s=\frac{\Gamma(\frac{1-2s}{2})}{2^{2s}\sqrt{\pi}\,\Gamma(s)}<0
\quad(\tfrac12<s<1),
$$
and $G_{1/2}(x)=-\frac1\pi\log|x|$; also $(-\Delta)^sG_s=\delta_0$ and $(-\Delta)^s(ax+b)=0$ for every $0<s<1$.

Put
$$
I_0:=\frac{\pi}{\sin(\pi s)}>0,\qquad D_s:=(1-s)(1-2s).
\tag{1.1}
$$
For $a>0$ and $z\in\mathbb R$ define
$$
V_{s,a}(z):=\int_{-a}^{a}|z-t|^{2s-1}(a^2-t^2)^{1-s}\,dt\qquad(s\neq\tfrac12),
\tag{1.2}
$$
and the normalized profile $p_s$ and constant $q_s$ by
$$
p_s(z):=-\frac{V_{s,a}(z)}{I_0(-D_s)},\qquad q_s:=-\frac{a^2}{2s-1}
\qquad(\tfrac12<s<1),
\tag{1.3}
$$
and, at $s=\tfrac12$,
$$
p_{1/2}(z):=-\frac2\pi\int_{-a}^{a}\log|z-t|\,\sqrt{a^2-t^2}\,dt,
\qquad q_{1/2}:=a^2\Bigl(\frac12-\log\frac a2\Bigr).
\tag{1.4}
$$
The profile satisfies $p_s(z)=q_s-z^2$ for $|z|\le a$, $p_s\in C^1(\mathbb R)$, $|p_s'(z)|\le 2a$ for all $z$, and $p_s''(z)>0$ for $|z|>a$; see Lemma 2.1 of the archived report. Put
$$
C_s(m):=
\begin{cases}
\dfrac{a^{3-2s}B(\frac12,2-s)\,(m+a)^{2s-1}}{I_0(-D_s)},&\frac12<s<1,\\[2mm]
a^2\log(m+a),&s=\frac12.
\end{cases}
\tag{1.5}
$$
(Dependence on $a$ is suppressed here as in the archive; below we write $C_s(m;a)$ when $a$ is varied.) Finally set
$$
L_s(m):=2z_vm+C_s(m),\qquad
U_s(m):=m^2+2z_vm-q_s,\qquad
L_{s,0}:=2az_v+a^2-q_s.
\tag{1.6}
$$

### 1.2 Archived construction theorem

Fix $s\in[1/2,1)$, $a>0$, $z_v>a$, and $\beta>0$. Choose $m>a$ (and additionally $m>a+1$ when $s=\tfrac12$) satisfying
$$
L_s(m)>L_{s,0},\qquad C_s(m)<m^2-q_s,
\tag{1.7}
$$
and choose any $b$ with
$$
L_s(m)<b<U_s(m).
\tag{1.8}
$$
Define
$$
R:=\sqrt{b+q_s+z_v^2}>0,\qquad
u(x):=\beta\bigl(p_s(x-m)+b+2z_v(x-m)\bigr),
\tag{1.9}
$$
and the obstacle
$$
\varphi(x):=\beta\bigl(R^2-(x-m-z_v)^2\bigr)_+ .
\tag{1.10}
$$
Let $\rho(x)=\rho_{s,a,\beta}(x-m)$, where
$$
\rho_{s,a,\beta}(t):=
\begin{cases}
\dfrac{\beta}{(-c_s)I_0(-D_s)}(a^2-t^2)^{1-s},&|t|<a,\ \frac12<s<1,\\[2mm]
2\beta\sqrt{a^2-t^2},&|t|<a,\ s=\frac12,\\[1mm]
0,&|t|\ge a .
\end{cases}
\tag{1.11}
$$
Then (Theorem 3.1 of the archived report):
1. $u\in C^1(\mathbb R)$ and $(-\Delta)^su=\rho$ in $\mathcal S'(\mathbb R)$;
2. $\operatorname{supp}\rho=[m-a,m+a]$ and $\{x>0:u(x)=\varphi(x)\}=[m-a,m+a]$;
3. $u\ge\varphi$ on $[0,\infty)$, with strict inequality outside $[m-a,m+a]$;
4. $u$ is strictly increasing, $u(0)>0$, and $u(x)/x\to2\beta z_v>0$ as $x\to+\infty$;
5. $\varphi$ is nonnegative and compactly supported in $(0,\infty)$;
6. $u$ is a complementarity solution on $\Omega=(0,\infty)$.

We shall refer to this statement below as the **archived construction**.

---

## 2. Continuum of solutions for one fixed obstacle and fixed slope

We now emphasize the dependence of the auxiliary constants on $a$ by writing
$$
q_s(a),\qquad C_s(m;a),\qquad L_s(m;a):=2z_vm+C_s(m;a),
$$
$$
U_s(m;a):=m^2+2z_vm-q_s(a),\qquad
L_{s,0}(a):=2az_v+a^2-q_s(a).
\tag{2.1}
$$
Explicitly, all these functions are continuous in $a>0$ at fixed $m,z_v$:
$$
q_s(a)=
\begin{cases}
-\dfrac{a^2}{2s-1},&\frac12<s<1,\\[2mm]
a^2\bigl(\frac12-\log\frac a2\bigr),&s=\frac12,
\end{cases}
\qquad
C_s(m;a)=
\begin{cases}
\dfrac{a^{3-2s}B(\frac12,2-s)\,(m+a)^{2s-1}}{\pi(1-s)(2s-1)/\sin(\pi s)},&\frac12<s<1,\\[2mm]
a^2\log(m+a),&s=\frac12 .
\end{cases}
\tag{2.2}
$$
(In the first line of $C_s$ we used $I_0(-D_s)=\frac{\pi}{\sin(\pi s)}(1-s)(2s-1)$ for $s>\frac12$.)

**Theorem 2.1 (continuum non-uniqueness).** Let $s\in[1/2,1)$. Suppose that
$$
a_0>0,\qquad z_v>a_0,\qquad \beta>0,\qquad
m>a_0\quad(\text{and }m>a_0+1\text{ if }s=\tfrac12),
$$
and that $b_0\in\mathbb R$ satisfies
$$
L_s(m;a_0)>L_{s,0}(a_0),\qquad
C_s(m;a_0)<m^2-q_s(a_0),\qquad
L_s(m;a_0)<b_0<U_s(m;a_0).
\tag{2.3}
$$
Put
$$
R_0:=\sqrt{b_0+q_s(a_0)+z_v^2},\qquad
c_0:=m+z_v,\qquad
\varphi_0(x):=\beta\bigl(R_0^2-(x-c_0)^2\bigr)_+ ,
\tag{2.4}
$$
and $\lambda:=2\beta z_v>0$.

Then there exists $\varepsilon>0$ such that, for every
$a\in I:=(a_0-\varepsilon,a_0+\varepsilon)\cap(0,\infty)$, setting
$$
b(a):=R_0^2-z_v^2-q_s(a),
\tag{2.5}
$$
the archived construction applied with the parameters $(a,b(a),m,z_v,\beta)$ produces a function $u_a$ with the following properties:

1. $u_a$ is a $C^1(\mathbb R)$ complementarity solution on $(0,\infty)$ for **the same obstacle** $\varphi_0$, with source density $\rho_{s,a,\beta}(x-m)$ supported on $[m-a,m+a]$ and strictly positive on $(m-a,m+a)$, and
   $$
   (-\Delta)^su_a=\rho_{s,a,\beta}(\,\cdot\,-m)\quad\text{in }\mathcal S'(\mathbb R);
   $$
2. the exact contact set is
   $$
   \{x>0:u_a(x)=\varphi_0(x)\}=[m-a,m+a],
   $$
   and $u_a>\varphi_0$ on $[0,\infty)\setminus[m-a,m+a]$;
3. $u_a$ is strictly increasing, $u_a(0)>0$, and
   $$
   \lim_{x\to+\infty}\frac{u_a(x)}{x}=2\beta z_v=\lambda .
   \tag{2.6}
   $$
4. If $a,a'\in I$ and $a\neq a'$, then $u_a\neq u_{a'}$; in fact their contact intervals $[m-a,m+a]$ and $[m-a',m+a']$ are different.

Consequently, for every $s\in[1/2,1)$ there exist a single compactly supported quadratic obstacle $\varphi_0$ and a single positive slope $\lambda$ for which the linear-growth complementarity problem on $(0,\infty)$ has a continuum of distinct solutions, all nontrivial (nonempty contact interval and positive source density in its interior), all growing like $\lambda x$ at $+\infty$.

**Proof.** All quantities in (2.2) are continuous in $a$ on $(0,\infty)$; in particular $L_{s,0}(a)$, $L_s(m;a)$, $U_s(m;a)$ and $q_s(a)$ are continuous at $a=a_0$. The inequalities in (2.3), together with the strict inequalities $a_0>0$, $z_v>a_0$, $m>a_0$ (and $m>a_0+1$ at $s=\frac12$), therefore persist on some open interval $I=(a_0-\varepsilon,a_0+\varepsilon)\cap(0,\infty)$: shrinking $\varepsilon>0$ if necessary, for every $a\in I$ we have
$$
a>0,\quad z_v>a,\quad m>a\quad(\text{and }m>a+1\text{ if }s=\tfrac12),
$$
and
$$
L_s(m;a)>L_{s,0}(a),\qquad
C_s(m;a)<m^2-q_s(a),\qquad
L_s(m;a)<b(a)<U_s(m;a).
\tag{2.7}
$$
Here the last two inequalities use continuity of $b(a)=R_0^2-z_v^2-q_s(a)$ and the values at $a=a_0$, where $b(a_0)=R_0^2-z_v^2-q_s(a_0)=b_0$.

Thus all hypotheses (1.7)–(1.8) of the archived construction hold for $(a,b(a),m,z_v,\beta)$ at every $a\in I$. The number $R$ in (1.9) for these parameters is
$$
\sqrt{b(a)+q_s(a)+z_v^2}
=\sqrt{\bigl(R_0^2-z_v^2-q_s(a)\bigr)+q_s(a)+z_v^2}
=R_0,
\tag{2.8}
$$
so the obstacle in (1.10) is
$$
\beta\bigl(R_0^2-(x-m-z_v)^2\bigr)_+
=\beta\bigl(R_0^2-(x-c_0)^2\bigr)_+
=\varphi_0(x),
$$
independent of $a$. The archived construction now gives items 1–3 and the identity of the contact set. For item 4, if $a\neq a'$ then the closed intervals $[m-a,m+a]$ and $[m-a',m+a']$ are different; since item 2 identifies each with the equality set $\{x>0:u_a(x)=\varphi_0(x)\}$, the functions $u_a$ and $u_{a'}$ cannot coincide. $\square$

---

## 3. Explicit certified examples

The following two parameter choices satisfy the hypotheses of Theorem 2.1. In both we take $\beta=1$, $m=2$, $z_v=\frac45$ (so $\lambda=\frac85$); the corresponding contact intervals for $a=\frac25,\frac12,\frac35$ are $[\frac85,\frac{12}5]$, $[\frac32,\frac52]$, $[\frac75,\frac{13}5]$, all distinct and all contained in the support of the same obstacle.

* **$s=\tfrac12$.** Take $a_0=\frac12$ and $b_0=\frac92$. Then
  $$
  q_{1/2}(\tfrac12)=\frac18+\frac12\log2\approx0.4715735903,\qquad
  C_{1/2}(2;\tfrac12)=\frac14\log\frac52\approx0.2290726830,
  $$
  and
  $$
  L_{1/2}(2;\tfrac12)\approx3.4290726830,\quad
  U_{1/2}(2;\tfrac12)\approx6.7284264097,\quad
  L_{1/2,0}(\tfrac12)\approx0.5784264097,
  $$
  so (2.3) holds. Moreover
  $$
  R_0^2=\frac92+\Bigl(\frac18+\frac12\log2\Bigr)+\frac{16}{25}
  \approx5.6115735903,\qquad R_0\approx2.3688760183<\frac{14}5=c_0 .
  $$
  For each $a\in\{\frac25,\frac12,\frac35\}$, the inequalities (2.7) hold; for instance the smallest margin $b(a)-L_s(m;a)$ over these three values is at $a=\frac35$ and equals approximately $0.81416>0$.

* **$s=\tfrac34$.** Take again $a_0=\frac12$ and $b_0=\frac{11}2$. Here
  $$
  q_{3/4}(\tfrac12)=-\frac12,\qquad
  C_{3/4}(2;\tfrac12)\approx1.7595478773,
  $$
  and
  $$
  L_{3/4}(2;\tfrac12)\approx4.9595478773,\quad
  U_{3/4}(2;\tfrac12)=7.7,\quad
  L_{3/4,0}(\tfrac12)=1.55,
  $$
  so (2.3) holds. Also
  $$
  R_0^2=\frac{11}2-\frac12+\frac{16}{25}=\frac{141}{25},\qquad
  R_0=\frac{\sqrt{141}}5\approx2.3748684174<\frac{14}5=c_0 .
  $$
  Again (2.7) holds for $a\in\{\frac25,\frac12,\frac35\}$; the smallest margin $b(a)-L_s(m;a)$ is approximately $0.16121>0$ at $a=\frac35$.

Thus in both cases three explicit distinct solutions with the same obstacle $\varphi_0=\bigl(R_0^2-(x-\frac{14}5)^2\bigr)_+$ and the same slope $\frac85$ are obtained. For instance, at $s=\frac34$ the two choices $a=\frac25$ and $a=\frac35$ give $b(\frac25)=\frac{133}{25}$ and $b(\frac35)=\frac{143}{25}$, hence the two distinct solutions
$$
u_{2/5}(x)=p^{(2/5)}_{3/4}(x-2)+\frac{133}{25}+\frac85(x-2),\qquad
u_{3/5}(x)=p^{(3/5)}_{3/4}(x-2)+\frac{143}{25}+\frac85(x-2),
$$
with contact intervals $[\frac85,\frac{12}5]$ and $[\frac75,\frac{13}5]$ respectively, both solving the same obstacle problem for $\varphi_0=\bigl(\frac{141}{25}-(x-\frac{14}5)^2\bigr)_+$ and both satisfying $u_a(x)/x\to\frac85$. The deterministic script `verify.py` checks all inequalities and profile identities and directly compares the $a=\frac25$ and $a=\frac35$ solutions at a point lying in the larger contact interval but outside the smaller one.

---

## 4. Consequence for comparison and uniqueness

Theorem 2.1 shows that in the linear-growth halfline class at $s\in[1/2,1)$:

* the obstacle and the slope $\lambda=\lim_{x\to+\infty}u(x)/x$ do **not** determine the solution;
* the contact set is not determined either: it can be any $[m-a,m+a]$ in an open family while the obstacle stays fixed;
* every such solution has a nonnegative nonzero compactly supported source and is genuinely a complementarity solution, so the non-uniqueness is not caused by the trivial affine supersolutions with empty contact set mentioned in the archive.

This is compatible with the archived decaying uniqueness/no-go results: those concern $0<s<n/2$ on the whole line with decay at both ends (or the quadratic-obstacle decaying class), whereas here $s\ge\frac12$, the domain is the half-line, and the solution grows linearly at $+\infty$. No claim is made about whether the family exhausts all linear-growth solutions or about quadratic growth.

---

## 5. Deterministic verification

`verify.py` uses fixed-precision `mpmath` arithmetic (no randomness) and checks, for the two explicit examples above and the three values $a\in\{\frac25,\frac12,\frac35\}$:

1. all strict parameter inequalities of (2.3) and (2.7), including $m>a$ (and $m>a+1$ at $s=\frac12$), $z_v>a$;
2. that $b(a)=R_0^2-z_v^2-q_s(a)$ keeps $R_0$ independent of $a$ and that $R_0<c_0$;
3. the identity $p_s(z)=q_s(a)-z^2$ on $|z|\le a$ by direct high-precision quadrature of (1.2)/(1.4), and strict exterior positivity $p_s(z)+z^2-q_s(a)>0$ for $|z|>a$;
4. the derivative bound $|p_s'(z)|\le2a$ and the positivity of $u_a'(x)=\beta(p_s'(x-m)+2z_v)$ on a grid;
5. distinctness of the contact intervals and strict positivity of
   $u_{2/5}(x)-\varphi_0(x)$ at $x=m+0.55$, a point inside $[m-\frac35,m+\frac35]$ but outside $[m-\frac25,m+\frac25]$, where $u_{3/5}(x)=\varphi_0(x)$;
6. the linear-growth ratio $u_a(x)/x\to2\beta z_v$ at large $x$.

The saved output is `verify_output.txt` and ends in `ALL CHECKS PASSED`.
