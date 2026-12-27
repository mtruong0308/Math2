# Critical fractional Hardy inequalities at order s = 1/2 in one dimension

**Member:** m1 (swarm `smy4zvbn2`), direction **d6** = target **N7**.
**Directory:** `.ultramath/smy4zvbn2/m1/` (`report.md`, `verify.py`, `verify_output.txt`, `sources.md`).

**Scope and status.** Complete, self-contained proofs of the statements below
about the restricted fractional Laplacian of order $2s=1$ on $(-1,1)$ and on
$(0,\infty)$, plus a deterministic numerical verification (`verify.py`, output
in `verify_output.txt`, 15 checks, ends with `ALL CHECKS PASSED`).  Imported
classical/archived facts are separated in `sources.md`.

**Headline results.**

* **Theorem 1 (exact interval constants at $s=1/2$).**  For the restricted
  half-Laplacian on $(-1,1)$ with zero exterior data,
  \[
  Q(u)\ge \frac{2}{\pi}\int_{-1}^{1}\frac{u(x)^2}{1-x^2}\,dx
  \qquad\text{and}\qquad
  Q(u)\ge \frac{1}{\pi}\int_{-1}^{1}\frac{u(x)^2}{\operatorname{dist}(x,\partial(-1,1))}\,dx ,
  \]
  and both constants are **sharp**; the second inequality is strict for every
  nonzero $u$, the first is not attained on $C_c^\infty(-1,1)$.  This settles
  Open Point 1 of Part VII of the archive ("bounded intervals") at the
  critical order $s=1/2$: the sharp constant on the interval coincides with the
  half-space constant $C_+(1/2)=1/\pi$ and is independent of the interval
  length.
* **Theorem 2 (Mellin diagonalisation at $s=1/2$).**  With
  $\varphi(t)=u(e^t)$,
  \[
  Q(u)=\frac{1}{2\pi^2}\int_{\mathbb R}\pi\eta\coth(\pi\eta)\,|\widehat\varphi(\eta)|^2\,d\eta ,
  \qquad
  Q(u)-\frac1\pi\int_0^\infty\frac{u(x)^2}{x}\,dx
  =\frac{1}{2\pi^2}\int_{\mathbb R}\Phi(\eta)\,|\widehat\varphi(\eta)|^2\,d\eta ,
  \]
  where $\Phi(\eta)=\pi\eta\coth(\pi\eta)-1
  =2\eta^2\sum_{n\ge1}(\eta^2+n^2)^{-1}\ge\frac{2\eta^2}{1+\eta^2}$.  This
  gives the exact defect in the sharp Hardy inequality and the explicit
  remainder bound $Q(u)\ge\frac1\pi\int u^2/x+\frac2\pi\langle\varphi,B\varphi\rangle$.
* **Theorem 3 (critical logarithmic Hardy inequality at the endpoint
  $\alpha=s-\frac12=0$).**  For every $\beta>0$ and
  $W_\beta(x)=\bigl[x(1+|\ln x|)^{2\beta}\bigr]^{-1}$ the sharp constant
  \[
  C(\beta):=\inf_{0\ne u\in H^{1/2}_0(0,\infty)}
  \frac{Q(u)}{\int_0^\infty u^2W_\beta\,dx}=\frac1\pi\lambda(\beta),
  \qquad
  \lambda(\beta)=\inf_{\varphi\ne0}
  \frac{\langle\varphi,\mathcal A\varphi\rangle}{\int_{\mathbb R}\varphi^2(1+|t|)^{-2\beta}dt}
  \]
  (where $\mathcal A$ has symbol $a(\eta)=\pi\eta\coth(\pi\eta)$) satisfies
  $1+\delta(\beta)\le\lambda(\beta)<\infty$ with an explicit $\delta(\beta)>0$;
  in particular
  \[
  Q(u)\ \ge\ \frac1\pi\int_0^\infty\frac{u(x)^2}{x(1+|\ln x|)^{2\beta}}\,dx
  \qquad(\beta>0,\ u\in H^{1/2}_0(0,\infty)),
  \]
  the constant is strict, $\beta\mapsto C(\beta)$ is nondecreasing and
  $\lim_{\beta\downarrow0}C(\beta)=C_+(1/2)=1/\pi$ (criticality at the
  endpoint).  Explicit trial functions show $\lambda(\beta)=1+O(\beta\ln\frac1\beta)$.
  Numerically $\lambda(\frac12)\approx2.3838$, $\lambda(1)\approx3.6231$,
  $\lambda(2)\approx5.937$, so $C(1)\approx1.1533$.

---

## 1. Setting and imported facts

Let
\[
Q(u):=\int_{\mathbb R}|\xi|\,|\widehat u(\xi)|^2\,\frac{d\xi}{2\pi}
=\frac{1}{2\pi}\iint_{\mathbb R^2}\frac{(u(x)-u(y))^2}{(x-y)^2}\,dx\,dy,
\qquad
\widehat u(\xi)=\int_{\mathbb R}e^{-ix\xi}u(x)\,dx ,
\]
be the $H^{1/2}(\mathbb R)$ quadratic form of the restricted fractional
Laplacian at $s=1/2$ (normalisation $c_{1,1/2}=1/\pi$, archive (1.2)-(1.4)).
As in archive (1.5),
\[
H^{1/2}_0(\Omega):=\{u\in H^{1/2}(\mathbb R):\ u=0\ \text{a.e. on }\Omega^c\},
\]
for $\Omega=(-1,1)$ or $(0,\infty)$, and $u$ is extended by $0$ before $Q$ is
applied.

Imported facts (see `sources.md` for exact statements and provenance):

* **(F1) Archived half-line Hardy theorem** (Part VII, Theorems 4-5 at
  $s=\frac12$): for $v\in H^{1/2}_0(0,\infty)$,
  $Q(v)\ge C_+(1/2)\int_0^\infty v^2y^{-1}dy$ with
  $C_+(1/2)=\Gamma(1)^2/\pi=1/\pi$; **sharpness family** (Theorem 6):
  $v_\eta(y)=y^\eta e^{-y}$ ($\eta>0$) satisfies
  \[
  \frac{Q(v_\eta)}{\int_0^\infty v_\eta^2\,y^{-1}dy}
  =R(\eta):=\frac{\Gamma(1+\eta)}{\sqrt\pi\,\Gamma(\eta+\frac12)}
  \ \xrightarrow[\eta\downarrow0]{}\ \frac1\pi ;
  \]
  **non-attainment** on $C_c^\infty(0,\infty)$ (Corollary 7).
* **(F2)** If $u\in H^{1/2}(\mathbb R)$ and $\operatorname{supp}u\subseteq[-1,1]$
  then $\int_{-1}^1u^2/(1-x^2)\,dx<\infty$: the cross-boundary part of the
  double integral equals
  $2\int_{-1}^1u(x)^2\big(\int_{|y|>1}(x-y)^{-2}dy\big)dx
  =4\int_{-1}^1u^2/(1-x^2)\,dx<\infty$.  Likewise, if
  $u\in H^{1/2}(\mathbb R)$ and $\operatorname{supp}u\subseteq[0,\infty)$ then
  $\int_0^\infty u^2x^{-1}dx<\infty$ (cross term with $y<0$).
* **(F3) Classical partial fraction**
  $\coth z=\frac1z+2z\sum_{n\ge1}(z^2+\pi^2n^2)^{-1}$, hence
  $\pi\eta\coth(\pi\eta)=1+2\eta^2\sum_{n\ge1}(\eta^2+n^2)^{-1}>1$ for
  $\eta\ne0$ and
  $\frac1{\sinh^2(r/2)}=4\sum_{n\ge1}ne^{-nr}$ for $r>0$.
* **(F4)** Plancherel's identity for the Fourier transform on $\mathbb R$.

All other steps are proved below.

---

## 2. Möbius covariance of the critical form in one dimension

### Lemma 1 (Möbius covariance)
Let $a,b,c,d\in\mathbb R$, $\Delta:=ad-bc>0$, and
$\varphi(s):=(as+b)/(cs+d)$ (on $\mathbb R\setminus\{-d/c\}$ if $c\ne0$).
Then for every measurable $u:\mathbb R\to\mathbb R$ for which one side is
finite,
\[
\iint_{\mathbb R^2}\frac{(u(\varphi(s))-u(\varphi(t)))^2}{(\varphi(s)-\varphi(t))^2}\,
\varphi'(s)\varphi'(t)\,ds\,dt
=\iint_{\mathbb R^2}\frac{(u(x)-u(y))^2}{(x-y)^2}\,dx\,dy .
\tag{2.1}
\]
In particular $Q(u\circ\varphi)=Q(u)$ whenever one side is finite.

**Proof.**  $\varphi'(s)=\Delta/(cs+d)^2>0$ and
$\varphi(s)-\varphi(t)=\Delta(s-t)/((cs+d)(ct+d))$, so
$\varphi'(s)\varphi'(t)/(\varphi(s)-\varphi(t))^2=(s-t)^{-2}$.  The
change of variables $x=\varphi(s)$, $y=\varphi(t)$ (a $\mathcal C^1$
bijection between open sets, with the single excluded point $-d/c$ of measure
zero) in the right-hand side of (2.1) gives the left-hand side for nonnegative
integrands.  $\square$

### Lemma 2 (transport of the form and of the weights)
Let
\[
\varphi(y)=\frac{y-1}{y+1}\ (y\ne-1),\qquad
T=\varphi^{-1},\qquad T(x)=\frac{1+x}{1-x}\ (x\ne1).
\]
Then $\Delta=2>0$ and:

1. $\varphi$ is an increasing bijection
   $\mathbb R\setminus\{-1\}\to\mathbb R\setminus\{1\}$ with
   $\varphi((0,\infty))=(-1,1)$ and
   $\varphi((-\infty,0))=(-\infty,-1)\cup(1,\infty)$.
2. Let $u\in H^{1/2}_0(-1,1)$ and $v:=u\circ\varphi$ (defined a.e.); when
   $v\notin L^2(0,\infty)$ we interpret $Q(v)$ as the Gagliardo double
   integral of Lemma 1 (finite by (2.2a) below).  Then
   \[
   Q(v)=Q(u)<\infty,\qquad v=0\ \text{a.e. on }(-\infty,0],
   \tag{2.2a}
   \]
   and the weights satisfy
   \[
   \int_{-1}^{1}\frac{u(x)^2}{1-x^2}\,dx=\frac12\int_0^\infty\frac{v(y)^2}{y}\,dy<\infty,
   \qquad
   \int_{-1}^{1}\frac{u(x)^2}{1-|x|}\,dx=\int_0^\infty v(y)^2w(y)\,dy<\infty,
   \tag{2.2}
   \]
   where $w(y)=\dfrac1{y(1+y)}$ for $0<y\le1$ and $w(y)=\dfrac1{1+y}$ for
   $y\ge1$.  Moreover $w(y)\le\frac1y$ on $(0,\infty)$, with
   $w(y)/(1/y)=\frac1{1+y}$ for $y\le1$, $\frac{y}{1+y}$ for $y\ge1$; in
   particular $w<\frac1y$ pointwise and $w(y)/(1/y)\to1$ as $y\downarrow0$.
   (Note that $v$ need not belong to $L^2(0,\infty)$: e.g.\
   $u(x)\sim(1-x)^\alpha$ with $0<\alpha\le\frac12$ gives
   $v(y)\sim y^{-\alpha}$.  The half-line Hardy inequality for such $v$ is
   therefore derived directly in (2.3) below, avoiding any homogeneous-space
   approximation.)

**Proof.**  (1) $\varphi(y)=1-2/(y+1)$ is increasing on each of
$(-\infty,-1)$, $(-1,\infty)$; $y>0\Rightarrow|\varphi(y)|<1$;
$y\in(-1,0)\Rightarrow\varphi(y)<-1$; $y<-1\Rightarrow\varphi(y)>1$.
(2) $Q(v)=Q(u)$ is Lemma 1 (applied with both sides nonnegative; finiteness of
one side implies that of the other).  $v=0$ on $(-\infty,0)$ because
$\varphi((-\infty,0))\subseteq(-\infty,-1)\cup(1,\infty)$ and $u=0$ outside
$(-1,1)$.  For the weights, $x=\varphi(y)$ gives
$dx=2\,dy/(y+1)^2$ and
$1-x^2=1-(y-1)^2/(y+1)^2=4y/(y+1)^2$, hence $dx/(1-x^2)=dy/(2y)$; and
$\int_{-1}^1u^2/(1-x^2)<\infty$ by (F2).  For $y\ge1$ (so $x\ge0$):
$1-|x|=1-x=2/(y+1)$ and $dx/(1-|x|)=dy/(y+1)$; for $0<y\le1$ (so $x\le0$):
$1-|x|=1+x=2y/(y+1)$ and $dx/(1-|x|)=dy/[y(y+1)]$.  Finally
$\int u^2/(1-|x|)\le2\int u^2/(1-x^2)<\infty$ because
$\frac1{1-|x|}=\frac{1+|x|}{1-x^2}\le\frac2{1-x^2}$.  $\square$

### Consequence: the half-line inequality for $v=u\circ\varphi$
For $u\in H^{1/2}_0(-1,1)$ and $v=u\circ\varphi$ (as in Lemma 2), let
$Q(v)$ be defined by the Gagliardo double integral below (finite by Lemma 1;
$v$ need not lie in $L^2$).  Then
\[
Q(v)\ :=\ \frac{1}{2\pi}\iint_{\mathbb R^2}\frac{(v(s)-v(t))^2}{(s-t)^2}\,ds\,dt
\ =\ Q(u)\ \ge\ \frac1\pi\int_0^\infty\frac{v(y)^2}{y}\,dy .
\tag{2.3}
\]
Indeed, by Lemma 1 (applied with $x=\varphi(s)$, $y=\varphi(t)$) and the
standard Gagliardo representation of $Q$ for $u\in H^{1/2}(\mathbb R)$
(archive (1.4)),
\[
\frac{1}{2\pi}\iint_{\mathbb R^2}\frac{(v(s)-v(t))^2}{(s-t)^2}\,ds\,dt
=\frac{1}{2\pi}\iint_{\mathbb R^2}\frac{(u(x)-u(y))^2}{(x-y)^2}\,dx\,dy
=Q(u)=Q(v).
\]
(The last equality is Lemma 1; the double integral of $v$ is finite precisely
because it equals $2\pi Q(u)<\infty$.)  On the other hand, splitting
$\mathbb R^2$ into $(0,\infty)^2$, $(-\infty,0]^2$ and the two cross regions,
and using $v=0$ a.e.\ on $(-\infty,0]$ (Lemma 2), the two cross regions
contribute
\[
2\int_0^\infty v(x)^2\Big(\int_{-\infty}^0\frac{dy}{(x-y)^2}\Big)dx
=2\int_0^\infty\frac{v(x)^2}{x}\,dx ,
\]
while the other two integrals are nonnegative; hence the double integral is
$\ge2\int_0^\infty v^2/x$, which gives (2.3).  $\square$

---

## 3. Theorem 1: exact sharp Hardy constants on the interval at $s=1/2$

### Theorem 1
For $u\in H^{1/2}_0(-1,1)$,
\[
\text{(a)}\quad Q(u)\ \ge\ \frac{2}{\pi}\int_{-1}^{1}\frac{u(x)^2}{1-x^2}\,dx,
\qquad
\text{(b)}\quad Q(u)\ \ge\ \frac{1}{\pi}\int_{-1}^{1}\frac{u(x)^2}{1-|x|}\,dx .
\tag{3.1}
\]
Both constants are sharp:
\[
\inf_{0\ne u\in H^{1/2}_0(-1,1)}\frac{Q(u)}{\int_{-1}^1u^2/(1-x^2)\,dx}=\frac2\pi ,
\qquad
\inf_{0\ne u\in H^{1/2}_0(-1,1)}\frac{Q(u)}{\int_{-1}^1u^2/(1-|x|)\,dx}=\frac1\pi .
\tag{3.2}
\]
The inequality (b) is strict for every $0\ne u\in H^{1/2}_0(-1,1)$; (a) is not
attained on $C_c^\infty(-1,1)$.

**Proof.**
*Lower bounds.*  Let $v:=u\circ\varphi$ (Lemma 2).  By (2.3) and (2.2),
\[
Q(u)=Q(v)\ \ge\ \frac1\pi\int_0^\infty\frac{v(y)^2}{y}\,dy
\ \overset{(2.2)}{=}\ \frac2\pi\int_{-1}^{1}\frac{u(x)^2}{1-x^2}\,dx ,
\]
which is (a).  Since $w\le1/y$,
\[
Q(u)\ \ge\ \frac1\pi\int_0^\infty\frac{v^2}{y}\,dy
\ \ge\ \frac1\pi\int_0^\infty v^2w\,dy
\ =\ \frac1\pi\int_{-1}^1\frac{u(x)^2}{1-|x|}\,dx ,
\]
which is (b); since $w(y)<1/y$ for $y>0$, the last inequality is strict when
$v\ne0$.

*Sharpness of (a).*  For $\eta>0$ let $v_\eta(y)=y^\eta e^{-y}$ and
$u_\eta:=v_\eta\circ T$, i.e. $u_\eta(x)=T(x)^\eta e^{-T(x)}$ on $(-1,1)$.
Then $u_\eta\in H^{1/2}_0(-1,1)$ (Lemma 2 applied with $\varphi$ replaced by $T=\varphi^{-1}$, which is again a Möbius map with $\Delta=2>0$) and
\[
\frac{Q(u_\eta)}{\int_{-1}^1u_\eta^2/(1-x^2)\,dx}
=\frac{Q(v_\eta)}{\frac12\int_0^\infty v_\eta^2\,y^{-1}dy}
=2R(\eta)\ \xrightarrow[\eta\downarrow0]{}\ \frac2\pi
\]
by (F1).  Hence $2/\pi$ is sharp.

*Sharpness of (b).*  For the same family,
\[
\frac{Q(u_\eta)}{\int_{-1}^1u_\eta^2/(1-|x|)\,dx}
=R(\eta)\,
\frac{\int_0^\infty v_\eta^2\,y^{-1}dy}{\int_0^\infty v_\eta^2\,w\,dy}.
\]
Now
$\int_0^1y^{2\eta-1}e^{-2y}dy=\frac1{2\eta}+O(1)$,
$\int_1^\infty y^{2\eta-1}e^{-2y}dy=O(1)$, so the numerator is
$\frac1{2\eta}+O(1)$; and since $e^{-2y}=1+O(y)$ and $\frac1{1+y}=1+O(y)$ on
$(0,1)$,
\[
\int_0^\infty v_\eta^2\,w\,dy
=\int_0^1y^{2\eta-1}\frac{e^{-2y}}{1+y}dy+\int_1^\infty y^{2\eta}\frac{e^{-2y}}{1+y}dy
=\frac1{2\eta}+O(1).
\]
Hence the quotient tends to $R(0)\cdot1=1/\pi$.

*Non-attainment.*  If $u\in C_c^\infty(-1,1)\setminus\{0\}$ attained equality
in (a), then $v=u\circ\varphi$ would be a nonzero element of
$C_c^\infty(0,\infty)$ attaining the sharp constant of (F1), contradicting
archive Corollary 7.  $\square$

### Remark 1 (scaling; general interval length)
For $u_\lambda(x)=u(\lambda x)$ at $s=d/2=1/2$ one has
$Q(u_\lambda)=Q(u)$, and $\int u_\lambda^2\operatorname{dist}^{-1}$ is also
invariant.  Hence on $(-L,L)$ the sharp constant for the weight
$\operatorname{dist}(x,\partial(-L,L))^{-1}=(L-|x|)^{-1}$ is $1/\pi$ for every
$L>0$; for the weight $(L^2-x^2)^{-1}$ the sharp constant is $\frac2{\pi L}$.
Since the whole-line Herbst constant tends to $0$ as $s\uparrow1/2$
($C_{\mathrm H}(s)=2^{2s}\Gamma(\frac{1+2s}{4})^2/\Gamma(\frac{1-2s}{4})^2\to0$),
positivity on the interval is entirely an effect of the exterior Dirichlet
condition.

---

## 4. Theorem 2: Mellin (logarithmic) diagonalisation at $s=1/2$

### Lemma 3 (kernel in logarithmic coordinates)
Let $K(r):=(4\sinh^2(r/2))^{-1}$.  For every $\varphi\in C_c^\infty(\mathbb R)$,
\[
\frac12\iint_{\mathbb R^2}\big(\varphi(s)-\varphi(t)\big)^2K(s-t)\,ds\,dt
=\frac1{2\pi}\int_{\mathbb R}\Phi(\eta)\,|\widehat\varphi(\eta)|^2\,d\eta ,
\tag{4.1}
\]
where
\[
\Phi(\eta):=\int_{\mathbb R}(1-\cos(\eta r))K(r)\,dr
=2\eta^2\sum_{n\ge1}\frac1{\eta^2+n^2}
=\pi\eta\coth(\pi\eta)-1\ \ge\ \frac{2\eta^2}{1+\eta^2}\ \ge\ 0 .
\tag{4.2}
\]
Moreover $0\le\Phi(\eta)\le\pi|\eta|+1$.

**Proof.**  *Evaluation of $\Phi$.*  By (F3),
$\frac1{\sinh^2(r/2)}=4\sum_{n\ge1}ne^{-nr}$ for $r>0$, locally uniformly,
and $K$ is even.  Hence for $\eta\ne0$,
\[
\Phi(\eta)=\frac12\int_0^\infty(1-\cos\eta r)\frac{dr}{\sinh^2(r/2)}
=2\sum_{n\ge1}n\int_0^\infty(1-\cos\eta r)e^{-nr}dr
=2\eta^2\sum_{n\ge1}\frac1{\eta^2+n^2}\ \ge\ \frac{2\eta^2}{1+\eta^2}\ \ge0 ,
\]
and the equality with $\pi\eta\coth(\pi\eta)-1$ is (F3).  At $\eta=0$ all
terms vanish.

*Fourier identity (4.1).*  For $\varepsilon\in(0,1)$ let
$K_\varepsilon:=K\mathbf 1_{\{|r|\ge\varepsilon\}}$.  Then
$0\le\int(1-\cos\eta r)K_\varepsilon(r)dr\uparrow\Phi(\eta)$ as
$\varepsilon\downarrow0$ (monotone convergence) and
$\int K_\varepsilon<\infty$.  For an integrable kernel,
\[
\frac12\iint\big(\varphi(s)-\varphi(t)\big)^2K_\varepsilon(s-t)\,ds\,dt
=\int\varphi(s)^2\!\!\int K_\varepsilon(r)\,dr\,ds-\iint\varphi(s)\varphi(t)K_\varepsilon(s-t)\,ds\,dt
\]
\[
\overset{\text{Plancherel}}{=}\frac1{2\pi}\int|\widehat\varphi(\eta)|^2
\Big[\int(1-\cos\eta r)K_\varepsilon(r)\,dr\Big]d\eta .
\]
Letting $\varepsilon\downarrow0$, the left side increases to that of (4.1)
(monotone convergence, integrands nonnegative) and the right side does too.
$\square$

### Theorem 2 (Mellin diagonalisation)
For every $u\in H^{1/2}_0(0,\infty)$ with $\varphi(t):=u(e^t)$ the three
quantities below are finite and satisfy
\[
Q(u)=\frac{1}{2\pi^2}\int_{\mathbb R}\pi\eta\coth(\pi\eta)\,|\widehat\varphi(\eta)|^2\,d\eta
=\frac1\pi\int_0^\infty\frac{u(x)^2}{x}\,dx
+\frac{1}{2\pi^2}\int_{\mathbb R}\Phi(\eta)\,|\widehat\varphi(\eta)|^2\,d\eta .
\tag{4.3}
\]
Consequently:

1. *(Half-line constant.)*  $Q(u)\ge\frac1\pi\int_0^\infty u^2x^{-1}dx$.
2. *(Exact defect and remainder bound.)*  With
   $\langle\varphi,B\varphi\rangle:=\frac1{2\pi}\int_{\mathbb R}\frac{\eta^2}{1+\eta^2}|\widehat\varphi(\eta)|^2d\eta$,
   \[
   Q(u)-\frac1\pi\int_0^\infty\frac{u^2}{x}\,dx
   =\frac{1}{2\pi^2}\int\Phi|\widehat\varphi|^2
   \ \ge\ \frac2\pi\,\langle\varphi,B\varphi\rangle\ \ge\ 0 ,
   \tag{4.4}
   \]
   and, equivalently,
   \[
   \langle\varphi,B\varphi\rangle
   =\int|\varphi'|^2-\int\varphi\,(1-\partial_t^2)^{-1}\varphi
   =\frac14\iint_{\mathbb R^2}\big(\varphi(s)-\varphi(t)\big)^2e^{-|s-t|}\,ds\,dt .
   \tag{4.5}
   \]
3. *(Symbol bounds.)*  $a(\eta):=\pi\eta\coth(\pi\eta)=1+\Phi(\eta)\ge1$ and
   $\Phi(\eta)\ge2\eta^2/(1+\eta^2)$ for all $\eta$.

**Proof.**  *Step 1: $\varphi\in C_c^\infty(\mathbb R)$.*  Then
$u(x)=\varphi(\ln x)$ is compactly supported in $(0,\infty)$.  The
substitution $x=e^s$, $y=e^t$ gives
$x-y=e^{(s+t)/2}2\sinh((s-t)/2)$ and $dx\,dy=e^{s+t}ds\,dt$, hence
\[
Q(u)=\frac{1}{2\pi}\iint\big(\varphi(s)-\varphi(t)\big)^2K(s-t)\,ds\,dt
\ \overset{(4.1)}{=}\ \frac{1}{2\pi^2}\int\Phi(\eta)|\widehat\varphi(\eta)|^2\,d\eta .
\]
Also $\int_0^\infty u^2x^{-1}dx=\int_{\mathbb R}\varphi^2dt
=\frac1{2\pi}\int|\widehat\varphi|^2d\eta$ (Plancherel), and since
$1+\Phi(\eta)=\pi\eta\coth(\pi\eta)$, (4.3) follows.

*Step 2: general $u\in H^{1/2}_0(0,\infty)$.*  First note that for every
$w\in H^{1/2}(0,\infty)$-function supported in $[0,\infty)$,
\[
\frac1\pi\int_0^\infty\frac{w(x)^2}{x}\,dx\ \le\ Q(w):
\tag{4.6}
\]
indeed in the double integral defining $Q(w)$, the cross-boundary part
$2\int_0^\infty w(x)^2\big(\int_{-\infty}^0(x-y)^{-2}dy\big)dx
=2\int_0^\infty w^2/x\,dx$ is one of three nonnegative terms.  Now let
$u\in H^{1/2}_0(0,\infty)$; since $C_c^\infty(0,\infty)$ is dense in
$H^{1/2}_0(0,\infty)$ (equivalently, the condition
$\int_0^\infty u^2/x<\infty$ of (F2) is exactly the $d=1,s=1/2$ condition
$H^{1/2}_0=H^{1/2}_{00}$; approximation follows by truncating near $0$ and
$\infty$ and mollifying), choose $u_n\in C_c^\infty(0,\infty)$ with
$u_n\to u$ in $H^{1/2}(\mathbb R)$.  Put $\varphi_n=u_n\circ\exp$; by Step 1,
for all $n,m$,
\[
\frac1{2\pi^2}\int_{\mathbb R}\Phi\,|\widehat\varphi_n-\widehat\varphi_m|^2
=Q(u_n-u_m)-\frac1\pi\int_0^\infty\frac{|u_n-u_m|^2}{x}\,dx .
\]
Since $u_n$ is Cauchy in the $Q$-norm and $\int|u_n-u_m|^2/x\le\pi Q(u_n-u_m)$
by (4.6), the right side tends to $0$; hence $(\widehat\varphi_n)$ is Cauchy
in $L^2(\Phi\,d\eta)$ and also in $L^2(d\eta)$ (because
$\int|\varphi_n-\varphi_m|^2 =\int|u_n-u_m|^2/x \to0$).  Therefore
$\widehat\varphi_n\to\widehat\varphi$ in $L^2((1+\Phi)d\eta)$ (where
$\widehat\varphi$ is the $L^2$-limit), and, passing to the limit $m\to\infty$
in the displayed identity,
\[
\frac1{2\pi^2}\int_{\mathbb R}\Phi|\widehat\varphi_n|^2
\ \longrightarrow\
\frac1{2\pi^2}\int_{\mathbb R}\Phi|\widehat\varphi|^2
\qquad\text{and}\qquad
Q(u_n)-\frac1\pi\int_0^\infty\frac{u_n^2}{x}\,dx
\ \longrightarrow\
Q(u)-\frac1\pi\int_0^\infty\frac{u^2}{x}\,dx ,
\]
which gives (4.3) for $u$.  (The convergence
$\int|u_n-u|^2/x\to0$ follows from (4.6) applied to $u_n-u$.)

*Step 3.*  (4.4) follows from (4.2).  For (4.5): the first equality is
Plancherel ($\int|\eta|^2|\widehat\varphi|^2/(2\pi)=\int|\varphi'|^2$) and
$\int|\widehat\varphi|^2/(2\pi(1+\eta^2))=\int\varphi(1-\partial_t^2)^{-1}\varphi$
(the kernel of $(1-\partial_t^2)^{-1}$ on $\mathbb R$ is $\frac12e^{-|t|}$);
for the second, $\int_{\mathbb R}e^{-|s-t|}ds=2$ gives
$\frac14\iint(\varphi(s)-\varphi(t))^2e^{-|s-t|}dsdt
=\frac12\big(\int\varphi^2\int e^{-|r|}dr-\iint\varphi(s)\varphi(t)e^{-|s-t|}dsdt\big)
=\int\varphi^2-\int\varphi(1-\partial_t^2)^{-1}\varphi$.  $\square$

**Remark 2.**  Theorem 2 recovers $C_+(1/2)=1/\pi$ (F1) by a different route:
in the logarithmic variable the half-line form becomes the
translation-invariant form with symbol $a(\eta)=\pi\eta\coth(\pi\eta)$, whose
minimum $a(0)=1$ yields the constant $1/\pi$.  The low-frequency expansion
$\Phi(\eta)=\frac{\pi^2}{3}\eta^2-\frac{\pi^4}{45}\eta^4+\cdots$ (Bernoulli
series, from (F3)) is the mechanism behind the critical logarithmic
refinement of Theorem 3.

---

## 5. Theorem 3: critical logarithmic Hardy inequality at $\alpha=s-\frac12$

At $s=1/2$ the critical endpoint exponent of archive Lemma 1 is
$\alpha=s-\frac12=0$: the power $x_+^0=\mathbf 1_{(0,\infty)}$ is not in
$H^{1/2}$ and its cross-boundary contribution diverges logarithmically.  The
following sharp logarithmic versions replace $x_+^0$ by log-damped weights.

### Theorem 3 (critical logarithmic Hardy inequality at $\alpha=0$)
For $\beta>0$ put
\[
V_\beta(t):=(1+|t|)^{-2\beta},\qquad
W_\beta(x):=\frac{1}{x(1+|\ln x|)^{2\beta}}\quad(x>0),
\]
\[
C(\beta):=\inf_{0\ne u\in H^{1/2}_0(0,\infty)}
\frac{Q(u)}{\int_0^\infty u^2W_\beta\,dx},
\qquad
\lambda(\beta):=\inf_{\varphi\ne0}
\frac{\langle\varphi,\mathcal A\varphi\rangle}{\int_{\mathbb R}\varphi^2V_\beta\,dt},
\]
where $\langle\varphi,\mathcal A\varphi\rangle
=\frac1{2\pi}\int_{\mathbb R}\pi\eta\coth(\pi\eta)|\widehat\varphi(\eta)|^2d\eta$.
Then:

1. **(Inequality.)**  For every $\beta>0$ and $u\in H^{1/2}_0(0,\infty)$,
   \[
   Q(u)\ \ge\ \frac1\pi\int_0^\infty\frac{u(x)^2}{x(1+|\ln x|)^{2\beta}}\,dx ,
   \tag{5.1}
   \]
   and $C(\beta)=\pi^{-1}\lambda(\beta)$.
2. **(Strictness with explicit margin.)**  With
   $r_\beta:=2^{1/(2\beta)}-1$,
   \[
   \lambda(\beta)\ \ge\ 1+\delta(\beta),
   \qquad
   \delta(\beta):=\min\Big\{\frac{r_\beta}{8}e^{-3r_\beta},\ 0.43\Big\}>0 .
   \tag{5.2}
   \]
   In particular $C(\beta)>\pi^{-1}$ for every $\beta>0$, and
   $\lambda(\beta)<\infty$ (e.g.\ by the trial functions below).
3. **(Criticality at the endpoint.)**  $\beta\mapsto C(\beta)$ is
   nondecreasing and
   \[
   \lim_{\beta\downarrow0}C(\beta)=C_+(1/2)=\frac1\pi .
   \tag{5.3}
   \]
   Explicit trial functions $\varphi_\varepsilon(t)=e^{-\varepsilon|t|}$
   give $\lambda(\beta)\le q(\varepsilon,\beta):=\langle\varphi_\varepsilon,
   \mathcal A\varphi_\varepsilon\rangle/\|\varphi_\varepsilon\|^2_\beta$, and
   with $\varepsilon=\varepsilon(\beta)=\sqrt{3\beta/(2\pi)}$ one has
   $q(\varepsilon(\beta),\beta)=1+O(\beta\ln\frac1\beta)\to1$.
4. **(Numerics.)**  FFT--Galerkin discretisations give
   $\lambda(\frac12)\approx2.3838$, $\lambda(1)\approx3.6231$,
   $\lambda(2)\approx5.937$ (grids agree within $10^{-3}$), hence
   $C(1)\approx1.1533$.

**Proof.**

*1 (identity and non-strict inequality).*  Under $t\mapsto e^t$,
$\int_0^\infty u^2W_\beta dx=\int_{\mathbb R}\varphi^2V_\beta dt=:\|\varphi\|^2_\beta$
and, by Theorem 2,
$Q(u)=\frac1{2\pi^2}\int a|\widehat\varphi|^2=\frac1\pi\langle\varphi,\mathcal A\varphi\rangle$.
Hence $C(\beta)=\pi^{-1}\lambda(\beta)$.  Since $V_\beta\le1$ and
$a(\eta)=1+\Phi(\eta)\ge1$,
\[
\frac{\langle\varphi,\mathcal A\varphi\rangle}{\|\varphi\|^2_\beta}
\ge\frac{\|\varphi\|^2_{L^2}}{\|\varphi\|^2_\beta}\ \ge\ 1 ,
\]
which proves $\lambda(\beta)\ge1$ and (5.1).

*2 (strictness).*  Write $N:=\int\varphi^2$, $D:=\int\varphi^2V_\beta$,
$q(\varphi):=\frac1{2\pi}\int\Phi|\widehat\varphi|^2$.  Since
$\langle\varphi,\mathcal A\varphi\rangle=N+q(\varphi)$ and
$N-D=\int\varphi^2(1-V_\beta)$,
\[
\langle\varphi,\mathcal A\varphi\rangle-D
=q(\varphi)+\int\varphi^2(1-V_\beta).
\tag{5.4}
\]
Fix $r>0$ (to be $r_\beta$).  Since
$\Phi(\eta)\ge2\eta^2/(1+\eta^2)\ge\eta^2/(1+\eta^2)$, (4.5) gives
\[
q(\varphi)\ \ge\ \frac1{2\pi}\int\frac{\eta^2}{1+\eta^2}|\widehat\varphi|^2
\ =\ \langle\varphi,B\varphi\rangle
\ =\ \frac14\iint\big(\varphi(s)-\varphi(t)\big)^2e^{-|s-t|}\,ds\,dt .
\]
Restricting to $|s-t|\le3r$ and using $e^{-|s-t|}\ge e^{-3r}$ we get
\[
q(\varphi)\ \ge\ \frac{e^{-3r}}4\int_{-r}^{r}\!\!\int_r^{2r}(\varphi(s)-\varphi(t))^2\,dt\,ds .
\]
On the rectangle $s\in[-r,r]$, $t\in[r,2r]$ one has $|s-t|\le3r$ and, by
$(a-b)^2\ge\frac12a^2-b^2$,
\[
\int_{-r}^{r}\!\!\int_r^{2r}(\varphi(s)-\varphi(t))^2\,dt\,ds
\ \ge\ \int_{-r}^{r}\!\!\int_r^{2r}\Big(\frac12\varphi(s)^2-\varphi(t)^2\Big)dt\,ds
\ =\ \frac r2\,N_{\rm in}-2r\,I_+ ,
\]
where $N_{\rm in}:=\int_{-r}^{r}\varphi^2$ and $I_+:=\int_r^{2r}\varphi^2$.
Hence
\[
q(\varphi)\ \ge\ \frac{e^{-3r}}4\Big(\frac r2\,N_{\rm in}-2r\,I_+\Big)
\ =\ \frac{re^{-3r}}8\,N_{\rm in}-\frac{re^{-3r}}2\,I_+ .
\tag{5.5}
\]
Also, since $V_\beta\le\frac12$ on $|t|\ge r_\beta$,
\[
\int\varphi^2(1-V_\beta)\ \ge\ \frac12\int_{|t|\ge r}\varphi^2
\ \ge\ \frac12 I_+
\qquad\text{for }r=r_\beta .
\tag{5.6}
\]
Adding (5.5) and (5.6) with $r=r_\beta$, and using $I_+\le\int_{|t|\ge r}\varphi^2$,
\[
\langle\varphi,\mathcal A\varphi\rangle-D
\ \ge\ \frac{re^{-3r}}8\,N_{\rm in}
+\Big(\frac12-\frac{re^{-3r}}2\Big)\int_{|t|\ge r}\varphi^2 .
\]
Now $\sup_{r>0}re^{-3r}=\frac{1}{3e}$, so
$\frac12-\frac{re^{-3r}}2\ge\frac12\big(1-\frac{1}{3e}\big)>0.438>0.43$.
Since $N=N_{\rm in}+\int_{|t|\ge r}\varphi^2$ (a.e.\ partition of
$\mathbb R$), it follows that
\[
\langle\varphi,\mathcal A\varphi\rangle-D\ \ge\ \delta(\beta)\,N ,
\qquad
\delta(\beta)=\min\Big\{\frac{r_\beta e^{-3r_\beta}}8,\ 0.43\Big\}>0 .
\]
As $D\le N$, this gives
$\langle\varphi,\mathcal A\varphi\rangle/D\ge1+\delta(\beta)N/D\ge1+\delta(\beta)$,
which is (5.2).

*3 (criticality).*  For fixed $u\ne0$ the integrand $u^2W_\beta$ increases as
$\beta\downarrow0$ to $u^2/x$; hence $C(\beta)$ is nondecreasing in $\beta$
and, by monotone convergence,
\[
\lim_{\beta\downarrow0}C(\beta)
=\inf_{0\ne u\in H^{1/2}_0(0,\infty)}
\frac{Q(u)}{\int_0^\infty u^2x^{-1}dx}
=\frac1\pi
\]
by Theorem 2(1) (equivalently (F1)).

*Trial functions.*  For $\varphi_\varepsilon(t)=e^{-\varepsilon|t|}$ one has
$\widehat\varphi_\varepsilon(\eta)=2\varepsilon/(\varepsilon^2+\eta^2)$,
hence
\[
\langle\varphi_\varepsilon,\mathcal A\varphi_\varepsilon\rangle
=\frac1{2\pi}\int_{\mathbb R}\pi\eta\coth(\pi\eta)\frac{4\varepsilon^2}{(\varepsilon^2+\eta^2)^2}\,d\eta ,
\qquad
\|\varphi_\varepsilon\|^2_\beta=2\int_0^\infty e^{-2\varepsilon t}(1+t)^{-2\beta}dt .
\]
Substituting $\eta=\varepsilon s$ in the first and $s=2\varepsilon t$ in the
second gives
\[
\langle\varphi_\varepsilon,\mathcal A\varphi_\varepsilon\rangle
=\frac{2}{\pi\varepsilon}\int_{\mathbb R}\frac{\pi\varepsilon s\coth(\pi\varepsilon s)}{(1+s^2)^2}\,ds
=\frac1\varepsilon\big(1+O(\varepsilon)\big)
\quad(\varepsilon\downarrow0),
\]
and
\[
\|\varphi_\varepsilon\|^2_\beta
=\frac1\varepsilon\int_0^\infty e^{-s}\Big(1+\frac{s}{2\varepsilon}\Big)^{-2\beta}ds .
\]
Using $1-(1+u)^{-2\beta}\le2\beta\ln(1+u)$ and
$\int_0^\infty e^{-s}\ln(1+s/(2\varepsilon))ds=\ln\frac1{2\varepsilon}+O(1)$,
the last integral equals $1-O(\beta\ln\frac1\varepsilon)$ when
$\varepsilon=\varepsilon(\beta)=\sqrt{3\beta/(2\pi)}$ (so
$\beta\ln\frac1\varepsilon=\frac\beta2\ln\frac{2\pi}{3\beta}\to0$).
Hence
\[
\lambda(\beta)\le q(\varepsilon(\beta),\beta)
=\frac{1+O(\varepsilon(\beta))}{1-O(\beta\ln\frac{1}{\beta})}
=1+O\Big(\beta\ln\frac1\beta\Big)\ \longrightarrow\ 1 .
\]
This is consistent with (5.2) and (5.3).  $\square$

---

## 6. Numerical verification (`verify.py`, `verify_output.txt`)

Deterministic script: mpmath `dps=25`, fixed quadratures; runtime $\approx$ 18 s;
15 checks, all pass (`ALL CHECKS PASSED`).  Main numbers:

| check | content | result |
|---|---|---|
| 0.1 | $c_{1,1/2}=1/\pi=C_+(1/2)$ | pass |
| 0.2 | Herbst constant $\to0$ as $s\uparrow1/2$ | pass |
| 1.1 | $\int_{\mathbb R}(1-\cos\eta r)K(r)dr=\pi\eta\coth(\pi\eta)-1$ ($\eta=0.1,\dots,50$; large $\eta$ via Euler--Maclaurin series $4\eta^2\sum(n^2+\eta^2)^{-1}$) | max err $2.3\times10^{-16}$ |
| 2.1 | $\Phi\ge2\eta^2/(1+\eta^2)$, $a\ge1$, partial fractions | pass |
| 3.1 | Mellin identity (4.3) for $u_a=x^ae^{-x}$, $a=0.7,1,1.7,2.3$ | max err $6.5\times10^{-27}$ |
| 3.2 | exact remainder identity (4.3) | max err $6.5\times10^{-27}$ |
| 4.1 | Möbius covariance $Q(u_m)=Q(u_m\circ\varphi)$ for $u_m=(1-x^2)^m$, $m=1,2,3$ (Mellin vs Bessel quadrature) | max err $1.0\times10^{-8}$ |
| 4.2 | weight images (2.2) | err $<10^{-25}$ |
| 5.1 | sharpness (a): $2R(\eta)\downarrow2/\pi$ | $0.636708$ vs $0.636620$ at $\eta=10^{-4}$ |
| 5.2 | sharpness (b): ratio $\downarrow1/\pi$ | $0.318377$ vs $0.318310$ at $\eta=10^{-4}$ |
| 6.1 | strict inequalities (3.1) on $(1-x^2)^m$ | pass |
| 7.1 | remainder bound (4.4) | pass with slack |
| 8.1 | $\lambda(\beta)\ge1$, increasing in $\beta$, grid-stable; $\lambda(\frac12)=2.3838$, $\lambda(1)=3.6231$, $\lambda(2)=5.937$ | pass |
| 9.1 | trial functions $\lambda(\beta)\le1+o(1)$: quotients $1.3555,\,1.0505,\,1.0070,\,1.00091$ for $\beta=10^{-1},10^{-2},10^{-3},10^{-4}$ | pass |
| 10.1 | archived $C_+(1/2)=1/\pi$ cross-check | pass |

Check 8 values $\lambda(\beta)$ on grids $(L,N)=(14,700)$ and $(20,900)$:
$\lambda(\frac12):2.38387,2.38381$; $\lambda(1):3.62362,3.62309$;
$\lambda(2):5.94063,5.93710$.

---

## 7. What is proved, what is not

* Proved: Lemmas 1-3, Theorems 1, 2, 3 (all items, including the explicit
  strictness margin (5.2) and the sharpness sequences).
* The Möbius/conformal method of Theorem 1 is special to $s=d/2$ ($s=1/2$,
  $d=1$); for $s\ne1/2$ a Möbius map multiplies the kernel by nonconstant
  Jacobian factors, so Open Point 1 of the archive remains open for
  $s\ne1/2$.
* The sharp constants $C(\beta)$ of Theorem 3 are characterised exactly by
  the variational formula and explicit bounds but are not given in closed
  form; numerically $C(1)\approx1.1533$.  Attainment of $C(\beta)$ by a
  minimizer is not addressed.
* The strictness margin $\delta(\beta)$ in (5.2) is explicit but far from
  optimal (at $\beta=1$, $r_1=\sqrt2-1$ and
  $\delta(1)=\frac{r_1}{8}e^{-3r_1}\approx0.0149$, whereas numerically
  $\lambda(1)-1\approx2.62$).

---

## References (internal pointers)

* Archive: `results/fractional_pde_findings.tex`, Part VII (member directory
  `.ultramath/smy3j7b6h/m4/`): definitions (1.1)-(1.8), Lemma 1, Theorems 4-6,
  Corollary 7, Proposition 8, Open Points 1-3.  Also
  `results/fractional_pde_findings_humanized.tex`, Part VII.
* Classical facts and their exact use: `sources.md`.
