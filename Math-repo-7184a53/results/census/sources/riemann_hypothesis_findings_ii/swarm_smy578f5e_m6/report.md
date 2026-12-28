# Shifted arithmetic progressions for fractional Li positivity: an exact resonance classification

**Scope and status.** This report settles the open point left in Section 7 of the archived report `smy55x32g/m4` (and in the candidate list attached to Part I, Open Point 2 of the volume): the status of shifted arithmetic progressions \(\{c+qn:n\ge 1\}\) as order sets for the fractional Li function \(\lambda(\alpha)\).

We prove one complete dichotomy (Theorem 4.3), stated purely in terms of the elementary finite resonance condition

\[
\tag{\(\mathcal R_{c,q}\)}
\begin{cases}
\text{(E)}\ \exists k\in\mathbb Z,\quad 1\le k<q/2,\quad \cos(2\pi c k/q)\le 0,\\[2mm]
\text{or}\\[1mm]
\text{(O)}\ \exists m\in\mathbb Z_{\ge 0},\quad 1\le 2m+1<q,\quad \cos\!\big((2m+1)\pi c/q\big)=0.
\end{cases}
\]

Namely, after reducing \(c\) modulo \(q\),

* if \((\mathcal R_{c,q})\) holds, an explicit admissible off-critical quartet of a finite symmetric zero model is **strictly positive** on every order \(c+qn\); hence positivity along that shifted progression does not force the critical line even in the finite zero-model class;
* if \((\mathcal R_{c,q})\) fails, positivity of \(\lambda_{\mathcal Z}(c+qn)\) for all sufficiently large \(n\) forces every zero of every symmetric zero model of Li type to lie on \(\Re s=\tfrac12\). For the actual \(\xi\)-function this gives the labelled equivalence
  \[
  \boxed{\ \mathrm{RH}\quad\Longleftrightarrow\quad
  \lambda(c+qn)\ge 0\ \text{for all sufficiently large }n\in\mathbb N,\ }
  \]
  for every fixed pair \(c\in\mathbb R,\ q>0\) satisfying the negation of \((\mathcal R_{c,q})\).

The two resonant mechanisms are genuinely different: (E) is a \(2\pi\)-periodic even resonance (the cosine is constant and nonpositive along the shifted progression), while (O) is an odd \(\pi\)-resonance (the cosine alternates sign and must be identically zero). Both are sharp. The classification reduces to a finite trigonometric check.

As a short independent addendum we also sharpen the archived lacunary no-go constant from ratio \(8\) to ratio \(5\) and record explicit failures at integer ratios \(2,3,4\); this does not affect the main dichotomy.

**RH is not proved or assumed.** Every appearance of RH below is an equivalence or a zero-set reformulation. The required positivity along a shifted progression is not verified for \(\xi\).

---

## 1. Definitions and archived estimates

### 1.1 Symmetric zero models and the fractional Li function

Let \(\mathcal Z\) be a multiset of complex numbers in the critical strip \(0<\Re\rho<1\), invariant under both \(\rho\mapsto\bar\rho\) and \(\rho\mapsto 1-\rho\), and containing no real elements. Put \(N_{\mathcal Z}(T):=\#\{\rho\in\mathcal Z:|\rho|\le T\}\). We call \(\mathcal Z\) a **symmetric zero model of Li type** if \(N_{\mathcal Z}(T)<\infty\) for all \(T\) and

\[
N_{\mathcal Z}(T)=O(T\log T)\qquad(T\to\infty).
\tag{1.1}
\]

The nontrivial zeros of \(\xi\) (with multiplicity) form such a model by the classical Riemann–von Mangoldt bound; \(\xi\) has no real zeros in \((0,1)\), a classical fact recorded in Part I.

For \(\rho\in\mathcal Z\) put

\[
x_\rho:=1-\frac1\rho,\qquad x_\rho^\alpha:=\exp(\alpha\Log x_\rho),
\tag{1.2}
\]
with the principal logarithm. Since \(\rho\) is never real in \((0,1)\), \(x_\rho\notin(-\infty,0]\), so the branch is well defined. Also \(x_{1-\rho}=1/x_\rho\) and \(x_{\bar\rho}=\overline{x_\rho}\).

Group \(\mathcal Z\) into:

* **off-critical quartets** \(\{\rho,\bar\rho,1-\rho,1-\bar\rho\}\) with \(\Re\rho\ne\tfrac12\); choose the unique representative with \(\Re\rho>\tfrac12\) and \(\Im\rho>0\), and write
  \[
  x_\rho=e^{-a_\rho}e^{i\theta_\rho},\qquad a_\rho>0,\quad 0<\theta_\rho<\pi;
  \tag{1.3}
  \]
* **critical pairs** \(\{\rho,\bar\rho\}\) with \(\Re\rho=\tfrac12\), \(\Im\rho>0\); here \(|x_\rho|=1\) and \(x_\rho=e^{i\theta_\rho}\) with \(0<\theta_\rho<\pi\).

For \(\alpha>0\) define (following Part I, Definition 3.1)

\[
\lambda_{\mathcal Z}(\alpha):=
\sum_{\text{quartets}}4\bigl[1-\cosh(\alpha a_\rho)\cos(\alpha\theta_\rho)\bigr]
+\sum_{\text{critical pairs}}2\bigl[1-\cos(\alpha\theta_\rho)\bigr].
\tag{1.4}
\]

For \(\mathcal Z\) equal to the nontrivial zeros of \(\xi\), this is exactly the real-order Li function \(\lambda(\alpha)=\sum_\rho(1-x_\rho^\alpha)\) of Part I.

### 1.2 Archived quartet parametrization and convergence lemma

We reproduce the elementary facts from `smy55x32g/m4` that are used below, so that the argument is self-contained.

**Lemma 1.1 (Quartet parametrization).** Let \(a>0\), \(\theta\in(0,\pi)\), \(r:=e^{-a}\), \(x:=re^{i\theta}\), \(\rho:=1/(1-x)\), and \(\mathcal Z:=\{\rho,\bar\rho,1-\rho,1-\bar\rho\}\). Then \(\Im\rho>0\) and

\[
\Re\rho=\frac{1-r\cos\theta}{1-2r\cos\theta+r^2}>\frac12.
\tag{1.5}
\]

Moreover \(0<\Re\rho<1\) if and only if \(r>\cos\theta\). Thus the admissible off-critical quartets are exactly those parametrized by \(\theta\in(0,\pi)\) and \(0<a<a_*(\theta)\), where \(a_*(\theta)=-\log\cos\theta\) if \(\cos\theta>0\) and \(a_*(\theta)=+\infty\) if \(\cos\theta\le0\). For every \(\alpha>0\),

\[
\lambda_{\mathcal Z}(\alpha)=4\bigl[1-\cosh(\alpha a)\cos(\alpha\theta)\bigr].
\tag{1.6}
\]

*Proof.* We have \(\Im x=r\sin\theta>0\), so \(\Im\rho=\Im x/|1-x|^2>0\), and
\(\Re\rho=(1-r\cos\theta)/|1-x|^2\). Also
\(\Re\rho-\tfrac12=(1-r^2)/(2|1-x|^2)>0\). The inequality \(\Re\rho<1\) is equivalent to \(1-r\cos\theta<1-2r\cos\theta+r^2\), i.e. \(r\cos\theta<r^2\), i.e. \(r>\cos\theta\). The \(x\)-values of the four elements of \(\mathcal Z\) are \(re^{\pm i\theta}\) and \(r^{-1}e^{\pm i\theta}\), whose \(\alpha\)-th powers sum to \(4\cosh(\alpha a)\cos(\alpha\theta)\). \(\square\)

**Lemma 1.2 (Uniform zero bounds and absolute convergence).** For \(|\rho|\ge2\),

\[
|x_\rho-1|=\frac1{|\rho|}\le\frac12,\qquad
\bigl|\Log x_\rho\bigr|\le\frac{2}{|\rho|},
\tag{1.7}
\]
and hence, in the off-critical notation (1.3),

\[
0<a_\rho\le\frac{2}{|\rho|},\qquad 0<\theta_\rho\le\frac{2}{|\rho|},\qquad
a_\rho^2+\theta_\rho^2\le\frac4{|\rho|^2}.
\tag{1.8}
\]

The series (1.4) converges absolutely for every fixed \(\alpha>0\), uniformly on compact \(\alpha\)-sets. If \(N_{\mathcal Z}(T)\le C_N T\log T\) for \(T\ge3\), then for \(R\ge3\)

\[
\sum_{\rho\in\mathcal Z,\ |\rho|>R}\frac1{|\rho|^2}
\le 2C_N\,\frac{\log R+1}{R}.
\tag{1.9}
\]

*Proof.* The estimate \(|\Log(1-z)|\le |z|/(1-|z|)\) for \(|z|\le\frac12\) gives (1.7). For real \(u,v\) with \(|u|+|v|\le1\),

\[
|\cosh u\cos v-1|\le(u^2+v^2)e^{|u|+|v|}.
\tag{1.10}
\]
For large \(|\rho|\), apply (1.10) with \(u=\alpha a_\rho\), \(v=\alpha\theta_\rho\); the quartet term is at most \(16e\alpha^2/|\rho|^2\), while each critical-pair term is at most \(4\alpha^2/|\rho|^2\). Stieltjes summation gives
\[
\sum_{|\rho|>R}\frac1{|\rho|^2}
=2\int_R^\infty \frac{N_{\mathcal Z}(t)}{t^3}\,dt-\frac{N_{\mathcal Z}(R)}{R^2}
\le 2C_N\int_R^\infty \frac{\log t}{t^2}\,dt
=2C_N\frac{\log R+1}{R},
\]
which is (1.9) and proves convergence. \(\square\)

---

## 2. Exact single-quartet criterion for shifted progressions

Fix \(c\in\mathbb R\) and \(q>0\). Changing \(c\) by an integer multiple of \(q\) only reindexes the sequence \(\{c+qn\}\). We therefore often reduce \(c\) modulo \(q\).

For \(n\in\mathbb N\) put \(\alpha_n:=c+qn\) (restricting to those \(n\) with \(\alpha_n>0\)). For a single admissible quartet (1.6),

\[
\lambda_{\mathcal Z}(\alpha_n)=4\bigl[1-\cosh(\alpha_n a)\cos(\alpha_n\theta)\bigr].
\tag{2.1}
\]

Since \(a>0\) and \(\cosh(\alpha_n a)>0\), the quartet is nonnegative on all \(\alpha_n\) if and only if

\[
\cos(\alpha_n\theta)\le0\qquad\text{for all sufficiently large }n.
\tag{2.2}
\]

The sequence \(\alpha_n\theta=c\theta+nq\theta\pmod{2\pi}\) is a rotation orbit on the circle.

**Lemma 2.1 (Rotation-orbit dichotomy).** Let \(\theta\in(0,\pi)\). Then
\(\cos(c\theta+nq\theta)\le0\) for every \(n\in\mathbb N\) if and only if either

\[
\begin{array}{ll}
\text{(2E)}& q\theta=2\pi k\ \text{for some }k\in\mathbb Z_{\ge1}\ \text{with }2\pi k/q<\pi,
\ \text{and }\cos(c\theta)\le0,\\[1mm]
\text{or}\\[1mm]
\text{(2O)}& q\theta=(2m+1)\pi\ \text{for some }m\in\mathbb Z_{\ge0}\ \text{with }(2m+1)\pi/q<\pi,
\ \text{and }\cos(c\theta)=0.
\end{array}
\tag{2.3}
\]

Equivalently, (2.3) is precisely the pair of conditions (E) or (O) in \((\mathcal R_{c,q})\) with \(\theta=2\pi k/q\) in (2E) and \(\theta=(2m+1)\pi/q\) in (2O).

*Proof.* Write \(\beta:=q\theta/(2\pi)\pmod1\) and \(x:=c\theta/(2\pi)\pmod1\). We ask that the orbit \(x+n\beta\pmod1\) lie in the closed semicircle
\[
E:=\{\xi:\ \cos(2\pi\xi)\le0\}=[\tfrac14,\tfrac34]\pmod1.
\tag{2.4}
\]
If \(\beta\) is irrational, the orbit is dense, impossible because the complement of \(E\) is a nonempty open arc. Hence \(\beta=p/r\) with coprime integers \(p,r\), \(r\ge1\). The orbit consists of \(r\) equally spaced points of the regular \(r\)-gon. For it to lie in the closed arc \(E\) of length \(1/2\), the complement open arc of length \(1/2\) must fit in a gap between consecutive orbit points; the largest gap has length \(1/r\).

* If \(r\ge3\), then \(1/r\le1/3<1/2\), impossible.
* If \(r=2\), the two orbit points are antipodal. They lie in a closed semicircle only when they are its two endpoints, i.e. \(x\in\{\tfrac14,\tfrac34\}\pmod1\), which is \(\cos(c\theta)=0\). Here \(q\theta\) is an odd multiple of \(\pi\), giving (2O).
* If \(r=1\), then \(q\theta\in2\pi\mathbb Z\), so \(q\theta=2\pi k\) with \(k\ge1\); since \(0<\theta<\pi\), we have \(0<2\pi k/q<\pi\). The single orbit point must satisfy \(\cos(c\theta)\le0\), giving (2E).

Conversely, each of (2E) and (2O) plainly keeps the orbit in \(E\): in (2E) the cosine is constantly \(\cos(c\theta)\le0\); in (2O), \(nq\theta\equiv n\pi\pmod{2\pi}\) and \(\cos(c\theta+n\pi)=(-1)^n\cos(c\theta)=0\). \(\square\)

**Theorem 2.2 (Explicit quartet obstruction when \((\mathcal R_{c,q})\) holds).** Suppose \((\mathcal R_{c,q})\) holds. Then there exist \(\theta\in(0,\pi)\) and \(a>0\) such that the quartet \(\mathcal Z(\theta,a)\) of Lemma 1.1 is admissible and

\[
\lambda_{\mathcal Z(\theta,a)}(c+qn)>0\qquad\text{for all sufficiently large }n\in\mathbb N
\tag{2.5}
\]
(with \(c+qn>0\); if \(c\in[0,q)\) this holds for every \(n\ge1\)). In particular, positivity of the fractional Li values on the shifted progression does not force the critical line even in the class of finite symmetric zero models.

*Proof.* If (E) holds, take \(\theta=2\pi k/q\in(0,\pi)\); then \(q\theta=2\pi k\) and \(\cos(c\theta)\le0\). If (O) holds, take \(\theta=(2m+1)\pi/q\in(0,\pi)\); then \(q\theta=(2m+1)\pi\) and \(\cos(c\theta)=0\). In either case choose \(a>0\) admissible: if \(\cos\theta\le0\) any \(a>0\) works; if \(0<\cos\theta<1\), choose \(0<a<-\log\cos\theta\). Then by Lemma 2.1, \(\cos((c+qn)\theta)\le0\) for all \(n\), and by (1.6) and (2.1),
\[
\lambda_{\mathcal Z(\theta,a)}(c+qn)
=4\bigl[1-\cosh((c+qn)a)\cos((c+qn)\theta)\bigr]\ge4>0.
\]
\(\square\)

---

## 3. The lattice positivity lemma and the correlation lemma

The sufficiency direction requires a new elementary positivity fact about cosines sampled at the solutions of \(\cos(q\theta)=\cos\phi\).

**Lemma 3.1 (Cosine-lattice positivity).** Let \(q>0\) and \(0\le c\le q/2\). Assume

\[
\cos(2\pi c k/q)>0\quad\text{for every integer }k\text{ with }1\le k<q/2,
\tag{3.1}
\]
and
\[
\cos(\pi c s/q)\ne0\quad\text{for every odd integer }s\text{ with }1\le s<q.
\tag{3.2}
\]

For \(\phi\in[0,\pi]\) let
\[
\Theta(q,\phi):=\{\theta\in(0,\pi):\cos(q\theta)=\cos\phi\},
\qquad
D(q,c;\phi):=\sum_{\theta\in\Theta(q,\phi)}\cos(c\theta).
\tag{3.3}
\]
Then \(D(q,c;\phi)\ge0\) for all \(\phi\), and \(D(q,c;\phi)>0\) whenever \(\Theta(q,\phi)\ne\varnothing\).

*Proof.* The case \(c=0\) is immediate. Assume \(c>0\).

**Case \(q\le2\).** Since \(c\le q/2\le1\), we have \(q\pi\le2\pi\).

* If \(q\le1\), then \(q\pi\le\pi\). For \(\phi\in(0,q\pi)\) there is one solution \(y=q\theta=\phi\); here \(c\theta=(c/q)\phi<c\pi\le\pi/2\), so \(\cos(c\theta)>0\). For \(\phi\ge q\pi\) there are no solutions (except boundary cases with value \(1\)).
* If \(1<q\le2\), the plus solution \(y=\phi\in(0,\pi)\subset(0,q\pi)\) always exists; a minus solution \(y=2\pi-\phi\) exists exactly when \(2\pi-\phi<q\pi\), i.e. \(\phi>(2-q)\pi\). If there is no minus solution,
  \(c\theta=(c/q)\phi<(c/q)\pi\le\pi/2\) and strictly \(<\pi/2\) unless \(c=q/2\), in which case (3.2) with \(s=1\) excludes equality. If there is a minus solution, the pair contributes
  \[
  \cos\!\Big(\frac cq\phi\Big)+\cos\!\Big(\frac cq(2\pi-\phi)\Big)
  =2\cos\!\Big(\frac{\pi c}{q}\Big)\cos\!\Big(\frac cq(\pi-\phi)\Big)>0,
  \]
  because \(\cos(\pi c/q)>0\) by (3.2) with \(s=1\), and \(0<c(\pi-\phi)/q<\pi/2\).

**Case \(q>2\) and \(q/2\notin\mathbb Z\).** Let \(K\) be the largest integer \(<q/2\); thus \(K=\lfloor q/2\rfloor\ge1\). Put
\[
\gamma:=\frac{\pi c}{q},\qquad \delta:=2\gamma=\frac{2\pi c}{q}.
\]
Condition (3.1) includes \(k=1\), so \(0\le\delta<\pi/2\). If some \(k\le K\) had \(k\delta\ge\pi/2\), choosing the least such \(k\) would give \(\pi/2\le k\delta<\pi\), contradicting \(\cos(k\delta)>0\). Hence
\[
K\delta<\frac\pi2,\qquad \delta<\frac{\pi}{2K},\qquad \gamma<\frac{\pi}{4}.
\tag{3.4}
\]
In particular \(c<1\). Put \(N:=K=\lfloor q/2\rfloor\), \(A:=q\pi\), \(r:=A-2\pi N=\pi(q-2N)\in(0,2\pi)\).

Fix \(\phi\in(0,\pi)\). Let \(y=q\theta\in(0,A)\). The equation \(\cos y=\cos\phi\) on each full period \([2\pi m,2\pi(m+1)]\) has the two solutions
\(y=2\pi m+\phi\) and \(y=2\pi m+2\pi-\phi\), \(m=0,\dots,N-1\). In the remaining partial period \((2\pi N,A)\) there can be one extra solution \(y=2\pi N+\phi\) if \(\phi<r\), and one extra solution \(y=2\pi N+2\pi-\phi\) if \(2\pi-\phi<r\). Note that the second can occur only together with the first, because \(2\pi-\phi<r\) and \(\phi<\pi<2\pi-\phi<r\) imply \(\phi<r\).

Write \(\beta:=c\phi/q\in(0,\gamma)\). The contribution of the \(N\) full pairs is
\[
\begin{aligned}
P&=2\cos(\gamma-\beta)\sum_{m=0}^{N-1}\cos(\gamma+m\delta)\\
&=2\cos(\gamma-\beta)\frac{\sin(N\gamma)}{\sin\gamma}\cos(N\gamma)
=\frac{\cos(\gamma-\beta)\sin(2N\gamma)}{\sin\gamma}.
\end{aligned}
\tag{3.5}
\]
Here we used the elementary geometric-sum identity
\(\sum_{m=0}^{N-1}\cos(\gamma+m\delta)=\frac{\sin(N\delta/2)}{\sin(\delta/2)}\cos(\gamma+(N-1)\delta/2)\),
with \(\delta/2=\gamma\). The extra terms are
\[
E_+=\cos(N\delta+\beta)\quad(\text{if }\phi<r),\qquad
E_-=\cos((N+1)\delta-\beta)\quad(\text{if }2\pi-\phi<r).
\tag{3.6}
\]
Now there are three possible configurations.

1. **No extras.** Then \(D=P\). Since \(0<\beta<\gamma<\pi/2\), \(\cos(\gamma-\beta)>0\). If \(N=K\), then \(2N\gamma=N\delta<\pi/2\) by (3.4); if \(q/2\in\mathbb Z\) this case is treated below. Hence \(\sin(2N\gamma)>0\) and \(D>0\).
2. **Plus extra only.** Adding \(E_+\) and summing the resulting cosine progression gives
   \[
   D=\frac{\sin((2N+1)\gamma)\cos\beta}{\sin\gamma}.
   \tag{3.7}
   \]
   Since \(\cos\beta>0\) and \(2N+1=2K+1\), (3.4) gives
   \[
   0<(2N+1)\gamma=(2K+1)\gamma<\frac{(2K+1)\pi}{4K}<\pi,
   \]
   so \(\sin((2N+1)\gamma)>0\) and \(D>0\).
3. **Both extras.** Adding both \(E_+\) and \(E_-\) gives
   \[
   D=\frac{\sin(2(N+1)\gamma)\cos(\beta-\gamma)}{\sin\gamma}.
   \tag{3.8}
   \]
   Here \(\cos(\beta-\gamma)>0\) (because \(|\beta-\gamma|<\gamma<\pi/4\)), and
   \[
   0<2(N+1)\gamma=(N+1)\delta<\frac{\pi}{2}+\frac{\pi}{2K}\le\pi
   \]
   strictly, so \(\sin(2(N+1)\gamma)>0\) and \(D>0\). (For \(K=1\) the strict bound (3.4) still gives \((K+1)\delta<2\cdot\frac\pi2=\pi\).)

**Case \(q=2N\) even.** Here \(r=0\), so there are no extras for any \(\phi\in(0,\pi)\). Thus \(D=P=\cos(\gamma-\beta)\sin(2N\gamma)/\sin\gamma\). Condition (3.1) applies to \(k=1,\dots,N-1\). The same crossing argument gives \((N-1)\delta<\pi/2\), hence \(N\delta<(N/(N-1))(\pi/2)\le\pi\) for \(N\ge2\), strictly. Since \(N\ge2\) (as \(q>2\)), \(\sin(2N\gamma)=\sin(N\delta)>0\) and \(D>0\). (For \(q=2\) we are in the previous case \(q\le2\).)

**Boundary values.** At \(\phi=0\), the solutions in \((0,\pi)\) are \(\theta=2\pi k/q\) with \(1\le k<q/2\), so
\(D(q,c;0)=\sum_{1\le k<q/2}\cos(2\pi c k/q)>0\) by (3.1). At \(\phi=\pi\), letting \(\phi\to\pi^{-}\) in the three configurations above (the two branches merge pairwise at the odd solutions \(q\theta=(2m+1)\pi\) but the limiting sum is twice the value at \(\phi=\pi\)) gives \(2D(q,c;\pi)>0\), hence \(D(q,c;\pi)>0\). This proves the lemma. \(\square\)

**Lemma 3.2 (Correlation lemma for shifted orders).** Assume \(q>0\), \(c\in[-q/2,q/2]\), and \((\mathcal R_{c,q})\) fails. For any finite multiset \(\theta_1,\dots,\theta_M\in(0,\pi)\) there exist \(\delta_0>0\) and a strictly increasing sequence of positive integers \(n_j\to\infty\) such that

\[
\sum_{m=1}^M\cos\big((c+qn_j)\theta_m\big)\ge\delta_0>0\qquad\text{for all }j.
\tag{3.9}
\]

*Proof.* Set \(c_0:=|c|\in[0,q/2]\). Failure of \((\mathcal R_{c,q})\) is the same as (3.1)–(3.2) for \((c_0,q)\), because the relevant cosines are even in \(c\). Put
\[
\zeta_m:=e^{iq\theta_m},\qquad w_m:=e^{ic\theta_m},
\]
and let \(H:=\overline{\{(\zeta_1^n,\dots,\zeta_M^n):n\in\mathbb Z\}}\subset\mathbb T^M\), a compact abelian group. On \(H\) define
\[
F(\eta):=\Re\sum_{m=1}^M w_m\eta_m,\qquad \eta=(\eta_1,\dots,\eta_M)\in H.
\tag{3.10}
\]
Then \(F((\zeta_1^n,\dots,\zeta_M^n))=\sum_{m=1}^M\cos((c+qn)\theta_m)\).

Group the indices \(m\) into frequency classes under \(\zeta_m\sim\zeta_l\) if \(\zeta_m=\zeta_l\) or \(\zeta_m=\zeta_l^{-1}\). For a nontrivial class choose \(\chi\in\mathbb T\) equal to the common value of \(\zeta_m\) up to inversion, and split the class into \(P=\{m:\zeta_m=\chi\}\) and \(M=\{l:\zeta_l=\bar\chi\}\). Its contribution to the Fourier expansion of \(F\) on \(H\) is \(\Re(C_\chi\chi(\eta))\), where
\[
C_\chi:=\sum_{m\in P}e^{ic\theta_m}+\sum_{l\in M}e^{-ic\theta_l}.
\tag{3.11}
\]
The real part of \(C_\chi\) is
\[
\Re C_\chi=\sum_{m\in P\cup M}\cos(c\theta_m)
=\sum_{m\in P\cup M}\cos(c_0\theta_m).
\tag{3.12}
\]
All \(\theta_m\) in this class satisfy \(\cos(q\theta_m)=\cos\phi\) for the \(\phi\in[0,\pi)\) with \(\chi=e^{i\phi}\) (or its conjugate), so (3.12) is \(D(q,c_0;\phi)\) from Lemma 3.1 and is strictly positive. Hence \(C_\chi\ne0\).

For a trivial class (\(\zeta_m=1\)), its contribution is the constant \(\cos(c\theta_m)=\cos(c_0\theta_m)\). Here \(q\theta_m\in2\pi\mathbb Z\) and \(0<\theta_m<\pi\), so \(\theta_m=2\pi k/q\) with \(1\le k<q/2\); by (3.1), each such constant is strictly positive.

By orthogonality of distinct characters on the compact abelian group \(H\), all nontrivial classes having nonzero complex coefficient make \(F\) nonconstant; if all classes are trivial, \(F\) is a strictly positive constant. Let \(\mu\) be normalized Haar measure on \(H\). Nontrivial characters have integral \(0\), so
\[
\int_H F\,d\mu=\sum_{m:\,\zeta_m=1}\cos(c\theta_m)\ge0,
\tag{3.13}
\]
strictly positive if there is a trivial class. If \(F\) is nonconstant and the integral is \(0\), then \(F\) takes a positive value somewhere (a continuous nonconstant function of zero mean cannot be \(\le0\) everywhere); if the integral is positive, the same conclusion is immediate. Thus
\[
F(\eta^*)>0\quad\text{for some }\eta^*\in H.
\tag{3.14}
\]
Finally choose \(n_j\to\infty\) with \((\zeta_1^{n_j},\dots,\zeta_M^{n_j})\to\eta^*\) in \(H\). Such a sequence exists because \(H\) is the closure of the cyclic semigroup and compactness supplies arbitrarily large return times near the identity. Then \(\sum_m\cos((c+qn_j)\theta_m)=F(\beta^{n_j})\to F(\eta^*)>0\); take \(\delta_0:=F(\eta^*)/2\). \(\square\)

---

## 4. Full Li-class sufficiency and the main classification

We use the decomposition and tail estimates of the archived report `smy55x32g/m4`, reproduced here in the needed form.

**Lemma 4.1 (Dominant-quartet decomposition).** Let \(\mathcal Z\) be a symmetric zero model of Li type with at least one off-critical zero. Then there exist an attained number \(a_{\max}>0\), a finite nonempty set \(K\) of off-critical quartet representatives with \(a_\rho=a_{\max}\) for \(\rho\in K\), angles \(\theta_1,\dots,\theta_M\in(0,\pi)\) (\(M=|K|\)), and \(a_2<a_{\max}\) (with \(a_2=0\) if no other off-critical quartet exists) such that, for every \(\alpha\ge4\),

\[
\lambda_{\mathcal Z}(\alpha)
=4M-4\cosh(\alpha a_{\max})S(\alpha)+R(\alpha)+C(\alpha),
\qquad
S(\alpha):=\sum_{k=1}^M\cos(\alpha\theta_k),
\tag{4.1}
\]
where
\[
C(\alpha):=\sum_{\text{critical pairs}}2[1-\cos(\alpha\theta_\rho)]\ge0,\qquad
|C(\alpha)|=O(\alpha^2),
\tag{4.2}
\]
and
\[
R(\alpha)=o\bigl(\cosh(\alpha a_{\max})\bigr)\qquad(\alpha\to\infty).
\tag{4.3}
\]

*Proof.* Put \(a_{\max}:=\sup\{a_\rho:\rho\text{ off-critical representative}\}\). By (1.8), \(a_\rho\le2/|\rho|\to0\) as \(|\rho|\to\infty\). Hence if the supremum is positive, only finitely many representatives have \(a_\rho\ge a_{\max}/2\), so it is attained as a maximum on a finite nonempty set. Defining \(a_2\) as the maximum of the remaining \(a_\rho\)'s (or \(0\) if none) gives \(a_2<a_{\max}\). Splitting (1.4) over the dominant \(M\) quartets, the remaining quartets, and the critical pairs gives (4.1).

For the tail \(|\rho|>\alpha^2\) (\(\alpha\ge4\)), apply (1.10) with \(u=\alpha a_\rho\), \(v=\alpha\theta_\rho\):
\[
|u|+|v|\le\sqrt2\,\alpha\sqrt{a_\rho^2+\theta_\rho^2}
\le \frac{2\sqrt2\,\alpha}{|\rho|}\le\frac{2\sqrt2}{\alpha}\le1.
\]
Each tail quartet is at most \(16e\alpha^2/|\rho|^2\); summing over representatives and using (1.9) with \(R=\alpha^2\) gives a bound \(O(\log\alpha)\).

For the finite remaining quartets \(|\rho|\le\alpha^2\), each term is at most \(8\cosh(\alpha a_\rho)\le8\cosh(\alpha a_2)\), and there are at most \(N_{\mathcal Z}(\alpha^2)\le 2C_N\alpha^2\log\alpha\) zeros. Thus this part is at most \(16C_N\alpha^2(\log\alpha)\cosh(\alpha a_2)=o(\cosh(\alpha a_{\max}))\). This proves (4.3).

For critical pairs, (1.8) gives \(\theta_\rho\le2/|\rho|\) for \(|\rho|\ge2\), with finitely many exceptions bounded; hence \(\sum\theta_\rho^2<\infty\). Since \(1-\cos u\le u^2/2\),
\[
C(\alpha)\le\alpha^2\sum_{\text{critical pairs}}\theta_\rho^2=O(\alpha^2),
\]
which is (4.2). \(\square\)

**Theorem 4.2 (Shifted-progression sufficiency when \((\mathcal R_{c,q})\) fails).** Fix \(c\in\mathbb R\) and \(q>0\) such that \((\mathcal R_{c,q})\) does not hold. Let \(\mathcal Z\) be a symmetric zero model of Li type. If
\[
\lambda_{\mathcal Z}(c+qn)\ge0\qquad\text{for all sufficiently large }n\in\mathbb N,
\tag{4.4}
\]
then every \(\rho\in\mathcal Z\) satisfies \(\Re\rho=\tfrac12\).

*Proof.* Reducing \(c\) modulo \(q\) and reindexing \(n\) does not change whether (4.4) holds eventually, nor does it change \((\mathcal R_{c,q})\). Hence we may assume \(c\in[-q/2,q/2]\).

Suppose for contradiction that \(\mathcal Z\) has an off-critical zero. Use the notation of Lemma 4.1. By Lemma 3.2 applied to the dominant angles \(\theta_1,\dots,\theta_M\), there are \(\delta_0>0\) and integers \(n_j\to\infty\) such that
\[
S(c+qn_j)\ge\delta_0>0\qquad\text{for all }j.
\tag{4.5}
\]
Set \(\alpha_j:=c+qn_j\). Then \(\alpha_j\to\infty\) and \(\alpha_j>0\) for large \(j\). Evaluating (4.1) at \(\alpha=\alpha_j\) and using (4.2)–(4.3),
\[
\lambda_{\mathcal Z}(\alpha_j)
\le 4M-4\delta_0\cosh(\alpha_j a_{\max})
+o\bigl(\cosh(\alpha_j a_{\max})\bigr)+O(\alpha_j^2)\longrightarrow-\infty,
\]
because \(a_{\max}>0\) and \(\cosh(\alpha_j a_{\max})\) dominates \(\alpha_j^2\). This contradicts (4.4) for large \(j\). Therefore \(\mathcal Z\) has no off-critical zeros. \(\square\)

### 4.1 Main theorem

**Theorem 4.3 (Exact shifted-progression classification).** Fix \(c\in\mathbb R\), \(q>0\), and let \(A_{c,q}:=\{c+qn:n\in\mathbb N\}\) (with \(c+qn>0\) eventually). Define \((\mathcal R_{c,q})\) by (E) or (O) above.

1. **Resonant failure.** If \((\mathcal R_{c,q})\) holds, then there is an admissible off-critical quartet \(\mathcal Z(\theta,a)\) such that
   \[
   \lambda_{\mathcal Z(\theta,a)}(c+qn)>0\qquad\text{for all sufficiently large }n.
   \tag{4.6}
   \]
   Thus nonnegative (indeed strictly positive) fractional Li values on \(A_{c,q}\) do not force the critical line even in the finite symmetric zero-model class.
2. **Full-class sufficiency.** If \((\mathcal R_{c,q})\) fails, then for every symmetric zero model of Li type,
   \[
   \lambda_{\mathcal Z}(c+qn)\ge0\ \text{for all sufficiently large }n
   \quad\Longrightarrow\quad
   \Re\rho=\frac12\ \text{for all }\rho\in\mathcal Z.
   \tag{4.7}
   \]
   In particular, for the nontrivial zeros of \(\xi\),
   \[
   \boxed{\ \mathrm{RH}\quad\Longleftrightarrow\quad
   \lambda(c+qn)\ge0\ \text{for all sufficiently large }n\in\mathbb N.\ }
   \tag{4.8}
   \]

*Proof.* Part 1 is Theorem 2.2. Part 2 is Theorem 4.2. For (4.8), if RH holds then all nontrivial zeros of \(\xi\) are critical pairs, so the convergent representation (1.4) gives \(\lambda(\alpha)=\sum_{\text{pairs}}2[1-\cos(\alpha\theta_\rho)]\ge0\) for every real \(\alpha>0\) (Part I, Corollary 3.3), hence for all \(c+qn>0\). Conversely, (4.7) applied to the zero set of \(\xi\) gives RH. \(\square\)

### 4.2 Elementary consequences of the finite resonance condition

The following cases make the finite check explicit. Let \(\operatorname{dist}(x,q\mathbb Z)\) denote the distance from \(x\) to the nearest integer multiple of \(q\).

**Corollary 4.4.** The following assertions hold.

1. **Homogeneous progressions.** If \(c\in q\mathbb Z\), then \((\mathcal R_{c,q})\) fails, so \(\lambda(qn)\ge0\) for all large \(n\) forces the critical line. This recovers the homogeneous theorem of `smy55x32g/m4`.
2. **Small spacing.** If \(q\le1\), then \((\mathcal R_{c,q})\) fails for every \(c\) (both ranges in (E) and (O) are empty).
3. **Small offsets.** If \(\operatorname{dist}(c,q\mathbb Z)<\tfrac12\), then \((\mathcal R_{c,q})\) fails for every \(q>0\). Indeed, after replacing \(c\) by \(c_0\in[0,q/2]\) and reducing to \(0\le c_0<1/2\), for every integer \(1\le k<q/2\) we have \(2\pi c_0 k/q<\pi/2\), so the cosines in (E) are positive; and for every odd \(1\le s<q\) we have \(\pi c_0 s/q<\pi/2\), so the cosines in (O) are nonzero.
4. **Spacing \(1<q\le2\).** The only possible trigger is (O) with \(s=1\), because there is no integer \(k\ge1\) with \(k<q/2\). Hence \((\mathcal R_{c,q})\) holds exactly when \(c\equiv q/2\pmod q\), and fails for all other shifts.
5. **Half-period shifts.** If \(q>1\) and \(c\equiv q/2\pmod q\), then (O) with \(s=1\) holds (cosine equal to \(\cos(\pi/2)=0\)), so the progression fails in the single-quartet class. Combined with item 2, \(q=1\) is the exact spacing threshold for the half-period shift.
6. **The even resonance interval.** If \(q>2\) and \(c\pmod q\in[q/4,3q/4]\), then (E) holds with \(k=1\), because \(2\pi c/q\in[\pi/2,3\pi/2]\) modulo \(2\pi\), so the progression fails in the single-quartet class.

For example:
* \(q=3,c=1\): (E) with \(k=1\), \(\theta=2\pi/3\), gives \(\lambda_{\mathcal Z}(1+3n)>0\) for all \(n\);
* \(q=4,c=1\): (E) with \(k=1\), \(\theta=\pi/2\), gives \(\lambda_{\mathcal Z}(1+4n)=4>0\);
* \(q=\tfrac32,c=\tfrac34\): (O) with \(s=1\), \(\theta=2\pi/3\), gives \(\lambda_{\mathcal Z}(\tfrac34+\tfrac32 n)=4>0\);
* \(q=\tfrac72,c=\tfrac7{12}\) (i.e. \(q/6\)): (O) with \(s=3\), \(\theta=6\pi/7\), gives \(\lambda_{\mathcal Z}(7/12+7n/2)=4>0\);
* \(q=4,c=\tfrac12\) and \(q=4,c=\tfrac9{10}\) and \(q=5,c=\tfrac1{10}\): \((\mathcal R_{c,q})\) fails, so in each case positivity on the shifted progression forces the critical line in the full Li class.

---

## 5. Addendum: lacunary no-go constant \(8\to5\)

This short section sharpens the sufficient ratio in the archived lacunary no-go theorem (`smy55x32g/m4`, Theorem 3.1) from \(8\) to \(5\), and records explicit arithmetic failures at ratios \(2,3,4\). It is independent of the shifted-progression theorem.

**Proposition 5.1 (Improved lacunary threshold).** Let \(0<\alpha_1<\alpha_2<\cdots\) tend to infinity and suppose there is \(J\) such that
\[
\alpha_{j+1}\ge 5\alpha_j\qquad\text{for all }j\ge J.
\tag{5.1}
\]
Then there exist \(\theta\in(\pi/2,\pi)\) and \(a>0\) such that the admissible off-critical quartet \(\mathcal Z(\theta,a)\) satisfies
\[
\lambda_{\mathcal Z(\theta,a)}(\alpha_j)>0\qquad\text{for every }j\ge1.
\tag{5.2}
\]
Consequently, positivity of the fractional Li values at every order of such a lacunary sequence does not force the critical line even in the class of finite symmetric zero models.

*Proof.* Put
\[
E:=\{\phi\in\mathbb R:\cos\phi\le0\}
=\bigcup_{k\in\mathbb Z}\left[2\pi k+\frac\pi2,\ 2\pi k+\frac{3\pi}2\right].
\tag{5.3}
\]
Let \(I_0:=[5\pi/8,7\pi/8]\subset(\pi/2,\pi)\), of length \(\ell_0=\pi/4\). Choose \(J_0\ge J\) so large that
\[
\alpha_{J_0}\ell_0\ge 5\pi.
\tag{5.4}
\]
We use the following elementary fact: every closed interval \(J_0'\subset\mathbb R\) of length at least \(5\pi\) contains at least two disjoint translates of the basic bad arc \(B:=[\pi/2,3\pi/2]\) by multiples of \(2\pi\). Indeed, writing \(J_0'=[u,u+L]\), the integers \(k\) satisfying
\[
\frac{u-\pi/2}{2\pi}\le k\le \frac{u+L-3\pi/2}{2\pi}
\]
form a nonempty set containing at least two integers, because the interval has length \((L-\pi)/(2\pi)\ge2\).

Set \(I_{J_0-1}:=I_0\). Inductively, suppose a closed interval \(I_{j-1}\subset I_0\) of length \(\ell_{j-1}\) has been chosen with \(\alpha_j\ell_{j-1}\ge5\pi\). On \(I_{j-1}\), the map \(\theta\mapsto\alpha_j\theta\) runs over a closed interval of length at least \(5\pi\), so its preimage under \(\alpha_j\theta\) contains at least two disjoint closed subintervals of length exactly \(\pi/\alpha_j\) on which \(\cos(\alpha_j\theta)\le0\). Choose one of them and call it \(I_j\); set \(\ell_j:=\pi/\alpha_j\). Since \(\alpha_{j+1}\ge5\alpha_j\),
\[
\alpha_{j+1}\ell_j\ge 5\alpha_j\cdot\frac{\pi}{\alpha_j}=5\pi,
\]
so the induction continues.

Thus for every \(j\ge J_0\) the set
\[
K_j:=\{\theta\in I_0:\cos(\alpha_i\theta)\le0\text{ for all }J_0\le i\le j\}
\]
contains at least \(2^{j-J_0+1}\) disjoint closed intervals. Nested compactness and binary branching show that
\[
K:=\bigcap_{j\ge J_0}K_j
\]
is uncountable. For each fixed \(i<J_0\), the set \(\{\theta\in I_0:\alpha_i\theta\in2\pi\mathbb Z\}\) is finite. Hence we may choose
\[
\theta\in K\setminus\bigcup_{i<J_0}\{\theta\in I_0:\alpha_i\theta\in2\pi\mathbb Z\}.
\tag{5.5}
\]
Then \(\theta\in I_0\subset(\pi/2,\pi)\), so \(\cos\theta<0\) and any \(a>0\) is admissible. For \(i<J_0\), put \(c_i:=\cos(\alpha_i\theta)<1\). If \(c_i\le0\), no restriction on \(a\) is needed; if \(0<c_i<1\), the inequality \(\cosh(\alpha_i a)c_i<1\) holds for \(0<a<\operatorname{arccosh}(1/c_i)/\alpha_i\). Choose \(a>0\) smaller than all these finitely many positive bounds. Then
\[
\cosh(\alpha_i a)\cos(\alpha_i\theta)<1\qquad(i<J_0),
\]
while for \(i\ge J_0\), \(\cos(\alpha_i\theta)\le0<1\) and hence \(\cosh(\alpha_i a)\cos(\alpha_i\theta)\le0<1\). By (1.6), \(\lambda_{\mathcal Z(\theta,a)}(\alpha_i)>0\) for every \(i\ge1\). \(\square\)

**Proposition 5.2 (Integer ratios \(2,3,4\) fail explicitly).** For \(r\in\{2,3,4\}\) let \(\alpha_j=r^j\) (\(j\ge1\)). Then there is a fixed admissible quartet \(\mathcal Z\) with \(\lambda_{\mathcal Z}(\alpha_j)>0\) for all \(j\), as follows:

* \(r=2\): take \(\theta=2\pi/3\) and any \(a>0\). Since \(2^j\equiv1\) or \(2\pmod3\), \(\cos(2^j\theta)=-\tfrac12\), so
  \[
  \lambda_{\mathcal Z}(2^j)=4\left[1+\tfrac12\cosh(2^j a)\right]>0.
  \]
* \(r=3\): take \(\theta=\pi/2\) and any \(a>0\). Since \(3^j\) is odd, \(\cos(3^j\pi/2)=0\), so \(\lambda_{\mathcal Z}(3^j)=4>0\).
* \(r=4\): take \(\theta=2\pi/3\) and any \(a>0\). Since \(4^j\equiv1\pmod3\), \(\cos(4^j\theta)=\cos(2\pi/3)=-\tfrac12\), so
  \[
  \lambda_{\mathcal Z}(4^j)=4\left[1+\tfrac12\cosh(4^j a)\right]>0.
  \]

All three angles lie in \((0,\pi)\) and satisfy \(\cos\theta\le0\), so every \(a>0\) is admissible by Lemma 1.1.

Thus \(5\) is optimal among integer geometric ratios; the exact real threshold lies in \([4,5]\) and is not settled here (we do not claim sharpness below \(5\)).

---

## 6. Deterministic verification

The file `verify.py` in this directory is deterministic (no random input) and runs at 60–70 decimal digits with `mpmath`. It checks:

1. the quartet identity (1.6) and admissibility for several parameter pairs, including all new explicit failures;
2. the elementary tail inequality (1.10) on a deterministic grid and the bound (1.7);
3. the exact finite resonance classifier \((\mathcal R_{c,q})\) on a table of rational and irrational cases, including invariance under \(c\mapsto c+q\) and \(c\mapsto -c\), and the zero boundary cases from (E)/(O);
4. the single-quartet obstruction (Theorem 2.2): for each triggering case it constructs \(\theta\), verifies \(\cos((c+qn)\theta)\le0\) for a run of \(n\), checks \(\lambda_{\mathcal Z}(c+qn)>0\), and compares the direct four-zero sum with the formula (1.6);
5. the cosine-lattice positivity of Lemma 3.1 on a grid of \(\phi\) for several parameter pairs satisfying (3.1)–(3.2), and checks the boundary equality \(D=0\) at the excluded resonant boundary \(q=4,c=1\);
6. the correlation mechanism of Lemma 3.2 and Theorem 4.2: for several parameter pairs with \((\mathcal R_{c,q})\) false, finite multi-quartet Li-type models attain \(\lambda_{\mathcal Z}(c+qn)<0\) at explicit small \(n\); and for a four-angle frequency class the cosine sum becomes strictly positive on its periodic orbit;
7. the lacunary construction of Proposition 5.1 for \(\alpha_j=5^j\), including the two-child count at each step, and the explicit counterexample quartets for ratios \(2,3,4\) in Proposition 5.2.

The saved standard output is `verify_output.txt`, ending with `ALL CHECKS PASSED`. Numerical checks corroborate algebra and inequalities; they are not used in the proofs.

---

## 7. Scope, limitations, and what is not claimed

* **No proof of RH.** Every RH statement is a labelled equivalence or zero-set reformulation. The positivity condition in (4.8) is not verified for \(\xi\).
* **Resonant side is a finite-model obstruction.** Theorem 2.2 constructs an admissible off-critical quartet of a finite symmetric zero model; it is not a counterexample to RH for \(\xi\). The sufficiency side applies to all symmetric zero models of Li type, in particular to the zero set of \(\xi\).
* **Only shifted progressions are classified here.** Other sparse order sets (e.g. \(\lfloor j\log j\rfloor\), general nonlinear sequences) are not touched. The lacunary addendum sharpens the sufficient ratio from \(8\) to \(5\) but does not determine the exact real ratio threshold; it only shows that integer ratios \(2,3,4\) fail and ratio \(\ge5\) succeeds.
* **No Euler product is used.** The sufficiency proof uses only discreteness of zeros, the Li-type bound \(N_{\mathcal Z}(T)=O(T\log T)\), elementary trigonometry, and compact-group characters.
* **No literature-priority claim.** The proof is self-contained and uses only classical compact-group orthogonality, zero-counting, and elementary estimates; the classification of shifted progressions is new relative to the archived project reports to our knowledge.
* **Not reproving archived results.** Part I's definitions/Corollary 3.3 and the zero-model quartet/tail framework of `smy55x32g/m4` are used as recorded background and reproduced only where needed for self-containedness.

---

## Appendix A. Notation and resonance checklist

* \(x_\rho=1-1/\rho\); \(a_\rho=-\log|x_\rho|\), \(\theta_\rho=\arg x_\rho\in(0,\pi)\) for the off-critical representative with \(\Re\rho>1/2,\Im\rho>0\).
* \(\lambda_{\mathcal Z}(\alpha)=\sum_{\text{quartets}}4[1-\cosh(\alpha a_\rho)\cos(\alpha\theta_\rho)]+\sum_{\text{pairs}}2[1-\cos(\alpha\theta_\rho)]\).
* Quartet parametrization: \(x=e^{-a}e^{i\theta}\), \(\rho=1/(1-x)\); admissible iff \(e^{-a}>\cos\theta\).
* Shifted progression \(A_{c,q}=\{c+qn:n\in\mathbb N\}\); reduce \(c\) modulo \(q\) (or to \([-q/2,q/2]\) for the sufficiency proof).
* Resonance condition \((\mathcal R_{c,q})\):
  \[
  \begin{cases}
  \text{(E)}\ \exists k\in\mathbb Z,\ 1\le k<q/2,\ \cos(2\pi ck/q)\le0;\\
  \text{(O)}\ \exists m\ge0,\ 1\le 2m+1<q,\ \cos((2m+1)\pi c/q)=0.
  \end{cases}
  \]
* \((\mathcal R_{c,q})\) holds \(\iff\) a single off-critical quartet can be chosen strictly positive on all sufficiently large orders \(c+qn\).
* \((\mathcal R_{c,q})\) fails \(\implies\) nonnegative fractional Li values at all sufficiently large orders \(c+qn\) force every zero of every Li-type symmetric zero model onto \(\Re s=1/2\).
