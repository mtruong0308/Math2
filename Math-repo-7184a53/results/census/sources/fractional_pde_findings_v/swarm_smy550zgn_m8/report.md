# Boundary asymptotics and sharp Sobolev threshold for the spectral half-Laplacian with boundary-singular forcing on $(-1,1)$

**Member:** `m8` (swarm `smy550zgn`, direction `d9`).
**Files of this directory:** `report.md` (this file, complete proof), `sources.md`, `verify.py`, `verify_output.txt`.

**Scope and status.** This report addresses the boundary-singular part of
Part I, Open Point 5 of `results/fractional_pde_findings.tex`
("Lower regularity forcing": forcing in $H^{-1/2}$ or with boundary
singularities).  We do **not** prove the full Besov-space mapping for all
$f\in H^{-1/2}$; instead we settle a concrete exact family: for
$0<\beta<1$,
$$
f_\beta(x):=(1-x^2)^{-\beta}\in H^{-1/2}(-1,1),
\qquad
u_\beta(x):=\int_{-1}^1 G_S(x,y)\,f_\beta(y)\,dy,
$$
where $G_S$ is the archived exact Green kernel of
$A_S:=(-\Delta_D)^{1/2}$ on $(-1,1)$.  We compute:
1. the exact boundary-layer coefficient
   $$
   u_\beta(1-\delta)=A(\beta)\,\delta^{1-\beta}+O_\beta(\delta),
   \qquad
   A(\beta)=\frac{2^{-\beta}\cot(\pi\beta/2)}{1-\beta},
   $$
   equivalently $u_\beta(x)/(1-x^2)^{1-\beta}\to
   \cot(\pi\beta/2)/(2(1-\beta))$ as $x\to\pm1$;
2. the matching derivative asymptotic
   $$
   u_\beta'(1-\delta)=-2^{-\beta}\cot(\pi\beta/2)\,
   \delta^{-\beta}+O_\beta(1);
   $$
3. the sharp zero-extension Sobolev threshold: if $U_\beta$ is the zero
   extension of $u_\beta$ to $\mathbb R$, then
   $$
   U_\beta\in H^\sigma(\mathbb R)
   \quad\Longleftrightarrow\quad
   \sigma<\frac32-\beta .
   $$

At $\beta=\frac12$ this gives $u_{1/2}(x)\sim\sqrt{1-x^2}$ and
$U_{1/2}\in H^\sigma\iff\sigma<1$.  As $\beta\downarrow0$, the coefficient
$A(\beta)\delta^{1-\beta}$ has residue $2/(\pi\beta)$ and reproduces the
archived leading critical boundary term $\frac{2}{\pi}\delta\log(1/\delta)$
of constant forcing.  The archived constant-forcing expansions are **not**
re-proved and are used only for comparison.  No step of the proof uses
numerics; `verify.py` gives deterministic corroboration.  No
literature-priority claim is made.

---

## 0. Setting, imported facts and notation

Let $\Omega=(-1,1)$.  The Dirichlet Laplacian $-\Delta_D$ has the
orthonormal eigenpairs
$$
\lambda_n=\Big(\frac{n\pi}{2}\Big)^2,\qquad
\varphi_n(x)=\sin\frac{n\pi(x+1)}2,\qquad n\ge1,
$$
and $A_S=(-\Delta_D)^{1/2}$ acts by
$A_S\varphi_n=(\lambda_n)^{1/2}\varphi_n=\frac{n\pi}{2}\varphi_n$.
The following exact Green kernel is an **archived accepted result**
(`results/fractional_pde_findings_ii/swarm_smy4zvbn2_m5/report.md`,
Theorem A), imported here without re-proof:
$$
G_S(x,y)=\frac1\pi\log
 \frac{\cos\frac{\pi(x+y)}4}{\sin\frac{\pi|x-y|}4},
 \qquad x,y\in(-1,1),\ x\ne y.
\tag{0.1}
$$
By that result, for every suitable forcing $f$ (in particular for all
$f\in L^2(-1,1)$ and for the integrable $f_\beta$ below),
$$
u(x)=\int_{-1}^1G_S(x,y)f(y)\,dy
\quad\Longleftrightarrow\quad
A_Su=f\ \text{ weakly},\qquad u(\pm1)=0,
\tag{0.2}
$$
and $A_S^{-1}$ is the integral operator with kernel (0.1).

For $0<\beta<1$ define
$$
f_\beta(x):=(1-x^2)^{-\beta},\qquad
u_\beta(x):=\int_{-1}^1G_S(x,y)(1-y^2)^{-\beta}\,dy .
\tag{0.3}
$$

**Admissibility of $f_\beta$.**  Choose $r\in(1,1/\beta)$ (possible because
$\beta<1$).  Then
$$
\int_{-1}^1|f_\beta(x)|^r\,dx
 =\int_{-1}^1(1-x^2)^{-\beta r}\,dx
 =B\!\left(\frac12,1-\beta r\right)<\infty ,
\tag{0.4}
$$
so $f_\beta\in L^r(\Omega)$.  Since $r>1$, $r'=r/(r-1)<\infty$, and the
classical one-dimensional Sobolev embedding
$H^{1/2}_0(-1,1)\subset L^{r'}(-1,1)$ (indeed
$H^{1/2}(\mathbb R)\subset L^q(\mathbb R)$ for every finite $q\ge2$)
yields
$$
\left|\int_{-1}^1f_\beta\varphi\right|
 \le \|f_\beta\|_{L^r}\|\varphi\|_{L^{r'}}
 \le C_r\|f_\beta\|_{L^r}\|\varphi\|_{H^{1/2}_0}
$$
for all $\varphi\in H^{1/2}_0(-1,1)$.  Hence
$f_\beta\in H^{-1/2}(-1,1):=(H^{1/2}_0(-1,1))^*$ for every
$0<\beta<1$.  The integral (0.3) converges absolutely because $G_S$ has
only a logarithmic diagonal singularity and $f_\beta\in L^1(\Omega)$.

Near the right endpoint write $x=1-\delta$ and $y=1-\eta$ with
$0<\delta<1$, $0<\eta<2$.  Then
$$
x+y=2-\delta-\eta,\qquad
\cos\frac{\pi(x+y)}4=\sin\frac{\pi(\delta+\eta)}4,
\qquad |x-y|=|\delta-\eta|,
\qquad
1-y^2=\eta(2-\eta).
$$
Consequently (0.1) gives the exact representation used throughout:
$$
u_\beta(1-\delta)
 =\frac1\pi\int_0^2
 L_\delta(\eta)\,\eta^{-\beta}(2-\eta)^{-\beta}\,d\eta ,
\tag{0.5}
$$
where
$$
L_\delta(\eta):=
 \log\frac{\sin\frac{\pi(\delta+\eta)}4}
           {\sin\frac{\pi|\delta-\eta|}4}\ge0,
 \qquad 0<\delta<1,\ 0<\eta<2.
\tag{0.6}
$$
Indeed the ratio is $\ge1$: writing $A=\pi(\delta+\eta)/4$,
$B=\pi|\delta-\eta|/4$, one has
$\sin A-\sin B=2\cos\frac{A+B}2\sin\frac{A-B}2\ge0$ on the relevant
range.  Also $G_S(-x,-y)=G_S(x,y)$ and $f_\beta(-y)=f_\beta(y)$, hence
$u_\beta$ is even; $u_\beta$ is smooth in the interior by (0.1), and
Theorem 1 below shows $u_\beta(x)\to0$ as $x\to\pm1$.

---

## 1. Main results

> **Theorem 1 (exact boundary asymptotic).**  Let $0<\beta<1$.  Then, as
> $\delta\downarrow0$,
> $$
> \boxed{\quad
> u_\beta(1-\delta)
>   =A(\beta)\,\delta^{1-\beta}+O_\beta(\delta),
> \qquad
> A(\beta):=\frac{2^{-\beta}\cot(\pi\beta/2)}{1-\beta}.
> \quad}
> \tag{1.1}
> $$
> Equivalently, in terms of the boundary-defining weight $1-x^2$,
> $$
> \lim_{x\to\pm1}\frac{u_\beta(x)}{(1-x^2)^{1-\beta}}
>   =\frac{\cot(\pi\beta/2)}{2(1-\beta)}.
> \tag{1.2}
> $$
> In particular $u_\beta(1-\delta)=\sqrt2\,\delta^{1/2}+O(\delta)$ when
> $\beta=\frac12$.

> **Theorem 2 (exact derivative asymptotic).**  Let $0<\beta<1$.  Then
> $u_\beta\in C^1(-1,1)$ with the principal-value representation (2.1)
> below, and as $\delta\downarrow0$,
> $$
> \boxed{\quad
> u_\beta'(1-\delta)
>   =-2^{-\beta}\cot(\pi\beta/2)\,\delta^{-\beta}+O_\beta(1).
> \quad}
> \tag{1.3}
> $$
> Note $(1-\beta)A(\beta)=2^{-\beta}\cot(\pi\beta/2)$.

> **Theorem 3 (sharp zero-extension Sobolev threshold).**  Let
> $U_\beta$ be the extension of $u_\beta$ by $0$ outside $(-1,1)$.  Then
> $U_\beta\in L^2(\mathbb R)$, and for every $\sigma\ge0$,
> $$
> \boxed{\quad
> U_\beta\in H^\sigma(\mathbb R)
> \quad\Longleftrightarrow\quad
> \sigma<\frac32-\beta .
> \quad}
> \tag{1.4}
> $$
> In particular $U_\beta\in H^{1/2}_0(-1,1)$ and $u_\beta$ is the unique
> weak solution in $H^{1/2}_0(-1,1)$ of $A_Su_\beta=f_\beta$.

The proof of Theorem 1 occupies Sections 2--3, Theorem 2 is proved in
Section 4, and Section 5 proves Theorem 3 together with the power-function
Sobolev criterion it uses.

---

## 2. The scaling integral and its exact value

Define, for $0<\beta<1$,
$$
I(\beta):=\int_0^\infty
 \log\frac{1+t}{|1-t|}\,t^{-\beta}\,dt.
\tag{2.1}
$$
The logarithmic factor is positive, behaves like $2t$ as $t\downarrow0$
and like $2/t$ as $t\to\infty$; hence the integral converges absolutely
for $0<\beta<1$.

> **Lemma 2.1 (exact scaling integral).**  For every $0<\beta<1$,
> $$
> I(\beta)=\frac{\pi\cot(\pi\beta/2)}{1-\beta}.
> \tag{2.2}
> $$

*Proof.*  Split at $t=1$ and substitute $t=1/s$ in the second half:
$$
I(\beta)
 =\int_0^1\log\frac{1+t}{1-t}
   \bigl(t^{-\beta}+t^{\beta-2}\bigr)\,dt .
$$
On $(0,1)$,
$\log\frac{1+t}{1-t}=2\sum_{k=0}^\infty\frac{t^{2k+1}}{2k+1}>0$.
Termwise integration is justified by Tonelli.  Since
$\int_0^1t^{2k+1-\beta}dt=\frac1{2k+2-\beta}$ and
$\int_0^1t^{2k+\beta-1}dt=\frac1{2k+\beta}$, we get
$$
I(\beta)
 =2\sum_{k=0}^\infty\frac1{2k+1}
   \left(\frac1{2k+2-\beta}+\frac1{2k+\beta}\right)
 =4\sum_{k=0}^\infty
   \frac1{(2k+\beta)(2k+2-\beta)}.
$$
Using partial fractions,
$$
\frac{4}{(2k+\beta)(2k+2-\beta)}
 =\frac{2}{1-\beta}
 \left(\frac1{2k+\beta}-\frac1{2k+2-\beta}\right),
$$
and therefore, with $\psi=\Gamma'/\Gamma$,
$$
I(\beta)
 =\frac{1}{1-\beta}
 \sum_{k=0}^\infty\left(
   \frac1{k+\beta/2}-\frac1{k+1-\beta/2}\right)
 =\frac{\psi(1-\beta/2)-\psi(\beta/2)}{1-\beta}.
$$
The classical reflection formula
$\psi(1-z)-\psi(z)=\pi\cot(\pi z)$ at $z=\beta/2$ gives (2.2).
$\square$

We shall also use the following elementary estimates.

> **Lemma 2.2.**  (i) For $0<x\le\pi/2$,
> $$
> \left|\cot x-\frac1x\right|\le x .
> \tag{2.3}
> $$
> (ii) Let $F(x):=\log(\sin x/x)$ for $0<x\le\pi/2$ and $F(0):=0$.
> Then for $0\le x,y\le\pi/2$,
> $$
> |F(x)|\le x^2,\qquad
> |F(x)-F(y)|\le\frac12|x^2-y^2| .
> \tag{2.4}
> $$
> (iii) For $t\ge2$,
> $$
> \log\frac{t+1}{t-1}\le\frac4t .
> \tag{2.5}
> $$

*Proof.*  (i) We have
$$
\cot x-\frac1x=\frac{x\cos x-\sin x}{x\sin x}.
$$
Since $\frac{d}{dx}(x\cos x-\sin x)=-x\sin x$, the identity
$x\cos x-\sin x=-\int_0^x t\sin t\,dt$ holds, so
$|x\cos x-\sin x|\le\int_0^xt^2dt=x^3/3$.  Moreover
$\sin x\ge2x/\pi$ on $[0,\pi/2]$ by concavity, so
$|x\sin x|\ge2x^2/\pi$ and the ratio is at most
$\pi x/6\le x$.
(ii) $F'(x)=\cot x-1/x$, so (2.3) gives
$|F(x)-F(y)|\le|\int_y^x t\,dt|=\frac12|x^2-y^2|$; taking $y=0$
gives $|F(x)|\le x^2/2\le x^2$.
(iii) For $t\ge2$, $\log((t+1)/(t-1))=\log(1+2/(t-1))
\le2/(t-1)\le4/t$. $\square$

---

## 3. Proof of Theorem 1

Fix $0<\beta<1$ and let $0<\delta<\frac14$.  From (0.5) write
$u_\beta(1-\delta)=\frac1\pi(I_<+I_>)$ with
$$
I_<:=\int_0^{1/2}L_\delta(\eta)\eta^{-\beta}(2-\eta)^{-\beta}d\eta,
\qquad
I_>:=\int_{1/2}^2L_\delta(\eta)\eta^{-\beta}(2-\eta)^{-\beta}d\eta .
$$

### 3.1 The outer integral $I_>$

For $\eta\in[\frac12,2]$ and $0<\delta<\frac14$ we have
$A=\pi(\delta+\eta)/4\in[\pi/8,9\pi/16]$,
$B=\pi(\eta-\delta)/4\in[\pi/16,\pi/2]$ (because $\eta>\delta$).
At $\delta=0$, $L_0(\eta)=0$.  Differentiating in $\delta$,
$$
\partial_\delta L_\delta(\eta)
 =\frac\pi4\bigl(\cot A+\cot B\bigr),
$$
which is bounded uniformly on the rectangle by a constant $C$.
Thus $|L_\delta(\eta)|\le C\delta$.  Since
$\int_{1/2}^2\eta^{-\beta}(2-\eta)^{-\beta}d\eta<\infty$, we obtain
$$
|I_>|\le C_\beta\delta .
\tag{3.1}
$$

### 3.2 The inner integral $I_<$

Substitute $\eta=\delta t$ in $I_<$:
$$
I_<=\delta^{1-\beta}\int_0^{1/(2\delta)}
 L_\delta(\delta t)\,t^{-\beta}(2-\delta t)^{-\beta}\,dt .
\tag{3.2}
$$
Put $a=\pi\delta/4$.  For $0<t<1/(2\delta)$ we have
$a(1+t)=\pi(\delta+\eta)/4\le3\pi/16<\pi/2$ and
$a|1-t|\le3\pi/16$, so Lemma 2.2(ii) applies and gives
$$
L_\delta(\delta t)
 =\log\frac{1+t}{|1-t|}
  +F\!\bigl(a(1+t)\bigr)-F\!\bigl(a|1-t|\bigr),
\tag{3.3}
$$
with
$$
\left|F\!\bigl(a(1+t)\bigr)-F\!\bigl(a|1-t|\bigr)\right|
 \le \frac{a^2}{2}\left|(1+t)^2-(1-t)^2\right|
 =2a^2t
 =\frac{\pi^2}{8}\,\delta^2t .
\tag{3.4}
$$
Also, for $0\le\delta t\le\frac12$,
$$
\left|(2-\delta t)^{-\beta}-2^{-\beta}\right|
 \le C_\beta\,\delta t .
\tag{3.5}
$$
Finally, by (2.5), $L_0(t)=\log((1+t)/|1-t|)\le4/t$ for $t\ge2$, so
$$
\int_{1/(2\delta)}^\infty L_0(t)t^{-\beta}\,dt
 \le4\int_{1/(2\delta)}^\infty t^{-1-\beta}\,dt
 \le C_\beta'\delta^\beta .
\tag{3.6}
$$

Starting from (3.2), replace $(2-\delta t)^{-\beta}$ by $2^{-\beta}$,
replace $L_\delta(\delta t)$ by $L_0(t)$, and extend the integral from
$t=1/(2\delta)$ to $\infty$.  Using (3.4)--(3.6) (and $L_\delta\le
L_0+C\delta^2t$, $L_0(t)\le4/t$ for large $t$), every error term is
$O_\beta(\delta)$ after multiplication by the prefactor
$\delta^{1-\beta}$:
* the factor error from (3.5) contributes
  $\lesssim\delta^{1-\beta}\delta\int_0^{1/(2\delta)}L_0(t)t^{1-\beta}dt
   +\delta^{1-\beta}\delta^3\int_0^{1/(2\delta)}t^{2-\beta}dt=O(\delta)$;
* the sinc error (3.4) contributes
  $\lesssim\delta^{1-\beta}\delta^2\int_0^{1/(2\delta)}t^{1-\beta}dt
   =O(\delta)$;
* the tail beyond $1/(2\delta)$ is $O(\delta)$ by (3.6).
Hence
$$
I_< =2^{-\beta}\delta^{1-\beta}I(\beta)+O_\beta(\delta).
\tag{3.7}
$$
Combining (3.1), (3.7) with Lemma 2.1, and multiplying by $1/\pi$,
gives
$$
u_\beta(1-\delta)
 =\frac{2^{-\beta}I(\beta)}{\pi}\,\delta^{1-\beta}+O_\beta(\delta)
 =A(\beta)\delta^{1-\beta}+O_\beta(\delta),
$$
which is (1.1).  Since $1-x^2=(1-x)(1+x)=2\delta-\delta^2$ and
$(2-\delta)^{1-\beta}\to2^{1-\beta}$ as $\delta\downarrow0$, (1.1) is
equivalent to (1.2).  The case $\beta=\frac12$ uses
$A(\frac12)=2^{-1/2}\cot(\pi/4)/(1/2)=\sqrt2$.  This proves Theorem 1.
$\square$

**Remark (the constant-forcing limit).**  As $\beta\downarrow0$,
$A(\beta)\delta^{1-\beta}=(1/\pi)\delta^{1-\beta}I(\beta)$ and
$I(\beta)=\pi/(\frac\pi2\beta)+O(1)=2/\beta+O(1)$.  More precisely
$\beta A(\beta)\to2/\pi$; together with
$\delta^{1-\beta}=\delta e^{\beta\log(1/\delta)}$ this recovers the
archived critical leading term
$\frac{2}{\pi}\delta\log(1/\delta)$.  This is only a consistency remark;
the constant-forcing expansion is archived and is not claimed here.

---

## 4. The derivative asymptotic (Theorem 2)

For $x=1-\delta$ and $y=1-\eta$, differentiation of (0.1) on the two
sides of $x=y$ gives
$$
\partial_xG_S(1-\delta,1-\eta)
 =-\frac14\left[\cot\frac{\pi(\delta+\eta)}4
 -\operatorname{sgn}(\delta-\eta)\,
   \cot\frac{\pi|\delta-\eta|}4\right],
 \qquad \eta\ne\delta .
\tag{4.1}
$$
Since $f_\beta$ is smooth near the interior point $x\in(-1,1)$,
$u_\beta$ is differentiable there and
$$
u_\beta'(1-\delta)
 =-\frac14\operatorname{PV}\int_0^2
 \left[\cot A-\operatorname{sgn}(\delta-\eta)\cot B\right]
 \eta^{-\beta}(2-\eta)^{-\beta}\,d\eta ,
\tag{4.2}
$$
where $A=\pi(\delta+\eta)/4$, $B=\pi|\delta-\eta|/4$; the principal
value is at $\eta=\delta$.  This proves the representation formula
stated in Theorem 2.

Fix $0<\delta<\frac14$ and split the integral in (4.2) at $\eta=\frac12$.

### 4.1 The part $\eta\in[\frac12,2]$

Here $\eta>\delta$, $A\in[\pi/8,9\pi/16]$ and
$B\in[\pi/16,\pi/2]$, so the bracket in (4.1) is bounded uniformly.
Therefore the contribution of $[\frac12,2]$ to (4.2) is
$O_\beta(1)$.

### 4.2 The part $\eta\in(0,\frac12)$

Here $0<A,B<3\pi/16<\pi/2$.  By Lemma 2.2(i),
$\cot X=X^{-1}+R(X)$ with $|R(X)|\le X$.  Consequently
$$
\cot A-\operatorname{sgn}(\delta-\eta)\cot B
 =\frac{4}{\pi}\left(\frac1{\delta+\eta}-\frac1{\delta-\eta}\right)
  +R_1(\eta),
\tag{4.3}
$$
where $|R_1(\eta)|\le A+B\le\pi(\delta+\eta)/2$ (with $\delta$ small),
and the equality is understood in the principal-value sense at
$\eta=\delta$.  The $R_1$-term contributes at most
$$
C\int_0^{1/2}(\delta+\eta)\eta^{-\beta}(2-\eta)^{-\beta}d\eta
 =O_\beta(1).
$$
For the model term, using
$\frac1{\delta+\eta}-\frac1{\delta-\eta}
 =\frac{-2\eta}{\delta^2-\eta^2}$ and the prefactor $-\frac14\cdot\frac4\pi$,
we obtain
$$
u_\beta'(1-\delta)
 =\frac{2}{\pi}\operatorname{PV}\int_0^{1/2}
   \frac{\eta^{1-\beta}}{(\delta^2-\eta^2)(2-\eta)^\beta}\,d\eta
   +O_\beta(1).
\tag{4.4}
$$
Substitute $\eta=\delta t$:
$$
\frac{2}{\pi}\operatorname{PV}\int_0^{1/2}
   \frac{\eta^{1-\beta}}{(\delta^2-\eta^2)(2-\eta)^\beta}\,d\eta
 =\frac{2}{\pi}\delta^{-\beta}\operatorname{PV}
 \int_0^{1/(2\delta)}
 \frac{t^{1-\beta}}{(1-t^2)(2-\delta t)^\beta}\,dt .
\tag{4.5}
$$

> **Lemma 4.1.**  For every $0<\beta<1$, as $\delta\downarrow0$,
> $$
> \operatorname{PV}\int_0^{1/(2\delta)}
> \frac{t^{1-\beta}}{(1-t^2)(2-\delta t)^\beta}\,dt
> =2^{-\beta}J_\beta+O_\beta(\delta^\beta),
> \tag{4.6}
> $$
> where
> $$
> J_\beta:=\operatorname{PV}\int_0^\infty\frac{t^{1-\beta}}{1-t^2}\,dt
>   =-\frac{1-\beta}{2}\,I(\beta).
> \tag{4.7}
> $$

*Proof.*  For $0\le t\le1/(2\delta)$ one has $\delta t\le\frac12$,
so (3.5) gives
$|(2-\delta t)^{-\beta}-2^{-\beta}|\le C_\beta\delta t$.  Away from
$t=1$ this is integrable against $t^{1-\beta}/|1-t^2|$ on
$(0,1/(2\delta))$ and contributes $O_\beta(\delta^\beta)$.  Near
$t=1$, write $t=1+u$; the difference of the two weights is smooth in
$u$ and $O_\beta(\delta)$, while the principal value of $(1-t^2)^{-1}$
against a $C^1$ test function is bounded; this again gives
$O_\beta(\delta)$.  Finally, for $t\ge1/(2\delta)\ge2$ one has
$|1-t^2|\ge t^2/2$, so the truncated tail of the model integral is at
most
$$
2\int_{1/(2\delta)}^\infty t^{-1-\beta}\,dt
 =O_\beta(\delta^\beta).
$$
This proves (4.6).  For (4.7), integrate by parts using
$\frac{d}{dt}\log\frac{1+t}{|1-t|}=\frac{2}{1-t^2}$ and
$\frac{d}{dt}\frac{t^{1-\beta}}{1-\beta}=t^{-\beta}$:
the boundary terms at $0$ and $\infty$ vanish because $0<\beta<1$, and
$$
I(\beta)
 =-\frac{2}{1-\beta}
   \operatorname{PV}\int_0^\infty\frac{t^{1-\beta}}{1-t^2}\,dt
 =-\frac{2}{1-\beta}J_\beta .
$$
$\square$

Combining (4.4)--(4.7) and Lemma 2.1,
$$
u_\beta'(1-\delta)
 =\frac{2}{\pi}\delta^{-\beta}\,2^{-\beta}
  \left(-\frac{1-\beta}{2}I(\beta)\right)+O_\beta(1)
 =-2^{-\beta}\cot(\pi\beta/2)\,\delta^{-\beta}+O_\beta(1).
$$
This proves Theorem 2. $\square$

**Consequence for the remainder in Theorem 1.**  Define
$r_\beta(\delta):=u_\beta(1-\delta)-A(\beta)\delta^{1-\beta}$ for
$0<\delta<\frac14$.  Theorem 2 gives
$$
r_\beta'(\delta)
 =-u_\beta'(1-\delta)-A(\beta)(1-\beta)\delta^{-\beta}
 =O_\beta(1),
\tag{4.8}
$$
so $r_\beta$ is Lipschitz on $(0,\frac14)$ and
$r_\beta(\delta)=O_\beta(\delta)$ (also $r_\beta(\delta)\to0$ as
$\delta\downarrow0$ by Theorem 1).  This derivative bound is used in
the Sobolev proof below.

---

## 5. Sharp Sobolev threshold (Theorem 3)

We use the standard characterization of the Bessel-potential Sobolev
spaces on $\mathbb R$:
for $0<\sigma<1$,
$$
\|w\|_{H^\sigma(\mathbb R)}^2
 \asymp \|w\|_{L^2}^2+
 \iint_{\mathbb R^2}\frac{|w(x)-w(y)|^2}{|x-y|^{1+2\sigma}}\,dx\,dy,
\tag{5.1}
$$
and for $\sigma\ge1$,
$$
w\in H^\sigma(\mathbb R)
\quad\Longleftrightarrow\quad
w\in H^{\sigma-1}(\mathbb R),\ w'\in H^{\sigma-1}(\mathbb R),
\tag{5.2}
$$
where $w'$ is the distributional derivative.  We also use that a bounded
compactly supported function belongs to $H^\tau(\mathbb R)$ for every
$0<\tau<\frac12$.

### 5.1 A power-function Sobolev lemma

> **Lemma 5.1.**  Let $0<\varepsilon\le\frac14$, let
> $\chi\in C_c^\infty([0,\infty))$ satisfy $\chi=1$ on $[0,\varepsilon]$,
> and let $A\ne0$, $\alpha\in(-\frac12,1)\setminus\{0\}$.  Define
> $$
> h(t):=\chi(t)\bigl(A t^\alpha+r(t)\bigr)\quad(t>0),
> \qquad h(t):=0\quad(t\le0).
> $$
> Assume:
> * if $0<\alpha<1$, then $|r(t)|\le Ct$ and $|r'(t)|\le C$ on
>   $(0,\varepsilon)$;
> * if $-\frac12<\alpha<0$, then $|r(t)|\le C$ on $(0,\varepsilon)$.
>
> Then for every $0<\sigma<1$:
> 1. if $\sigma<\alpha+\frac12$, then $h\in H^\sigma(\mathbb R)$;
> 2. if $\alpha+\frac12<1$ and
>    $\sigma\in[\alpha+\frac12,1)$, then
>    $h\notin H^\sigma(\mathbb R)$.

*Proof.*  We may split $h=\chi A t^\alpha+\chi r$; multiplication by
the smooth compactly supported cutoff and restriction to a neighborhood
of $0$ preserve the claimed integrability/divergence because
$\chi=1$ near $0$.

Consider first the model part.  For $0<\epsilon\le\varepsilon$,
substituting $y=xt$ in the double integral on $(0,\epsilon)^2$ gives
$$
\int_0^\epsilon\!\!\int_0^\epsilon
 \frac{|x^\alpha-y^\alpha|^2}{|x-y|^{1+2\sigma}}\,dx\,dy
 =2J_{\alpha,\sigma}\int_0^\epsilon x^{2\alpha-2\sigma}\,dx,
\tag{5.3}
$$
where
$$
J_{\alpha,\sigma}:=\int_0^1
 \frac{|1-t^\alpha|^2}{(1-t)^{1+2\sigma}}\,dt .
\tag{5.4}
$$
For $\alpha\in(0,1)$ the integrand in (5.4) is bounded near $t=0$ and
behaves like $|1-t^\alpha|^2/(1-t)^{1+2\sigma}\sim
\alpha^2(1-t)^{1-2\sigma}$ near $t=1$, so $J_{\alpha,\sigma}<\infty$
for all $0<\sigma<1$.  For $\alpha\in(-\frac12,0)$, near $t=0$ the
integrand behaves like $t^{2\alpha}$ (integrable because
$2\alpha>-1$), and near $t=1$ again like $(1-t)^{1-2\sigma}$; hence
$J_{\alpha,\sigma}<\infty$ for all $0<\sigma<1$.  Since
$$
\int_0^\epsilon x^{2\alpha-2\sigma}\,dx<\infty
\quad\Longleftrightarrow\quad
\sigma<\alpha+\frac12,
\tag{5.5}
$$
the model part satisfies the membership in item 1.  The cross integral
with the region $x>0, y<0$ (where $h(y)=0$) equals
$$
2\int_0^\epsilon x^{2\alpha}\,dx
 \int_0^\infty\frac{du}{(x+u)^{1+2\sigma}}
 =\frac{1}{\sigma}\int_0^\epsilon x^{2\alpha-2\sigma}\,dx,
\tag{5.6}
$$
which obeys the same criterion (5.5).  Contribution from the region
where $x$ or $y$ is away from $0$ is finite for $0<\sigma<1$ because
$\chi(t)t^\alpha$ is smooth away from $0$ and smooth at the support
boundary of $\chi$.

For the remainder $\chi r$, recall $h$ is defined on $(0,\varepsilon)$
and extended by $0$ for $t\le0$.
* If $0<\alpha<1$, then $r$ and $r'$ are bounded on $(0,\varepsilon)$
  and $r(t)=O(t)$; hence $\chi r$ is Lipschitz and compactly supported,
  so $\chi r\in H^1(\mathbb R)\subset H^\sigma(\mathbb R)$ for
  $0<\sigma<1$.
* If $-\frac12<\alpha<0$, then $\chi r$ is bounded and compactly
  supported, hence belongs to $H^\sigma(\mathbb R)$ for
  $0<\sigma<\frac12$.

In both cases $\sigma<\alpha+\frac12$ implies $\sigma<\frac12$ in the
negative $\alpha$ case, and the cross term between $\chi A t^\alpha$ and
$\chi r$ is controlled by Cauchy--Schwarz in the seminorm (5.1).  This
proves item 1.

For item 2, assume $\alpha+\frac12<1$ and
$\sigma\in[\alpha+\frac12,1)$.  Restrict the Gagliardo integral to
$x\in(0,\varepsilon)$ and $y=\theta x$ with
$\theta\in[\frac12,\frac34]$, so $y\in(0,\varepsilon)$ and $\chi=1$.
Then
$$
h(x)-h(\theta x)
 =A(1-\theta^\alpha)x^\alpha
  +r(x)-r(\theta x).
$$
If $0<\alpha<1$, the Lipschitz bound gives
$|r(x)-r(\theta x)|\le C(1-\theta)x$, while
$|A(1-\theta^\alpha)x^\alpha|\ge c_\theta x^\alpha$; since
$\alpha<1$, for $x$ small enough we have
$|h(x)-h(\theta x)|\ge c_1 x^\alpha$.  If
$-\frac12<\alpha<0$, then $x^\alpha\to\infty$ while $r(x)-r(\theta x)$
is bounded, so again $|h(x)-h(\theta x)|\ge c_1 x^\alpha$ for small
$x$.  Using $dy=x\,d\theta$ and
$|x-y|=x(1-\theta)\ge\frac14x$,
$$
\iint\frac{|h(x)-h(y)|^2}{|x-y|^{1+2\sigma}}dx\,dy
 \ge c_2\int_0^{\varepsilon_0}
   x^{2\alpha-2\sigma}\,dx=\infty
$$
because $\sigma\ge\alpha+\frac12$.  Thus $h\notin H^\sigma(\mathbb R)$.
$\square$

### 5.2 Application to $u_\beta$

It remains to transfer Lemma 5.1 to $u_\beta$ and to handle
$\sigma\ge1$.

Near the right endpoint set $t=\delta=1-x$ and
$h_+(t):=u_\beta(1-t)$.  By Theorem 1 and (4.8),
$$
h_+(t)=A(\beta)t^{1-\beta}+r_\beta(t),\qquad
|r_\beta(t)|=O_\beta(t),\quad |r_\beta'(t)|=O_\beta(1),
\quad 0<t<\tfrac14.
\tag{5.7}
$$
Near the left endpoint, evenness of $u_\beta$ gives the same expansion
in $t=1+x$.  In the interior $(|x|\le\frac12)$, $u_\beta$ is smooth
because $G_S$ is smooth off the diagonal and $f_\beta$ is smooth there
(and the diagonal logarithmic singularity is integrable).  Applying
Lemma 5.1 near each endpoint with $\alpha=1-\beta\in(0,1)$, and using
a standard smooth partition of unity to split off the interior and the
two boundary neighborhoods, gives for every $0<\sigma<1$:
$$
U_\beta\in H^\sigma(\mathbb R)
\quad\Longleftrightarrow\quad
\sigma<\frac32-\beta.
\tag{5.8}
$$

We now examine $\sigma\ge1$.

**Case $\beta>\frac12$.**  Then $\frac32-\beta<1$.  Already (5.8) gives
failure for $\sigma\in[\frac32-\beta,1)$, and for any $\sigma\ge1$ we
have $H^\sigma(\mathbb R)\subset H^{\sigma_0}(\mathbb R)$ with any
$\sigma_0\in[\frac32-\beta,1)$, so failure persists.  Thus (1.4) holds
for all $\sigma\ge0$.

**Case $\beta=\frac12$.**  Here (5.8) gives membership for all
$\sigma<1$ and failure at any $\sigma_0\in[\frac12,1)$; it remains to
exclude $\sigma=1$.  Since $u_\beta$ is continuous up to the endpoints
with value $0$, its zero extension is weakly differentiable and its
distributional derivative equals $u_\beta'$ on $(-1,1)$ and $0$
outside.  By Theorem 2 with $\beta=\frac12$,
$u_\beta'(1-\delta)=-\delta^{-1/2}+O(1)$ as $\delta\downarrow0$, so
$u_\beta'\notin L^2(-(1),1)$ (the integral of $\delta^{-1}$ diverges).
Hence $U_\beta\notin H^1(\mathbb R)$ by (5.2), and therefore
$U_\beta\notin H^\sigma(\mathbb R)$ for all $\sigma\ge1$.  This proves
(1.4) for $\beta=\frac12$.

**Case $0<\beta<\frac12$.**  Then $\frac32-\beta>1$.  Since
$u_\beta'(1-\delta)=O(\delta^{-\beta})$ and $2\beta<1$, we have
$u_\beta'\in L^2(-1,1)$; together with $u_\beta\in L^2$ and
$u_\beta(\pm1)=0$ this gives $U_\beta\in H^1(\mathbb R)$.  More
precisely, the distributional derivative $D_\beta:=U_\beta'$ satisfies
near the right endpoint
$$
D_\beta(x)= -c_\beta(1-x)^{-\beta}+O_\beta(1),
 \qquad c_\beta:=2^{-\beta}\cot(\pi\beta/2)>0,
\tag{5.9}
$$
and near the left endpoint $D_\beta$ is the negative of this by
oddness of $u_\beta'$; away from the endpoints $D_\beta$ is smooth.
Apply Lemma 5.1 to $D_\beta$ with exponent
$\alpha'=-\beta\in(-\frac12,0)$ and remainder $O(1)$.  Since
$\alpha'+\frac12=\frac12-\beta<1$, for every
$0<\tau<1$ we get
$$
D_\beta\in H^\tau(\mathbb R)
\quad\Longleftrightarrow\quad
\tau<\frac12-\beta
\quad\text{(within }0<\tau<1\text{)}.
\tag{5.10}
$$
Now if $1\le\sigma<\frac32-\beta$, put $\tau=\sigma-1$; then
$0\le\tau<\frac12-\beta$, so if $\tau=0$ then $D_\beta\in L^2$ and if
$\tau>0$ then $D_\beta\in H^\tau$ by (5.10).  By (5.2) and
$U_\beta\in H^1$, we get $U_\beta\in H^\sigma(\mathbb R)$.  Conversely,
if $U_\beta\in H^\sigma$ for some $\sigma\ge\frac32-\beta$, then
$D_\beta\in H^{\sigma-1}$; setting
$\tau_0:=\frac12-\beta$ (so $0<\tau_0\le\sigma-1<1$) and using
$H^{\sigma-1}\subset H^{\tau_0}$ contradicts the failure part of
(5.10).  Thus no
$\sigma\ge\frac32-\beta$ is possible.  This completes the proof of
Theorem 3 for $0<\beta<\frac12$. $\square$

**Unique weak solution.**  Since $\frac32-\beta>\frac12$ for every
$0<\beta<1$, Theorem 3 gives $U_\beta\in H^{1/2}(\mathbb R)$ with
$U_\beta=0$ outside $(-1,1)$, i.e. $u_\beta\in H^{1/2}_0(-1,1)$.  To
identify the equation, take any $\varphi\in C_c^\infty(-1,1)$.  By the
archived Green-kernel identity $A_S\int_{-1}^1G_S(\cdot,y)\varphi(y)dy
=\varphi$ and symmetry of $G_S$,
$$
\langle u_\beta,A_S\varphi\rangle
 =\int_{-1}^1f_\beta(y)
   \left(\int_{-1}^1G_S(x,y)(A_S\varphi)(x)\,dx\right)dy
 =\int_{-1}^1f_\beta(y)\varphi(y)\,dy,
$$
where Fubini is justified by the logarithmic bound on $G_S$ and
$\varphi\in C_c^\infty$.  The right-hand side is the dual pairing
$\langle f_\beta,\varphi\rangle$, so $u_\beta$ is the unique solution
in $H^{1/2}_0(-1,1)$ because $A_S$ is self-adjoint and coercive on that
space. $\square$

---

## 6. Consistency, remarks, and limitations

1. **Special values.**
   * $\beta=\frac12$: $A(\frac12)=\sqrt2$ and
     $u_{1/2}(x)\sim\sqrt{1-x^2}$ as $x\to\pm1$; the weighted
     coefficient in (1.2) equals $1$.  The Sobolev threshold is
     $\sigma<1$.
   * $\beta\downarrow0$: $\beta A(\beta)\to2/\pi$, and the leading
     boundary term $\frac{2}{\pi}\delta\log(1/\delta)$ of archived
     constant forcing is recovered as a limit, not re-proved.
   * $\beta\uparrow1$: the boundary exponent $1-\beta$ tends to $0$,
     the Sobolev threshold $\frac32-\beta$ tends to $\frac12$, and
     $f_\beta$ ceases to be integrable at the endpoint when
     $\beta\ge1$.

2. **What is new.**  The exact family $f_\beta\in H^{-1/2}$ with its
   closed-form boundary coefficient, derivative asymptotic and sharp
   zero-extension Sobolev threshold (Theorems 1--3).  The boundary
   exponent $1-\beta$ varies continuously across $(0,1)$, showing that
   within $H^{-1/2}$ forcing the pointwise boundary exponent and the
   Sobolev threshold are not uniform.

3. **What is not claimed.**  This is not a complete Besov-space
   characterization of $A_S^{-1}(H^{-1/2})$, nor a theorem for general
   $f\in H^{-1/2}$ with multiple or oscillating boundary singularities.
   No higher-dimensional analogue and no literature-priority claim is
   made.

4. **Numerical corroboration.**  `verify.py` checks deterministically
   (fixed mpmath precision, no randomness): the kernel transformation,
   the exact integral formula (2.2) on a $\beta$-grid, the closed-form
   coefficients $A(\beta)$ and their limits, the boundary expansion and
   weighted quotient at several $\delta$, the even symmetry, the
   derivative asymptotic and its agreement with finite differences, and
   the power-model Sobolev scaling on both sides of the threshold.  Its
   output is saved in `verify_output.txt` and ends with
   `ALL CHECKS PASSED`.  Numerics corroborate and do not replace the
   analytic proof.
