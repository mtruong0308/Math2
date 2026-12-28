# The fractional quartic obstacle on balls in $\mathbb R^n$: exact solution, sharp threshold and uniqueness

## Scope and status

This note continues the archived report `smy4zvbn2/m6`, which solved the fractional
quadratic obstacle problem for $\varphi_{A,R}(x)=A(R^2-|x|^2)_+$ on balls in $\mathbb R^n$
and left open the higher-power obstacles $A(R^2-|x|^2)_+^p$, $p\ne1$ (Part III of the archive,
*Open points*, item 2).

We settle the case $p=2$. For every $n\ge1$ and every $0<s<\min(1,n/2)$ we construct an
explicit decaying complementarity solution for

$$
\varphi(x)=A(R^2-|x|^2)_+^2,\qquad A>0,\quad R>0 .
$$

The contact set is the closed ball $\overline{B_a}$ with the exact radius

$$
a=R\sqrt{\rho_s},\qquad
\rho_s=\frac{n-2s+2-2\sqrt{s(n-2s+2)/n}}{n+2}\in(0,1),
$$

the source $(-\Delta)^s u$ is an explicit positive two-term density supported in
$\overline{B_a}$, the solution is $C^1(\mathbb R^n)$ across the free boundary, and it is
strictly larger than $\varphi$ outside $\overline{B_a}$ and decays like $|x|^{2s-n}$.
At $s\ge n/2$ (within $0<s<1$, i.e. $n=1$ and $1/2\le s<1$, and the order-two endpoint
$n=2,s=1$) the archived no-go theorem applies to this obstacle as well. By the archived
global uniqueness theorem the constructed solution is unique in the decaying
complementarity class. The analogous $p=1$ statements are the archived theorem and are
not claimed as new; the new content is $p=2$, where the source has two terms and the
exterior comparison is a genuinely new hypergeometric connection identity.

No claim of literature priority is made.

---

## 1. Notation, classical facts and archived inputs

Let $n\ge1$, $0<s<\min(1,n/2)$, and put

$$
q:=\frac n2,\qquad \beta:=q-s>0,\qquad
m:=\sqrt{n-2s+2},\qquad \lambda:=\sqrt{\frac{s}{n}} .
\tag{1.1}
$$

Then $\beta>0$, $m>2\lambda$ and, with

$$
\rho:=\frac{m(m-2\lambda)}{n+2}\in(0,1),\qquad a:=R\sqrt{\rho},
\tag{1.2}
$$

we have $0<a<R$. Indeed $m^2-4\lambda^2=\frac{(n+2)(n-2s)}{n}>0$ and
$n+2-m(m-2\lambda)=2\lambda(n\lambda+m)>0$.

We use the fractional Laplacian $(-\Delta)^s$ with Fourier multiplier $|\xi|^{2s}$ and the
Riesz kernel normalization of the archive: for $0<s<n/2$,
$(-\Delta)^s(|x|^{2s-n}/(R_n c_{n,s}))=\delta_0$ with $R_n=1/c_{n,s}>0$, so
$(-\Delta)^s P[f]=R_n f$ for
$P[f](x)=\int_{\mathbb R^n}|x-y|^{2s-n}f(y)\,dy$. In particular for

$$
V_\gamma(x):=\int_{B_a}|x-y|^{2s-n}(a^2-|y|^2)^\gamma\,dy
\tag{1.3}
$$

one has $(-\Delta)^sV_\gamma=R_n(a^2-|x|^2)^\gamma\mathbf 1_{B_a}$, whenever the integral
converges.

**Archived inputs (`smy4zvbn2/m6`).**

* **(A1) Master ball identities (Theorem 1 of the archive).** For $0<s<n/2$ and
  $\gamma>-1$, $|x|<a$,
  $$
  V_\gamma(x)=
  \frac{\pi^q\Gamma(s)\Gamma(\gamma+1)}{\Gamma(q)\Gamma(1+\gamma+s)}
  a^{2s+2\gamma}\,
  {}_2F_1\!\Big(q-s,-(\gamma+s);q;\frac{|x|^2}{a^2}\Big).
  \tag{1.4}
  $$
  For $\gamma>-2s$ and $r=|x|>a$,
  $$
  V_\gamma(x)=
  \frac{\pi^q\Gamma(\gamma+1)}{\Gamma(q+\gamma+1)}
  a^{n+2\gamma}r^{2s-n}\,
  {}_2F_1\!\Big(q-s,1-s;q+\gamma+1;\frac{a^2}{r^2}\Big).
  \tag{1.5}
  $$
* **(A2) Sharp no-go (Theorem 3 of the archive).** For $n=1$ and $1/2\le s<1$, and for
  $n=2,s=1$, there is no decaying complementarity solution with finite compactly supported
  nonnegative source. Its proof only uses $\varphi\ge0$ and $\varphi(0)>0$: the far field
  of $G_s*\mu$ is a negative multiple of $|x|^{2s-1}$ (respectively of $\log|x|$ at
  $s=n/2$), so positive mass contradicts $u\ge\varphi\ge0$ at infinity, while zero mass
  forces $u\equiv0$ and contradicts $u(0)\ge\varphi(0)>0$.
* **(A3) Global uniqueness (Theorem 4 of the archive).** For $n\ge1$ and $0<s<n/2$,
  there is at most one decaying complementarity solution (with finite compactly supported
  source) for any obstacle.

**Classical hypergeometric facts.** For parameters for which the expressions are defined:

* Euler transformation (for $|\arg(1-z)|<\pi$):
  $$
  {}_2F_1(a,b;c;z)=(1-z)^{\,c-a-b}{}_2F_1(c-a,c-b;c;z).
  \tag{1.6}
  $$
* Connection formula at $z=1$: with $t=1-z$ and $d=c-a-b\notin\mathbb Z$,
  $$
  {}_2F_1(a,b;c;z)=
  \frac{\Gamma(c)\Gamma(d)}{\Gamma(c-a)\Gamma(c-b)}
  {}_2F_1(a,b;1-d;t)
  +\frac{\Gamma(c)\Gamma(-d)}{\Gamma(a)\Gamma(b)}
  t^d{}_2F_1(c-a,c-b;d+1;t).
  \tag{1.7}
  $$
* Euler integral (for $0<a<c$):
  $$
  {}_2F_1(a,b;c;t)
  =\frac{\Gamma(c)}{\Gamma(a)\Gamma(c-a)}
  \int_0^1 u^{a-1}(1-u)^{c-a-1}(1-tu)^{-b}\,du .
  \tag{1.8}
  $$
* Derivative formula:
  $$
  \frac{d}{dt}\,{}_2F_1(a,b;c;t)=\frac{ab}{c}\,{}_2F_1(a+1,b+1;c+1;t).
  \tag{1.9}
  $$
* Gamma identities: $\Gamma(z+1)=z\Gamma(z)$ and
  $\Gamma(1+z)\Gamma(1-z)=\pi z/\sin(\pi z)$ for $0<z<1$.

All classical facts are standard; see `sources.md`.

---

## 2. Main theorem

Define the positive constants

$$
d_1:=\frac{8\sqrt{s}\,\sin(\pi s)\,\Gamma(q+1)}
{\pi^{q+1}\sqrt n\,(n-2s)(1-s)m},
\qquad
d_2:=\frac{8\sin(\pi s)\,\Gamma(q+2)}
{\pi^{q+1}(n-2s)(2-s)(1-s)m^2}.
\tag{2.1}
$$

For $A,R>0$ set $C_1:=A R^2 d_1$, $C_2:=A d_2$, and

$$
u(x):=C_1V_{1-s}(x)+C_2V_{2-s}(x)
=A R^2d_1V_{1-s}(x)+A d_2V_{2-s}(x).
\tag{2.2}
$$

### Theorem

Let $n\ge1$, $0<s<\min(1,n/2)$, $A>0$, $R>0$. Let $\rho$ and $a=R\sqrt{\rho}$ be as in
(1.2), $\varphi(x)=A(R^2-|x|^2)_+^2$, and let $u$ be given by (2.2). Then:

1. $u\in C^1(\mathbb R^n)$ is radial, $u(x)=A(R^2-|x|^2)^2=\varphi(x)$ for $|x|\le a$,
   and $u(x)>\varphi(x)$ for every $|x|>a$.
2. In $\mathcal S'(\mathbb R^n)$,
   $$
   (-\Delta)^su(x)
   =A R_n\,(a^2-|x|^2)^{1-s}
   \big(R^2d_1+d_2(a^2-|x|^2)\big)\mathbf 1_{B_a}(x)=:\mu(x).
   \tag{2.3}
   $$
   In particular $\mu\ge0$ is a positive bounded compactly supported density with
   $\operatorname{supp}\mu=\overline{B_a}$, and $\mu>0$ on $B_a$ because $d_1,d_2>0$ and
   $R_n>0$.
3. The contact set is exactly $\{u=\varphi\}=\overline{B_a}$; $u$ is $C^1$ across the free
   boundary $\partial B_a$ (in particular $u$ satisfies the smooth-fit condition
   $\partial_r u(a)=\partial_r\varphi(a)$).
4. For $r=|x|>a$,
   $$
   u(x)=A R^2d_1\frac{\pi^q\Gamma(2-s)}{\Gamma(q+2-s)}
     a^{n+2-2s}r^{2s-n}
     {}_2F_1\!\Big(q-s,1-s;q+2-s;\frac{a^2}{r^2}\Big)
   $$
   $$
   \qquad +A d_2\frac{\pi^q\Gamma(3-s)}{\Gamma(q+3-s)}
     a^{n+4-2s}r^{2s-n}
     {}_2F_1\!\Big(q-s,1-s;q+3-s;\frac{a^2}{r^2}\Big).
   \tag{2.4}
   $$
   In particular $u(x)>0$ for $|x|>a$ and
   $$
   u(x)\sim \Theta\,|x|^{2s-n}\to0\qquad(|x|\to\infty),
   \qquad
   \Theta:=A\pi^q\left(
     R^2d_1\frac{\Gamma(2-s)}{\Gamma(q+2-s)}\,a^{n+2-2s}
     +d_2\frac{\Gamma(3-s)}{\Gamma(q+3-s)}\,a^{n+4-2s}
   \right)>0 .
   \tag{2.5}
   $$
   Moreover $r\mapsto u(r)$ is strictly decreasing and strictly convex on $(a,\infty)$.
5. $u$ is the unique decaying complementarity solution for $\varphi$ in the class of
   (1.5) of the archive; for $n=1$ and $1/2\le s<1$ (and for $n=2,s=1$ at order two) no
   such solution exists.

---

## 3. Proof

### 3.1 Interior identity and the source

For $|x|<a$, put $z=|x|^2/a^2$. By (1.4),

$$
V_{1-s}(x)=
\frac{\pi^q\Gamma(s)\Gamma(2-s)}{\Gamma(q)\,\Gamma(2)}\,a^2
\Big(1-\Big(1-\frac{2s}{n}\Big)z\Big),
\tag{3.1}
$$

$$
V_{2-s}(x)=
\frac{\pi^q\Gamma(s)\Gamma(3-s)}{\Gamma(q)\,\Gamma(3)}\,a^4
\Big(1-\frac{2(q-s)}{q}z+\frac{(q-s)(q-s+1)}{q(q+1)}z^2\Big).
\tag{3.2}
$$

Since $a^2=R^2\rho$, substituting (2.1) and (1.2) shows that the coefficients of
$z^0,z^1,z^2$ in $C_1V_{1-s}+C_2V_{2-s}$ equal those of
$A(R^2-a^2z)^2=A R^4(1-\rho z)^2$; equivalently, one verifies the three identities

$$
\rho d_1E_1\frac q s+\rho^2d_2E_2\frac{q(q+1)}{s(1+s)}=1,
\tag{3.3}
$$

$$
-\rho d_1E_1\frac{q-s}{s}
+\rho^2d_2E_2\left(\frac{2(q+1)}{1+s}-\frac{2q(q+1)}{s(1+s)}\right)=-2\rho,
\tag{3.4}
$$

$$
\rho^2d_2E_2\left(1-\frac{2(q+1)}{1+s}+\frac{q(q+1)}{s(1+s)}\right)=\rho^2,
\tag{3.5}
$$

where $E_1=\pi^q\Gamma(2-s)\Gamma(1+s)/\Gamma(q+1)$ and
$E_2=\pi^q\Gamma(3-s)\Gamma(2+s)/(2\Gamma(q+2))$. They reduce to the two simple products

$$
E_1d_1=\frac{8s^{3/2}}{\sqrt n\,(n-2s)m},
\qquad
E_2d_2=\frac{4s(1+s)}{(n-2s)(n-2s+2)},
\tag{3.6}
$$

obtained from $\Gamma(1+a)\Gamma(1-a)=\pi a/\sin(\pi a)$ and
$\Gamma(z+1)=z\Gamma(z)$. Hence $u(x)=A(R^2-|x|^2)^2=\varphi(x)$ for $|x|\le a$.

By (1.3) and the Fourier definition of $(-\Delta)^s$ (or the archived identity quoted
before (1.3)), $(-\Delta)^sV_\gamma=R_n(a^2-|x|^2)^\gamma\mathbf 1_{B_a}$. Thus (2.2)
gives (2.3). Since $d_1,d_2>0$ (all factors in (2.1) are positive for $0<s<1$, and
$n-2s>0$), we have $\mu(x)>0$ on $B_a$ and $\operatorname{supp}\mu=\overline{B_a}$.

### 3.2 Exterior formula, positivity, decay and convexity

For $r=|x|>a$, apply (1.5) with $\gamma=1-s$ and $\gamma=2-s$, which gives (2.4).
Put $y:=a^2/r^2\in(0,1)$ and $\beta=q-s$. Then (2.4) can be written as

$$
u(r)=A R^2d_1 B_1a^2y^\beta
 {}_2F_1(q-s,1-s;q+2-s;y)
 +A d_2B_2a^4y^\beta
 {}_2F_1(q-s,1-s;q+3-s;y),
\tag{3.7}
$$

with $B_k=\pi^q\Gamma(k+1-s)/\Gamma(q+k+1-s)>0$. Since all parameters of the two
hypergeometric functions are positive, their Taylor coefficients at $y=0$ are positive;
hence $u(r)>0$ for every $r>a$. As $r\to\infty$, $y\to0$ and both hypergeometric
functions tend to $1$, so (2.5) follows from $2s-n=-2\beta<0$.

Moreover, expanding the two hypergeometric series in (3.7) yields

$$
u(r)=\sum_{j=0}^{\infty}\,\gamma_j\,r^{-2\beta-2j},
\qquad \gamma_j>0,
\tag{3.8}
$$

with absolute convergence for $r>a$ (the series is a convergent power series in
$y=a^2/r^2\in(0,1)$). Since each exponent satisfies $-2\beta-2j<0$, termwise
differentiation gives $u'(r)<0$ and $u''(r)>0$ for $r>a$. This proves the last assertions
of statement 4.

### 3.3 The regular part of the exterior formula equals the obstacle

We prove the following identity.

**Lemma 3.1.** For $r>a$ (so $y=a^2/r^2\in(0,1)$), let $t:=1-y>0$. Then the sum of the
two "regular" terms in the connection formula (1.7) applied to (3.7) is exactly
$A(R^2-r^2)^2$.

**Proof.** We use the notation

$$
d_k:=k+s,\qquad C_k:=q+k+1-s \quad(k=1,2).
$$

Apply the connection formula (1.7) to
${}_2F_1(q-s,1-s;C_k;y)$ (with $t=1-y$; note $d_k\notin\mathbb Z$):

$$
{}_2F_1(q-s,1-s;C_k;y)
=\alpha_k\,{}_2F_1(q-s,1-s;1-d_k;t)
+\beta_k\,t^{d_k}{}_2F_1(k+1,q+k;d_k+1;t),
\tag{3.9}
$$

where

$$
\alpha_k=\frac{\Gamma(C_k)\Gamma(d_k)}{\Gamma(C_k-q+s)\Gamma(C_k-1+s)}
=\frac{\Gamma(C_k)\Gamma(d_k)}{\Gamma(k+1)\Gamma(q+k)},
\qquad
\beta_k=\frac{\Gamma(C_k)\Gamma(-d_k)}{\Gamma(q-s)\Gamma(1-s)}.
\tag{3.10}
$$

Consider first the regular part, i.e. the terms with $\alpha_k$. By Euler
transformation (1.6) applied with $c=1-k-s<0$ (and $1-t=y$),

$$
{}_2F_1(q-s,1-s;1-k-s;t)
=y^{-(\beta+k)}{}_2F_1(1-k-q,-k;1-k-s;t).
$$

More explicitly, for $k=1$ and $k=2$,

$$
{}_2F_1(q-s,1-s;-s;1-y)
=y^{-(\beta+1)}{}_2F_1(-q,-1;-s;1-y)
=y^{-(\beta+1)}\left(1-\frac q s(1-y)\right),
\tag{3.11}
$$

$$
{}_2F_1(q-s,1-s;-1-s;1-y)
=y^{-(\beta+2)}{}_2F_1(-q-1,-2;-1-s;1-y)
$$

$$
=y^{-(\beta+2)}
\left[
1-\frac{2(q+1)}{1+s}(1-y)
+\frac{q(q+1)}{s(1+s)}(1-y)^2
\right],
\tag{3.12}
$$

where we used the terminating hypergeometric series in the last equalities. Multiplying
(3.11)-(3.12) by $y^\beta$ and collecting powers of $y^{-1}$ gives three coefficients.
Using (3.6) and the definitions of $\rho,d_1,d_2$, the coefficients of
$y^0,y^{-1},y^{-2}$ in the regular part of $u/(A R^4)$ equal respectively
(3.3), (3.4), (3.5), i.e. they are the coefficients of $(1-\rho/y)^2$.
Since $1-\rho/y=1-a^2/(R^2y)=(R^2-r^2)/R^2$, multiplying by $A R^4$ gives
$A(R^2-r^2)^2$. Hence the regular part equals $A(R^2-r^2)^2$. $\square$

(Alternatively, the three coefficient identities can be checked directly by substituting
(3.6) into (3.3)-(3.5); this is also done symbolically in `verify.py`.)

### 3.4 Positivity of the fractional reminder

By Lemma 3.1 it remains to show that the fractional sum in (3.9) is strictly positive
for $a<r<R$.

Put $q_0:=\dfrac{m-2\lambda}{2\lambda(2+s)}>0$. The fractional part of (3.7) is

$$
u_{\rm frac}(r)=\mathcal P\,(1-y)^{1+s}
\left[
F_1(1-y)-q_0(1-y)F_2(1-y)
\right],
\tag{3.13}
$$

where $\mathcal P>0$ and

$$
F_1(t):={}_2F_1(2,q+1;2+s;t),\qquad
F_2(t):={}_2F_1(3,q+2;3+s;t).
\tag{3.14}
$$

Indeed, in (3.7) the two fractional coefficients have opposite signs (since
$\Gamma(-1-s)>0$ and $\Gamma(-2-s)<0$); their ratio is

$$
\frac{|\text{negative coefficient}|}{\text{positive coefficient}}
=\rho\,\frac{d_2}{d_1}\,\frac{|\Gamma(-2-s)|}{\Gamma(-1-s)}
=\rho\,\frac{(q+1)\sqrt n}{\sqrt s\,(2-s)m}\cdot\frac{2-s}{2+s}
=\frac{m-2\lambda}{2\lambda(2+s)}=q_0.
\tag{3.15}
$$

Here we used $|\Gamma(-2-s)|/\Gamma(-1-s)=1/(2+s)$ and
$\Gamma(3-s)/\Gamma(2-s)=2-s$.

**Lemma 3.2.** For every $0<t\le1-\rho$,
$\;F_1(t)-q_0tF_2(t)>0$.

**Proof.** By (1.9),

$$
F_2(t)=\frac{2+s}{2(q+1)}F_1'(t).
\tag{3.16}
$$

By the Euler integral (1.8) with $a=2$, $b=q+1$, $c=2+s$,

$$
F_1(t)=s(1+s)\int_0^1u(1-u)^{s-1}(1-tu)^{-(q+1)}\,du,
\tag{3.17}
$$

$$
F_1'(t)=(q+1)s(1+s)\int_0^1u^2(1-u)^{s-1}(1-tu)^{-(q+2)}\,du.
\tag{3.18}
$$

Since $0\le u\le1$ and $t<1$, we have $(1-tu)^{-1}\le(1-t)^{-1}$. Hence

$$
\frac{tF_1'(t)}{F_1(t)}
\le (q+1)\frac{t}{1-t},
\tag{3.19}
$$

and therefore, using $2(q+1)=n+2$,

$$
q_0t\frac{F_2(t)}{F_1(t)}
=q_0\frac{2+s}{2(q+1)}\frac{tF_1'(t)}{F_1(t)}
\le \frac{m-2\lambda}{2\lambda(n+2)}\cdot (q+1)\frac{t}{1-t}
=\frac{m-2\lambda}{4\lambda}\cdot\frac{t}{1-t}.
\tag{3.20}
$$

For $t\le1-\rho$ we have $t/(1-t)\le(1-\rho)/\rho$. Since
$\rho=m(m-2\lambda)/(n+2)$ and
$1-\rho=2\lambda(n\lambda+m)/(n+2)$ (because $\lambda^2=s/n$), the last bound is

$$
\frac{m-2\lambda}{4\lambda}\cdot\frac{1-\rho}{\rho}
=\frac{n\lambda+m}{2m}.
\tag{3.21}
$$

Finally, $n\lambda<m$ is equivalent to
$n^2\lambda^2<n-2s+2$, i.e. $ns<n-2s+2$, i.e. $s(n+2)<n+2$, i.e. $s<1$,
which holds strictly under $s<\min(1,n/2)$. Thus the right-hand side of (3.20) is
strictly less than $1$, proving Lemma 3.2. $\square$

Consequently $u_{\rm frac}(r)>0$ for $a<r<R$. Together with Lemma 3.1 this gives
$u(r)>\varphi(r)=(R^2-r^2)^2$ for $a<r<R$; for $r\ge R$ we have $\varphi(r)=0$ and
$u(r)>0$ by §3.2. This proves the strict exterior inequality everywhere outside
$\overline{B_a}$.

### 3.5 Continuity, $C^1$ regularity and conclusion

At $r=a$ (i.e. $t=0$), the regular part equals $\varphi(a)$ by Lemma 3.1 and the
fractional part is $O(t^{1+s})=o(t)$; hence $u(r)\to\varphi(a)$ and
$u(r)-\varphi(a)=O(t^{1+s})$. Since $t=1-a^2/r^2\sim 2(r-a)/a$ as $r\downarrow a$,
we get $u'(a+)=\varphi'(a)$ as well. Inside $B_a$ the function $u$ equals the polynomial
$\varphi$, and outside $\overline{B_a}$ it is smooth; hence $u\in C^1(\mathbb R^n)$.
The remaining assertions of the theorem—support of $\mu$, contact set, uniqueness—follow
from (2.3), the strict inequality, and the archived global uniqueness theorem (A3).
The nonexistence assertion at and above the critical order is precisely (A2), whose
proof uses only that the obstacle is nonnegative and positive somewhere.
This completes the proof of the theorem. $\square$

---

## 4. Relation to the archive and scope

* For $p=1$ the archived quadratic obstacle uses a single term $V_{1-s}$ with density
  proportional to $(a^2-|x|^2)^{1-s}$ and smooth fit; the present theorem concerns
  only $p=2$ and does not claim the archived result as new.
* The new case $p=2$ is genuinely different: the matching condition forces two terms
  $V_{1-s}$ and $V_{2-s}$, the source density is
  $(a^2-|x|^2)^{1-s}(R^2d_1+d_2(a^2-|x|^2))$, and the exterior comparison requires the
  connection identity of Lemma 3.1 and the Euler-integral bound of Lemma 3.2.
* The theorem remains in the decaying class with finite compactly supported source.
  Non-decaying growth classes and non-compact sources at the critical order are not
  treated here. No statement of literature priority is made.

---

## 5. Verification summary (`verify.py`, `verify_output.txt`)

`verify.py` uses deterministic `mpmath` arithmetic at fixed precision and symbolic checks
and ends with `ALL CHECKS PASSED`. It checks:

1. $0<\rho<1$, $a<R$, $d_1>0$, $d_2>0$ on a parameter grid including $n=1,2,3,4$ and
   $s$ across the admissible range.
2. The algebraic identities (3.6), the coefficients (3.3)-(3.5) of the regular-part
   matching, and the positivity bound $(n\lambda+m)/(2m)<1$ of Lemma 3.2.
3. The interior identity $u(x)=A(R^2-|x|^2)^2$ for $|x|<a$ using (1.4).
4. The connection formula (1.7)/(3.9) numerically and the regular-part identity of
   Lemma 3.1.
5. Positivity of $F_1(t)-q_0tF_2(t)$ on dense grids in $0<t\le1-\rho$, and strict
   positivity of $u(r)-\varphi(r)$ for $a<r<\infty$ in all test cases.
6. The exterior formula (2.4), the decay constant (2.5), and the smooth-fit derivative
   $u'(a+)=-4Aa(R^2-a^2)$.
7. Positivity of the source density (2.3), the sign of the Riesz normalization $R_n$,
   and the archived no-go sign $c_{1,s}<0$ for $s>1/2$.
