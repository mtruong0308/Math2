# Character-twisted Lambert series: exact median Borel summation, Borel poles and exponentially small Stokes jumps

**Member:** m6 (direction `d6`, swarm `smy591bsg`).
**Scope.** Let $\chi$ be a primitive nonprincipal Dirichlet character modulo $q\ge 2$. This note settles the Dirichlet-character twist at the resonant order $r=s=0$ that archive `swarm_smy4wuytj_m6` and archive `swarm_smy57ytle_m5` explicitly left open. We prove (i) an exact median Borel-summation identity for the twisted Lambert series $F_\chi(t)=\sum_{N\ge1}\chi(N)d(N)e^{-Nt}$, (ii) its complete meromorphic Borel transform with all poles and residues at $\pm 4\pi^2m/q^2$, and (iii) the two lateral Borel sums with an explicit exponentially small Stokes jump. General fractional orders and principal/imprimitive characters are not treated.

---

## 0. Results in brief

Let $d(N)$ be the divisor function. Let $q\ge2$, let $\chi$ be a primitive nonprincipal Dirichlet character modulo $q$, and let
\[
\chi(-1)=(-1)^a,\qquad a\in\{0,1\}.
\]
Put
\[
\tau(\chi)=\sum_{r=1}^q\chi(r)e^{2\pi i r/q},\qquad
W(\chi)=\frac{i^{-a}\tau(\chi)}{\sqrt q},\qquad
\kappa:=\frac{4\pi^2}{q^2}.
\tag{0.1}
\]
Then $|W(\chi)|=1$. Define, for $t>0$,
\[
F_\chi(t):=\sum_{N\ge1}\chi(N)d(N)e^{-Nt}
=\sum_{n,k\ge1}\chi(n)\chi(k)e^{-nkt}.
\tag{0.2}
\]
The series converges absolutely for $t>0$ because $d(N)=O_\varepsilon(N^\varepsilon)$.

For $z>0$ set
\[
E_1(z):=\int_z^\infty\frac{e^{-u}}{u}\,du,\qquad
\operatorname{Ei}(z):=\operatorname{PV}\int_{-\infty}^{z}\frac{e^u}{u}\,du,
\]
and define
\[
f(z):=e^zE_1(z)-e^{-z}\operatorname{Ei}(z),\qquad
g(z):=e^zE_1(z)+e^{-z}\operatorname{Ei}(z),\qquad
h(z):=g(z)-\frac2z.
\tag{0.3}
\]

**Theorem 1 (exact median-resummation identity).** For every $t>0$:
- if $a=0$ (even character),
  \[
  \boxed{\ F_\chi(t)=\frac{2W(\chi)^2}{q t}\sum_{m=1}^{\infty}\bar\chi(m)d(m)\,
  f\!\left(\frac{\kappa m}{t}\right)\ }
  \tag{0.4}
  \]
  with absolute convergence;
- if $a=1$ (odd character),
  \[
  \boxed{\ F_\chi(t)=L(0,\chi)^2+\frac{2W(\chi)^2}{q t}
  \sum_{m=1}^{\infty}\bar\chi(m)d(m)\,
  h\!\left(\frac{\kappa m}{t}\right)\ }
  \tag{0.5}
  \]
  with absolute convergence. Equivalently, the conditionally convergent form
  \[
  F_\chi(t)=\frac{2W(\chi)^2}{q t}\sum_{m=1}^{\infty}\bar\chi(m)d(m)\,
  g\!\left(\frac{\kappa m}{t}\right)
  \tag{0.6}
  \]
  holds as well, and $L(0,\chi)^2=W(\chi)^2q\pi^{-2}L(1,\bar\chi)^2$.

The right-hand sides of (0.4) and (0.5) are the principal-value Laplace integrals of the Borel transform $B_\chi$ below; Theorem 3 shows that they are the medians of the two lateral Borel sums.

---

**Theorem 2 (asymptotic series, Borel transform, poles and residues).** As $t\to0^+$,
\[
F_\chi(t)\sim \sum_{k=0}^{\infty}A_k\,t^k,\qquad
A_k:=\frac{(-1)^k}{k!}\,L(-k,\chi)^2.
\tag{0.7}
\]
Here $L(-k,\chi)=0$ whenever $k\equiv a\pmod 2$. Define the Borel transform
\[
B_\chi(w):=\sum_{k=0}^{\infty}\frac{A_k}{k!}\,w^k
=\sum_{k=0}^{\infty}\frac{(-1)^k}{(k!)^2}L(-k,\chi)^2\,w^k.
\tag{0.8}
\]
It converges for $|w|<\kappa$ and continues meromorphically to $\mathbb C$ by
\[
B_\chi(w)=
\begin{cases}
-\dfrac{W(\chi)^2q^3}{4\pi^4}\,w
\sum_{m=1}^{\infty}\dfrac{\bar\chi(m)d(m)}{m^2-(w/\kappa)^2}, & a=0,\\[4mm]
\dfrac{W(\chi)^2q}{\pi^2}
\sum_{m=1}^{\infty}\dfrac{\bar\chi(m)d(m)\,m}{m^2-(w/\kappa)^2}, & a=1.
\end{cases}
\tag{0.9}
\]
For $a=0$ the series in (0.9) is absolutely and locally uniformly convergent on $\mathbb C\setminus\{\pm\kappa N:N\ge1\}$; for $a=1$ it converges locally uniformly there (conditionally at infinity) by Abel summation. The poles of $B_\chi$ are simple, located at $w=\pm\kappa m$ with $\bar\chi(m)\ne0$ (i.e. $\gcd(m,q)=1$ for primitive $\chi$), and their residues are
\[
\operatorname*{Res}_{w=\kappa m}B_\chi(w)
=\frac{2(-1)^aW(\chi)^2}{q}\,\bar\chi(m)d(m),\qquad
\operatorname*{Res}_{w=-\kappa m}B_\chi(w)
=\frac{2W(\chi)^2}{q}\,\bar\chi(m)d(m).
\tag{0.10}
\]
In particular the radius of convergence of (0.8) is exactly $\kappa=4\pi^2/q^2$. More precisely, with $b_k:=A_k/k!$,
\[
b_{2n+1}=-\frac{W(\chi)^2q^3}{4\pi^4}\,\kappa^{-2n}L(2n+2,\bar\chi)^2
\quad(n\ge0,\ a=0),
\tag{0.11}
\]
\[
b_{2n}=\frac{W(\chi)^2q}{\pi^2}\,\kappa^{-2n}L(2n+1,\bar\chi)^2
\quad(n\ge0,\ a=1),
\tag{0.12}
\]
and the remaining $b_k$ vanish. Hence $\sum_k A_kt^k$ is Gevrey-1 of type $\kappa^{-1}=q^2/(4\pi^2)$:
\[
\limsup_{k\to\infty}\left(\frac{|A_k|}{k!}\right)^{1/k}=\kappa^{-1}.
\tag{0.13}
\]

---

**Theorem 3 (lateral Borel sums and Stokes jump).** For $t>0$ define
\[
S_\pm(t):=\lim_{\varepsilon\downarrow0}\frac1t
\int_0^{\infty e^{\pm i\varepsilon}}e^{-w/t}B_\chi(w)\,dw .
\tag{0.14}
\]
Both limits exist, and for every $t>0$
\[
\boxed{\
S_\pm(t)=F_\chi(t)\mp
\frac{2\pi i(-1)^aW(\chi)^2}{qt}
\sum_{m=1}^{\infty}\bar\chi(m)d(m)\,e^{-\kappa m/t}\ }.
\tag{0.15}
\]
Consequently
\[
\frac{S_+(t)+S_-(t)}2=F_\chi(t)
\tag{0.16}
\]
(which is the content of Theorem 1), and the Stokes jump is
\[
\boxed{\
S_+(t)-S_-(t)=
-\frac{4\pi i(-1)^aW(\chi)^2}{qt}
\sum_{m=1}^{\infty}\bar\chi(m)d(m)\,e^{-\kappa m/t}\ }.
\tag{0.17}
\]
It is exponentially small as $t\to0^+$, with explicit leading Stokes constant,
\[
S_+(t)-S_-(t)=
-\frac{4\pi i(-1)^aW(\chi)^2}{qt}\,
e^{-\kappa/t}\bigl(1+O(e^{-\kappa/t})\bigr)
\qquad(t\to0^+).
\tag{0.18}
\]
In particular the jump is nonzero for all sufficiently small $t>0$, and its exponential scale $\kappa=4\pi^2/q^2$ is the reciprocal Borel radius.

---

## 1. Character data, Mellin representation and the asymptotic series

Throughout, $\chi$ is primitive nonprincipal modulo $q\ge2$, and $a\in\{0,1\}$ is defined by $\chi(-1)=(-1)^a$. For $\operatorname{Re}s>1$,
\[
L(s,\chi)=\sum_{n\ge1}\frac{\chi(n)}{n^s},\qquad
L(s,\chi)^2=\sum_{N\ge1}\frac{\chi(N)d(N)}{N^s}=:\sum_{N\ge1}\frac{c_N}{N^s},
\tag{1.1}
\]
because $\chi$ is completely multiplicative and $\sum_{ab=N}\chi(a)\chi(b)=\chi(N)d(N)$. Since $\chi$ is nonprincipal, $L(s,\chi)$ and $L(s,\chi)^2$ are entire functions of $s$.

The Gauss sum satisfies $|\tau(\chi)|=\sqrt q$ and
\[
\Lambda(s,\chi):=\left(\frac q\pi\right)^{(s+a)/2}
\Gamma\!\left(\frac{s+a}{2}\right)L(s,\chi)
=W(\chi)\,\Lambda(1-s,\bar\chi),
\qquad W(\chi)=\frac{i^{-a}\tau(\chi)}{\sqrt q}.
\tag{1.2}
\]
Thus $|W(\chi)|=1$ and
\[
L(s,\chi)=W(\chi)\left(\frac q\pi\right)^{1/2-s}
\frac{\Gamma\!\left(\frac{1-s+a}{2}\right)}
     {\Gamma\!\left(\frac{s+a}{2}\right)}
L(1-s,\bar\chi).
\tag{1.3}
\]
At $s=-k$, $k\ge0$, the denominator has a pole when $k\equiv a\pmod2$, hence
\[
L(-k,\chi)=0\qquad(k\equiv a\pmod2).
\tag{1.4}
\]

### 1.1 Mellin transform and asymptotic expansion

For $\operatorname{Re}z>1$ termwise integration gives
\[
\int_0^\infty t^{z-1}F_\chi(t)\,dt
=\Gamma(z)\sum_{N\ge1}\chi(N)d(N)N^{-z}
=\Gamma(z)L(z,\chi)^2.
\tag{1.5}
\]
By Mellin inversion, for $c>1$,
\[
F_\chi(t)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
\Gamma(z)L(z,\chi)^2\,t^{-z}\,dz\qquad(t>0).
\tag{1.6}
\]
Because $L(z,\chi)^2$ is entire, shifting the contour to $\operatorname{Re}z=-N-\frac12$ crosses only the poles of $\Gamma$ at $z=0,-1,\dots,-N$, with residues $(-1)^k/k!$, and gives
\[
F_\chi(t)=\sum_{k=0}^{N}A_k\,t^k+O(t^{N+1/2})
\qquad(t\to0^+),
\tag{1.7}
\]
where $A_k=(-1)^kL(-k,\chi)^2/k!$. The vertical remainder is estimated using Stirling's formula for $\Gamma$ and polynomial growth of $L(z,\chi)$ in vertical strips. In particular $F_\chi(t)\to A_0=L(0,\chi)^2$ as $t\to0^+$. Moreover, shifting to $\operatorname{Re}z=-3/2$ yields
\[
F_\chi(t)-A_0=O(t)\qquad(t\to0^+).
\tag{1.8}
\]
Also $F_\chi(t)\to0$ exponentially as $t\to\infty$.

### 1.2 The Borel coefficients via the functional equation

Put $b_k:=A_k/k!=(-1)^kL(-k,\chi)^2/(k!)^2$. From (1.3) at $s=-k$,
\[
L(-k,\chi)=W(\chi)\left(\frac q\pi\right)^{k+1/2}
\frac{\Gamma\!\left(\frac{1+k+a}{2}\right)}
     {\Gamma\!\left(\frac{a-k}{2}\right)}
L(k+1,\bar\chi).
\tag{1.9}
\]
Using the duplication and reflection formulae for $\Gamma$ in the two parities gives:

- if $a=0$ and $k=2n+1$,
  \[
  L(-2n-1,\chi)
  =W(\chi)(-1)^{n+1}\left(\frac q\pi\right)^{2n+3/2}
  \frac{(2n+1)!}{2\cdot4^n\sqrt\pi}\,L(2n+2,\bar\chi),
  \tag{1.10}
  \]
  hence
  \[
  b_{2n+1}=-\frac{W(\chi)^2q^3}{4\pi^4}\,\kappa^{-2n}L(2n+2,\bar\chi)^2;
  \tag{1.11}
  \]
- if $a=1$ and $k=2n$,
  \[
  L(-2n,\chi)
  =W(\chi)(-1)^n\left(\frac q\pi\right)^{2n+1/2}
  \frac{(2n)!}{4^n\sqrt\pi}\,L(2n+1,\bar\chi),
  \tag{1.12}
  \]
  hence
  \[
  b_{2n}=\frac{W(\chi)^2q}{\pi^2}\,\kappa^{-2n}L(2n+1,\bar\chi)^2.
  \tag{1.13}
  \]
All other $b_k$ vanish by (1.4). Since $L(s,\bar\chi)\to1$ as $\operatorname{Re}s\to+\infty$ through integers, (1.11) and (1.13) give the radius of convergence $\kappa$ and the Gevrey statement (0.13). They also show that $|b_k|\kappa^k$ approaches a nonzero parity-dependent constant, while $|A_k|=k!|b_k|$ grows like a constant times $k!\,\kappa^{-k}$.

---

## 2. Kernels, their Laplace representations and Mellin transforms

**Lemma 2.1.** For $z>0$ let $f,g,h$ be defined by (0.3). Then:
1. (Laplace principal-value representations)
   \[
   f(z)=\operatorname{PV}\int_0^\infty e^{-zt}\frac{2t}{t^2-1}\,dt,\qquad
   g(z)=\operatorname{PV}\int_0^\infty e^{-zt}\frac{2}{1-t^2}\,dt.
   \tag{2.1}
   \]
2. (Asymptotics and bounds) as $z\to0^+$,
   \[
   f(z)=-2(\log z+\gamma)+O(z|\log z|),
   \qquad
   g(z)=2z(1-\gamma-\log z)+O(z^2|\log z|),
   \tag{2.2}
   \]
   so $h(z)=g(z)-2/z=-2/z+O(z|\log z|)$. As $z\to\infty$,
   \[
   f(z)\sim-2\sum_{n=1}^{\infty}(2n-1)!\,z^{-2n},\qquad
   g(z)\sim2\sum_{n=0}^{\infty}(2n)!\,z^{-2n-1}.
   \tag{2.3}
   \]
   There is an absolute constant $C$ such that for all $z>0$
   \[
   |f(z)|\le C\,\frac{1+|\log z|}{1+z^2},\qquad
   |h(z)|\le \frac{C}{z(1+z^2)}.
   \tag{2.4}
   \]
3. (Mellin transforms) for $-1<\operatorname{Re}\lambda<1$,
   \[
   J(\lambda):=\int_0^\infty z^{-\lambda}f(z)\,dz
   =\pi\tan\!\left(\frac{\pi\lambda}{2}\right)\Gamma(1-\lambda),
   \tag{2.5}
   \]
   and for $-2<\operatorname{Re}\lambda<0$,
   \[
   H(\lambda):=\int_0^\infty z^{-\lambda}h(z)\,dz
   =\pi\cot\!\left(\frac{\pi\lambda}{2}\right)\Gamma(1-\lambda).
   \tag{2.6}
   \]

*Proof.*
(1) The identity $e^zE_1(z)=\int_0^\infty e^{-zt}/(1+t)\,dt$ is immediate by substituting $u=1+t$. For the second term, define $Q(z):=\operatorname{PV}\int_0^\infty e^{-zt}/(1-t)\,dt$ for $z>0$. Differentiation under the integral gives
\[
Q'(z)=-\operatorname{PV}\int_0^\infty\frac{t e^{-zt}}{1-t}\,dt
=-\int_0^\infty e^{-zt}\Bigl(\frac{1}{1-t}-1\Bigr)dt=-Q(z)+\frac1z .
\]
The function $e^{-z}\operatorname{Ei}(z)$ satisfies the same differential equation because $\operatorname{Ei}'(z)=e^z/z$, and both functions are $O(1/z)$ as $z\to\infty$; hence they coincide. Adding $1/(1+t)$ and $1/(1-t)$ gives the second formula in (2.1), and subtracting gives the first.

(2) The small-$z$ expansions follow from $E_1(z)=-\gamma-\log z+O(z)$ and $\operatorname{Ei}(z)=\gamma+\log z+O(z)$. The large-$z$ asymptotics follow by expanding the integrands at $t=0$ and applying Watson's lemma; for instance
$2t/(t^2-1)=-2\sum_{n\ge1}t^{2n-1}$ gives the first expansion in (2.3), while $2/(1-t^2)=2\sum_{n\ge0}t^{2n}$ gives the second. Keeping a finite number of terms and estimating the remainder yields (2.4).

(3) Insert the representations (2.1) and use $\int_0^\infty z^{-\lambda}e^{-tz}\,dz=\Gamma(1-\lambda)t^{\lambda-1}$. A standard principal-value Fubini argument (replace the pole by $(t-1)/((t-1)^2+\delta^2)$ and let $\delta\downarrow0$) gives
\[
J(\lambda)=2\Gamma(1-\lambda)\operatorname{PV}\int_0^\infty\frac{t^\lambda}{t^2-1}\,dt.
\]
With $y=t^2$ this is
$\Gamma(1-\lambda)\operatorname{PV}\int_0^\infty y^{(\lambda-1)/2}/(y-1)\,dy$; using
\[
\operatorname{PV}\int_0^\infty\frac{y^{a-1}}{1-y}\,dy=\pi\cot(\pi a)\qquad(0<a<1)
\]
with $a=(\lambda+1)/2$ gives (2.5). For $H$, note that
\[
h(z)=g(z)-\frac2z
=\int_0^\infty e^{-zt}\Bigl(\frac{2}{1-t^2}-2\Bigr)\,dt
=\operatorname{PV}\int_0^\infty e^{-zt}\frac{2t^2}{1-t^2}\,dt.
\]
Hence, for $-2<\operatorname{Re}\lambda<0$,
\[
H(\lambda)=2\Gamma(1-\lambda)\operatorname{PV}\int_0^\infty\frac{t^{\lambda+1}}{1-t^2}\,dt
=\Gamma(1-\lambda)\operatorname{PV}\int_0^\infty\frac{y^{\lambda/2}}{1-y}\,dy.
\]
With $a=1+\lambda/2\in(0,1)$ this gives
$H(\lambda)=\Gamma(1-\lambda)\pi\cot(\pi(1+\lambda/2))
=\pi\cot(\pi\lambda/2)\Gamma(1-\lambda)$. $\square$

---

## 3. The Borel transform: partial fractions, poles, residues

### 3.1 A partial-sum estimate

We shall use the following elementary fact. Let $c_m:=\bar\chi(m)d(m)$ be the coefficients of $L(s,\bar\chi)^2$. Then
\[
\sum_{m\le X}c_m=O_\chi(\sqrt X).
\tag{3.1}
\]
Indeed, writing $c_m=\sum_{ab=m}\bar\chi(a)\bar\chi(b)$ and using the Dirichlet hyperbola method with $Y=\lfloor\sqrt X\rfloor$,
\[
\sum_{m\le X}c_m
=2\sum_{a\le Y}\bar\chi(a)\sum_{b\le X/a}\bar\chi(b)
-\Bigl(\sum_{a\le Y}\bar\chi(a)\Bigr)^2=O(Y),
\]
because the partial sums of the nonprincipal character $\bar\chi$ are bounded. By partial summation, $\sum_{m\ge1}c_m m^{-s}$ converges for $\operatorname{Re}s>1/2$ and equals $L(s,\bar\chi)^2$ there. In particular
\[
\sum_{m=1}^{\infty}\frac{\bar\chi(m)d(m)}{m}=L(1,\bar\chi)^2.
\tag{3.2}
\]

### 3.2 Proof of the partial-fraction formulae (0.9)

Let $z:=(w/\kappa)^2$. For $|z|<1$:

- If $a=0$, then
  \[
  \sum_{m=1}^{\infty}\frac{c_m}{m^2-z}
  =\sum_{n=0}^{\infty}z^n\sum_{m=1}^{\infty}\frac{c_m}{m^{2n+2}}
  =\sum_{n=0}^{\infty}L(2n+2,\bar\chi)^2z^n,
  \tag{3.3}
  \]
  the interchange being justified by absolute convergence. Multiplying by $-\frac{W(\chi)^2q^3}{4\pi^4}w$ and comparing with (1.11) gives the Taylor expansion (0.8) of $B_\chi$.

- If $a=1$, write
  \[
  \frac{m}{m^2-z}=\frac1m+\frac{z}{m(m^2-z)}.
  \tag{3.4}
  \]
  The first sum is (3.2). For the second, expanding $(1-z/m^2)^{-1}$ gives
  \[
  \sum_{m=1}^{\infty}\frac{c_m}{m}\Bigl(\frac1{1-z/m^2}-1\Bigr)
  =\sum_{n=1}^{\infty}z^n\sum_{m=1}^{\infty}\frac{c_m}{m^{2n+1}}
  =\sum_{n=1}^{\infty}L(2n+1,\bar\chi)^2z^n,
  \tag{3.5}
  \]
  since for $n\ge1$ the series is absolutely convergent. Together with (3.2) this gives
  \[
  \sum_{m=1}^{\infty}\frac{c_m m}{m^2-z}
  =\sum_{n=0}^{\infty}L(2n+1,\bar\chi)^2z^n\qquad(|z|<1).
  \tag{3.6}
  \]
  Multiplying by $\frac{W(\chi)^2q}{\pi^2}$ and comparing with (1.13) gives (0.8).

Conversely, (3.2) and the absolute convergence of the series with $m^{-3}$ in (3.5) show that the right-hand side of (0.9) continues $B_\chi$ meromorphically to $\mathbb C\setminus\{\pm\kappa N\}$ (for $a=1$ locally uniformly away from the poles by Dirichlet's test applied to $\sum c_m/m$, the remaining part being absolutely convergent). For $a=0$ the convergence is absolute because $|c_m|\le d(m)$ and $\sum d(m)/(m^2+|z|)<\infty$. This proves the meromorphic continuation and the radius $\kappa$.

### 3.3 Residues

Let $w_m=\kappa m$, so $z=m^2$ at $w=\pm\kappa m$. From $dz/dw=2w/\kappa^2$ one has $dz/dw=2m/\kappa$ at $w=\kappa m$ and $-2m/\kappa$ at $w=-\kappa m$. Applying the elementary residue formula to (0.9) gives:

- for $a=0$: at both $w=\pm\kappa m$,
  \[
  \operatorname*{Res}_{w=\pm\kappa m}B_\chi
  =-\frac{W^2q^3}{4\pi^4}(\pm\kappa m)\,
  \frac{c_m}{-\!\left(\pm 2m/\kappa\right)}
  =\frac{2W^2c_m}{q};
  \]
- for $a=1$: at $w=\kappa m$,
  \[
  \operatorname*{Res}_{w=\kappa m}B_\chi
  =\frac{W^2q}{\pi^2}\,\frac{c_m m}{-\!2m/\kappa}
  =-\frac{2W^2c_m}{q},
  \]
  while at $w=-\kappa m$ the derivative has the opposite sign and the residue is $+\frac{2W^2c_m}{q}$.

These are exactly (0.10). $\square$

---

## 4. Principal-value Borel–Laplace integral

For $t>0$ define
\[
\mathcal M_\chi(t):=\frac1t\operatorname{PV}\int_0^\infty e^{-w/t}B_\chi(w)\,dw,
\tag{4.1}
\]
where the principal value is taken at the simple poles $w=\kappa m$.

**Proposition 4.1.** For every $t>0$, the integral (4.1) converges and
\[
\mathcal M_\chi(t)=
\begin{cases}
\displaystyle\frac{2W(\chi)^2}{q t}
\sum_{m=1}^{\infty}c_m\,f\!\left(\frac{\kappa m}{t}\right), & a=0,\\[4mm]
\displaystyle\frac{2W(\chi)^2}{q t}
\sum_{m=1}^{\infty}c_m\,g\!\left(\frac{\kappa m}{t}\right), & a=1,
\end{cases}
\tag{4.2}
\]
where $c_m=\bar\chi(m)d(m)$. For $a=0$ the series converges absolutely; for $a=1$ it converges conditionally. Consequently, for $a=1$,
\[
\mathcal M_\chi(t)=L(0,\chi)^2+
\frac{2W(\chi)^2}{q t}\sum_{m=1}^{\infty}c_m\,
h\!\left(\frac{\kappa m}{t}\right).
\tag{4.3}
\]

*Proof.* We use the elementary Poisson-type formulae, valid for $A>0$:
\[
\operatorname{PV}\int_0^\infty\frac{e^{-w/t}}{w-A}\,dw
=-e^{-A/t}\operatorname{Ei}\!\left(\frac At\right),\qquad
\int_0^\infty\frac{e^{-w/t}}{w+A}\,dw
=e^{A/t}E_1\!\left(\frac At\right).
\tag{4.4}
\]
Indeed, substituting $w=Au$ gives the second identity directly, and the first reduces to the principal-value formula already used in the proof of Lemma 2.1.

For $a=0$, insert (0.9) into (4.1). Since $|c_m|\le d(m)$ and the integrated terms decay like $m^{-2}$, termwise integration is justified. With $A=\kappa m$ and $z=(w/\kappa)^2$,
\[
\frac{w}{m^2-(w/\kappa)^2}
=\frac{\kappa}{2}\left(\frac1{m-w/\kappa}-\frac1{m+w/\kappa}\right).
\]
The integral of the first term is the principal value in (4.4) with $A=\kappa m$; the second is the ordinary integral. Using $w/\kappa=mu$ and $a=A/t=\kappa m/t$ gives
\[
\operatorname{PV}\int_0^\infty\frac{e^{-w/t}w}{m^2-(w/\kappa)^2}\,dw
=-\frac{\kappa^2}{2}f(a).
\]
Multiplying by $-\frac{W^2q^3}{4\pi^4}$ and $1/t$ yields
\[
-\frac{W^2q^3}{4\pi^4}\Bigl(-\frac{\kappa^2}{2}\Bigr)\frac1t
=\frac{2W^2}{qt},
\]
because $q^3\kappa^2/(8\pi^4)=2/q$. This gives the first case of (4.2).

For $a=1$ use
\[
\frac{m}{m^2-(w/\kappa)^2}
=\frac{1}{2}\left(\frac1{m-w/\kappa}+\frac1{m+w/\kappa}\right).
\]
The two integrals are the two identities in (4.4), with sum $g(\kappa m/t)$. Multiplying by $\frac{W^2q}{\pi^2}$ and $1/t$ gives
\[
\frac{W^2q}{\pi^2}\cdot\frac{\kappa}{2}\cdot\frac1t
=\frac{2W^2}{qt}
\]
since $q\kappa/(2\pi^2)=2/q$. For the interchange of sum and principal-value integral, use the regularized identity (3.4),
\[
\frac{m}{m^2-z}=\frac1m+\frac{z}{m(m^2-z)},\qquad z=(w/\kappa)^2.
\]
The first term produces (after multiplication by $W^2q/\pi^2$) the constant $W^2q\pi^{-2}L(1,\bar\chi)^2=L(0,\chi)^2$. The second series is absolutely and locally uniformly convergent off the poles because its terms are $O(d(m)|z|/m^3)$ for large $m$; its $m$-th principal-value Laplace integral is $\frac{\kappa}{2}h(\kappa m/t)=O(m^{-3})$. Excision of symmetric $\eta$-neighbourhoods of the finitely many poles below a cut-off and summation by parts (using (3.1) and the bounds of Lemma 2.1) justify passing to the limit $\eta\downarrow0$ and summing over $m$. The conditional convergence of the resulting $g$-series follows from $g(a)=2/a+O(a^{-3})$ and (3.2); the remainder is absolutely summable. Finally,
\[
\frac{2W^2}{qt}\sum_{m=1}^{\infty}c_m\frac{2t}{\kappa m}
=\frac{4W^2}{q\kappa}L(1,\bar\chi)^2
=\frac{W^2q}{\pi^2}L(1,\bar\chi)^2
=L(0,\chi)^2
\]
by (1.3) at $s=0$ and $a=1$. Subtracting $2/z$ from $g$ gives (4.3). $\square$

---

## 5. Proof of the exact identity $F_\chi=\mathcal M_\chi$

We compare Mellin transforms in the strip $-1<\operatorname{Re}z<0$.

### 5.1 Mellin transforms

**From (1.5) / contour shift.** For $-1<\operatorname{Re}z<0$,
\[
\int_0^\infty t^{z-1}\bigl(F_\chi(t)-L(0,\chi)^2\bigr)\,dt
=\Gamma(z)L(z,\chi)^2.
\tag{5.1}
\]
Indeed, (1.6) with $c>1$ can be shifted to any vertical line $\operatorname{Re}z=c_0\in(-1,0)$; the only pole crossed is $z=0$ of $\Gamma$, whose residue is $L(0,\chi)^2$. The resulting Mellin–Barnes representation, together with $F_\chi(t)-L(0,\chi)^2=O(t)$ as $t\to0^+$ and $F_\chi(t)-L(0,\chi)^2\to-L(0,\chi)^2$ as $t\to\infty$, permits the standard Mellin inversion theorem in the strip $-1<\operatorname{Re}z<0$ and gives (5.1).

**From the series for $\mathcal M_\chi$.** Let $-1<\operatorname{Re}z<0$. For the $m$-th term of the $f$-series, the substitution $u=\kappa m/t$ gives
\[
\int_0^\infty t^{z-1}\frac1t f\!\left(\frac{\kappa m}{t}\right)dt
=(\kappa m)^{z-1}\int_0^\infty u^{-z}f(u)\,du
=(\kappa m)^{z-1}J(z).
\]
Termwise integration is justified by the bounds in Lemma 2.1 (it reduces to the absolute convergence of $\sum_m d(m)m^{\operatorname{Re}z-1}$ because $\operatorname{Re}z<0$). Hence, for $a=0$,
\[
\int_0^\infty t^{z-1}\mathcal M_\chi(t)\,dt
=\frac{2W(\chi)^2}{q}J(z)\kappa^{z-1}
\sum_{m=1}^{\infty}c_m m^{z-1}.
\tag{5.2}
\]
The sum is $L(1-z,\bar\chi)^2$ for $\operatorname{Re}z<0$, absolutely. Thus
\[
\int_0^\infty t^{z-1}\mathcal M_\chi(t)\,dt
=\frac{2W^2}{q}\,J(z)\,\kappa^{z-1}L(1-z,\bar\chi)^2.
\tag{5.3}
\]
Similarly, for $a=1$, using the absolutely convergent $h$-series (4.3),
\[
\int_0^\infty t^{z-1}\bigl(\mathcal M_\chi(t)-L(0,\chi)^2\bigr)\,dt
=\frac{2W^2}{q}\,H(z)\,\kappa^{z-1}L(1-z,\bar\chi)^2.
\tag{5.4}
\]

### 5.2 The functional-equation identity

We claim that for $-1<\operatorname{Re}z<0$,
\[
\frac{2W^2}{q}\,\pi\tan\!\left(\frac{\pi z}{2}\right)\Gamma(1-z)\kappa^{z-1}
L(1-z,\bar\chi)^2
=\Gamma(z)L(z,\chi)^2
\quad(a=0),
\tag{5.5}
\]
and
\[
\frac{2W^2}{q}\,\pi\cot\!\left(\frac{\pi z}{2}\right)\Gamma(1-z)\kappa^{z-1}
L(1-z,\bar\chi)^2
=\Gamma(z)L(z,\chi)^2
\quad(a=1).
\tag{5.6}
\]
To verify (5.5), square (1.3) at $s=z$:
\[
L(z,\chi)^2=W^2\left(\frac q\pi\right)^{1-2z}
\left(\frac{\Gamma((1-z)/2)}{\Gamma(z/2)}\right)^2L(1-z,\bar\chi)^2.
\]
Insert $\kappa=4\pi^2/q^2$; after cancelling the common factor
$W^2q^{1-2z}\pi^{2z-1}L(1-z,\bar\chi)^2$, the identity reduces to
\[
\tan\!\left(\frac{\pi z}{2}\right)\Gamma(1-z)\,2^{2z-1}
=\Gamma(z)\left(\frac{\Gamma((1-z)/2)}{\Gamma(z/2)}\right)^2,
\tag{5.7}
\]
which follows from the duplication formula
$\Gamma(z)=2^{z-1}\pi^{-1/2}\Gamma(z/2)\Gamma((z+1)/2)$ and the reflection formula
$\Gamma((1-z)/2)\Gamma((1+z)/2)=\pi/\cos(\pi z/2)$. The proof of (5.6) is identical, using
\[
\cot\!\left(\frac{\pi z}{2}\right)\Gamma(1-z)\,2^{2z-1}
=\Gamma(z)\left(\frac{\Gamma(1-z/2)}{\Gamma((1+z)/2)}\right)^2,
\tag{5.8}
\]
which follows from the same two classical formulae. Therefore, by (2.5), (2.6), (5.3) and (5.4),
\[
\int_0^\infty t^{z-1}\bigl(\mathcal M_\chi(t)-c_0\bigr)\,dt
=\Gamma(z)L(z,\chi)^2
=\int_0^\infty t^{z-1}\bigl(F_\chi(t)-c_0\bigr)\,dt
\quad(-1<\operatorname{Re}z<0),
\tag{5.9}
\]
where $c_0:=L(0,\chi)^2$.

### 5.3 Growth and Mellin uniqueness

We check integrability at $z=-\frac12$ (and all $\operatorname{Re}z\in(-1,0)$). From (1.8), $F_\chi(t)-c_0=O(t)$ as $t\to0^+$, and $F_\chi(t)-c_0\to-c_0$ as $t\to\infty$. For $\mathcal M_\chi$:

- if $a=0$: for $0<t\le\kappa/2$, all arguments $\kappa m/t\ge2$, so $|f(z)|\le C/z^2$ and
  $|\mathcal M_\chi(t)|=O(t)$; as $t\to\infty$, splitting the series at $m\asymp t/\kappa$ and using (2.4) gives $\mathcal M_\chi(t)=O((\log t)^2)$;
- if $a=1$: for $0<t\le\kappa/2$, all arguments $\ge2$, so $|h(z)|\le C/z^3$ and
  $|\mathcal M_\chi(t)-c_0|=O(t^2)$; as $t\to\infty$, the same splitting using $\sum_{m\le X}d(m)=O(X\log X)$ and (2.4) gives $\mathcal M_\chi(t)-c_0=O((\log t)^2)$.

Thus both $F_\chi(t)-c_0$ and $\mathcal M_\chi(t)-c_0$ belong to $L^1((0,\infty),t^{-3/2}dt)$ and are continuous on $(0,\infty)$. Put
\[
G_F(x):=e^{-x/2}\bigl(F_\chi(e^x)-c_0\bigr),\qquad
G_M(x):=e^{-x/2}\bigl(\mathcal M_\chi(e^x)-c_0\bigr).
\]
Both belong to $L^1(\mathbb R)$. Taking $z=-\frac12+iy$ in (5.9) gives, for every $y\in\mathbb R$,
\[
\widehat{G_F}(y)=\int_0^\infty t^{-3/2+iy}\bigl(F_\chi(t)-c_0\bigr)\,dt
=\int_0^\infty t^{-3/2+iy}\bigl(\mathcal M_\chi(t)-c_0\bigr)\,dt
=\widehat{G_M}(y).
\]
By uniqueness of the Fourier transform on $L^1(\mathbb R)$, $G_F=G_M$ almost everywhere; by continuity they agree everywhere. Hence
\[
F_\chi(t)=\mathcal M_\chi(t)\qquad(t>0).
\tag{5.10}
\]
Combined with Proposition 4.1, this proves Theorem 1. $\square$

---

## 6. Lateral Borel sums and the Stokes jump

We need one growth estimate on the Borel transform.

**Lemma 6.1.** For every $\delta\in(0,\pi/2)$ there are constants $C_\delta$ and $T_\delta$ such that
\[
|B_\chi(w)|\le C_\delta\log(|w|+2)
\qquad(|w|\ge T_\delta,\ |\arg w|\le\tfrac{\pi}{2}-\delta,\ w\notin\pm\kappa\mathbb N).
\tag{6.1}
\]
Consequently the lateral integrals (0.14) converge absolutely for every $\varepsilon>0$.

*Proof.* Put $z=(w/\kappa)^2$. On the sector $|\arg w|\le\pi/2-\delta$ one has $\operatorname{dist}(z,[0,\infty))\ge c_\delta|z|$ with $c_\delta>0$. For $a=0$, splitting the absolutely convergent series (0.9) at $m\asymp|z|^{1/2}$ gives
\[
\sum_{m\ge1}\frac{|c_m|}{|m^2-z|}
\le C\sum_{m\le\sqrt{2|z|}}\frac{d(m)}{|z|}
+C\sum_{m>\sqrt{2|z|}}\frac{d(m)}{m^2}
=O\!\left(\frac{\log(|z|+2)}{\sqrt{|z|}}\right),
\]
so $|B_\chi(w)|=O(\log(|w|+2))$. For $a=1$, the same split for the small-$m$ part gives $O(\log|z|)$; for the tail one uses summation by parts with the bound (3.1) on partial sums of $c_m$ and the estimate
\[
\left|\frac{m}{m^2-z}\right|\le\frac{C}{m},\qquad
\left|\frac{d}{dm}\frac{m}{m^2-z}\right|\le\frac{C}{m^2}
\quad(m^2\ge2|z|),
\]
which yields a tail $O(|z|^{-1/4})$. Hence (6.1) holds. Since $|e^{-w/t}|=e^{-\operatorname{Re}w/t}$ and $\operatorname{Re}w\ge|w|\cos(\pi/2-\delta)>0$ on such rays, the Laplace integrals converge absolutely. $\square$

**Proof of Theorem 3.** Fix $t>0$ and $\varepsilon\in(0,\delta)$. For $R\to\infty$, deform the segment of the ray $w=re^{i\varepsilon}$, $0\le r\le R$, to the positive real axis $0\le w\le R$ indented in the upper half-plane by small semicircles above each pole $w=\kappa m\le R$. The circular arc at radius $R$ contributes
$O(R\log R\,e^{-R\cos\varepsilon/t})\to0$ by (6.1). Each pole $w=\kappa m$ contributes the semicircle integral
\[
\lim_{\eta\downarrow0}\int_{\pi}^{0}
\frac{e^{-(\kappa m+\eta e^{i\theta})/t}}{\eta e^{i\theta}}\,
i\eta e^{i\theta}\,d\theta
=-i\pi e^{-\kappa m/t}
\tag{6.2}
\]
times the residue. Hence, letting first $R\to\infty$ and then $\varepsilon\downarrow0$ (the residue series converges absolutely since $d(m)e^{-\kappa m/t}$ is summable),
\[
S_+(t)=\mathcal M_\chi(t)-\frac{i\pi}{t}
\sum_{m=1}^{\infty}\operatorname*{Res}_{w=\kappa m}B_\chi(w)\,
e^{-\kappa m/t}.
\]
For the lower lateral ray the indentation passes below each pole and the sign of (6.2) is reversed, so
\[
S_-(t)=\mathcal M_\chi(t)+\frac{i\pi}{t}
\sum_{m=1}^{\infty}\operatorname*{Res}_{w=\kappa m}B_\chi(w)\,
e^{-\kappa m/t}.
\]
Thus both lateral limits exist and, using (5.10) and the residue formula (0.10),
\[
S_\pm(t)=F_\chi(t)\mp\frac{2\pi i(-1)^aW(\chi)^2}{qt}
\sum_{m=1}^{\infty}\bar\chi(m)d(m)e^{-\kappa m/t}.
\]
This is (0.15); (0.16) and (0.17) follow immediately. Finally, since $\bar\chi(1)d(1)=1$, the sum is
$e^{-\kappa/t}(1+O(e^{-\kappa/t}))$, giving (0.18). $\square$

---

## 7. Explicit examples

For real primitive quadratic characters one has $\tau(\chi)^2=\chi(-1)q$, hence $W(\chi)^2=1$. The three smallest nonprincipal characters give:

1. **$q=3$, $\chi_3$ odd quadratic** ($\chi_3(1)=1,\chi_3(2)=-1$):
   $\kappa=4\pi^2/9$, $W=1$, $L(0,\chi_3)=1/3$. Then
   \[
   F_{\chi_3}(t)=\frac19+\frac{2}{3t}
   \sum_{m=1}^{\infty}\chi_3(m)d(m)\,
   h\!\left(\frac{4\pi^2m}{9t}\right),
   \]
   and
   \[
   S_+(t)-S_-(t)=\frac{4\pi i}{3t}
   \sum_{m=1}^{\infty}\chi_3(m)d(m)e^{-4\pi^2m/(9t)}
   =\frac{4\pi i}{3t}e^{-4\pi^2/(9t)}\bigl(1+O(e^{-4\pi^2/(9t)})\bigr).
   \]

2. **$q=4$, $\chi_4$ odd quadratic** ($\chi_4(1)=1,\chi_4(3)=-1$):
   $\kappa=\pi^2/4$, $W=1$, $L(0,\chi_4)=1/2$. Then
   \[
   F_{\chi_4}(t)=\frac14+\frac{1}{2t}
   \sum_{m=1}^{\infty}\chi_4(m)d(m)\,
   h\!\left(\frac{\pi^2m}{4t}\right),
   \]
   and
   \[
   S_+(t)-S_-(t)=\frac{\pi i}{t}
   \sum_{m=1}^{\infty}\chi_4(m)d(m)e^{-\pi^2m/(4t)}.
   \]

3. **$q=5$, $\chi_5$ even quadratic**:
   $\kappa=4\pi^2/25$, $W=1$, $L(0,\chi_5)=0$. Then
   \[
   F_{\chi_5}(t)=\frac{2}{5t}
   \sum_{m=1}^{\infty}\chi_5(m)d(m)\,
   f\!\left(\frac{4\pi^2m}{25t}\right),
   \]
   and
   \[
   S_+(t)-S_-(t)=-\frac{4\pi i}{5t}
   \sum_{m=1}^{\infty}\chi_5(m)d(m)e^{-4\pi^2m/(25t)}.
   \]

Complex primitive characters are covered by the general theorem; there $W(\chi)^2$ is a nonreal phase (for instance for a primitive character mod $7$ of order $3$, $W(\chi)^2$ is nonreal and $|W(\chi)^2|=1$).

---

## 8. Scope, limitations, and relation to archived work

* **New content.** Theorems 1–3, the meromorphic partial fractions (0.9), the residue formulae (0.10), the explicit Borel coefficients (0.11)–(0.13), the odd-character kernel $h$ and its Mellin transform $H(\lambda)$ in (2.6), and the exact lateral sums/Stokes jump (0.15)–(0.18) are proved here for the Dirichlet-character twist at the resonant order $r=s=0$. In particular the shift of the Borel singularities from $\pm4\pi^2N$ (untwisted case) to $\pm4\pi^2m/q^2$ and the phase $W(\chi)^2$ are explicit.

* **Relation to archives.** Archive `swarm_smy4wuytj_m6` proved the meromorphic continuation, singularities and non-Borel-summability of the untwisted fractional Lambert series and stated in its Section 4.3 that “Twisted root-of-unity Lambert series ... and Dirichlet-character twists are not treated here and remain open for a follow-up.” Archive `swarm_smy57ytle_m5` settled the untwisted resonant case $r=s=0$, including the exact median and Stokes jump, and explicitly stated that it does not treat Dirichlet-character Lambert series. Archive `swarm_smy4v4gqj_m6` treated root-of-unity twists $\omega^n$ only at the level of radial asymptotic expansions. The present report fills exactly the Dirichlet-character gap in that programme at $r=s=0$. We do not re-prove any archived theorem; the kernel $f$ and $J(\lambda)$ of Lemma 2.1 recover the archived auxiliary lemma as a special case, while $g,h$ and $H(\lambda)$ are new and specific to odd characters.

* **Not claimed.** We do not treat general fractional orders $r>0$ or $s\ne0$ for the twisted family; we do not treat principal characters (where $L(s,\chi)$ has a pole at $s=1$ and the asymptotics contain a $\log t/t$ term), imprimitive characters, root-of-unity combinations beyond a single multiplicative character, or quantum-modular transformation laws. No literature-priority claim is made.

* **Verification.** `verify.py` contains deterministic high-precision checks of the character functional equation and Gauss sums, the trivial zeros and exact Borel coefficient formulae (0.11)–(0.13), the hypergeometric/Taylor and partial-fraction representations (0.9), the Mellin kernel identities (2.5)–(2.6), the exact median identity (0.4)–(0.5) for real and complex characters of both parities, and the leading Stokes constant in (0.18). All numerical checks are confirmations of identities already proved in the text and are not used as hypotheses.
