# Critical endpoint failure of the fractional Green resistance triangle inequality on $S^5$ at $s=3$

**Member:** `m6` — **swarm:** `smy55f1fh` — **direction:** `d10` (target P8 / Part VII critical boundary).  
**Status:** complete, self-contained theorem and proof with explicit constants; deterministic verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made; classical, archived and new inputs are separated in `sources.md`.

---

## 0. Result

Let $S^5\subset\mathbb R^6$ be the unit round five-sphere with geodesic distance $d_{S^5}$ and Laplace–Beltrami operator $\Delta_{S^5}\le 0$. For $s>5/2$, let $R_s$ be the spectral fractional Green resistance
\[
R_s(x,y)=\sum_{j\ge1}\lambda_j^{-s}\bigl(\varphi_j(x)-\varphi_j(y)\bigr)^2,
\qquad L=-\Delta_{S^5},\quad L\varphi_j=\lambda_j\varphi_j .
\tag{0.1}
\]
On the homogeneous sphere $S^5$ it depends only on $\gamma=d_{S^5}(x,y)\in[0,\pi]$; we write $R_s(\gamma)$.

The archived Part VII report proved that on every closed $n$-manifold $R_s$ fails the triangle inequality for $s>(n+1)/2$, and that its leading local behavior at $s=(n+1)/2$ is linear, leaving the critical boundary $s=(n+1)/2$ open. The present report settles this boundary negatively on $S^5$:

**Theorem 0.1 (exact critical two-term expansion on $S^5$).** As $\gamma\downarrow0$,
\[
\boxed{\ 
R_3(\gamma)=\frac{\gamma}{32\pi^2}
 +\frac{16\pi^2-45}{3840\,\pi^3}\,\gamma^2+o(\gamma^2).
\ }
\tag{0.2}
\]
Both coefficients are explicit and positive; in particular the second coefficient is strictly positive since $16\pi^2>45$.

**Corollary 0.2 (failure of the triangle inequality at the endpoint $s=3$).** For every $X\in S^5$, every unit $v\in T_XS^5$, and
\[
Y_\varepsilon=\exp_X(\varepsilon v),\qquad Z_\varepsilon=\exp_X(2\varepsilon v),
\]
one has, for all sufficiently small $\varepsilon>0$,
\[
\boxed{\ 
R_3(X,Z_\varepsilon)-R_3(X,Y_\varepsilon)-R_3(Y_\varepsilon,Z_\varepsilon)
 =2\,\frac{16\pi^2-45}{3840\,\pi^3}\,\varepsilon^2+o(\varepsilon^2)>0.
\ }
\tag{0.3}
\]
Hence $R_3$ is not a metric on $S^5$. Equivalently, the exact metric range on $S^5$ does not contain the critical endpoint $s=(n+1)/2=3$; the archived theorem gives failure for all $s>3$, while the present result adds failure at $s=3$ itself.

The leading coefficient $\frac1{32\pi^2}$ in (0.2) agrees with the archived local asymptotic coefficient $\kappa_{n,s}$ at $n=5,s=3$; the new content is the exact second-order coefficient $B=\frac{16\pi^2-45}{3840\pi^3}>0$ and its consequence (0.3).

---

## 1. Archived inputs, notation and what is new

### 1.1 Spectral data on $S^5$

On the unit round $S^5$, $L=-\Delta_{S^5}$ has eigenvalues
\[
\lambda_l=l(l+4),\qquad l=0,1,2,\dots,
\]
with multiplicities
\[
N_l=\binom{l+5}{5}-\binom{l+3}{5}
   =\frac{(l+1)(l+2)^2(l+3)}{12}\quad(l\ge1),
\qquad N_0=1,
\]
and volume
\[
\omega_5=|S^5|=\frac{2\pi^{3}}{\Gamma(3)}=\pi^3.
\]
For $x,y\in S^5$ at geodesic distance $\gamma$, the addition theorem for spherical harmonics gives
\[
R_s(\gamma)=\frac{2}{\omega_5}\sum_{l=1}^{\infty}N_l\,[l(l+4)]^{-s}
 \bigl(1-P_l^{(5)}(\cos\gamma)\bigr),
 \qquad s>\frac52,
\tag{1.1}
\]
where $P_l^{(5)}$ is the zonal spherical function normalized by $P_l^{(5)}(1)=1$; in Gegenbauer notation,
\[
P_l^{(5)}(x)=\frac{C_l^{(2)}(x)}{C_l^{(2)}(1)},
\qquad C_l^{(2)}(1)=\frac{(4)_l}{l!}=\frac{(l+1)(l+2)(l+3)}6 .
\tag{1.2}
\]
For $s=3$ the series (1.1) converges absolutely and uniformly on $[0,\pi]$, since $N_l\lambda_l^{-3}=O(l^{-2})$. Hence $R_3$ is continuous on $[0,\pi]$ and $R_3(0)=0$.

### 1.2 Archived results used

From the archived Part VII report (`smy3n6sgg/m3`) and the accepted follow-ups:

1. **Finiteness threshold.** $R_s(x,y)<\infty$ for $x\ne y$ iff $s>n/2$; on $S^5$ this is $s>5/2$. Moreover $\rho_s=R_s^{1/2}$ is always a Hilbert metric.
2. **Failure above the critical value.** For every closed $n$-manifold and every $s>(n+1)/2$, the geodesic triple $x,\exp_x(\varepsilon v),\exp_x(2\varepsilon v)$ violates the triangle inequality for small $\varepsilon>0$ (Theorem 3 of `smy3n6sgg/m3`).
3. **Local leading term.** The local asymptotic Theorem 2 of `smy3n6sgg/m3` gives $R_s(x,\exp_x v)\sim\kappa_{n,s}d^{\,2s-n}$. At $n=5,s=3$,
 \[
 \kappa_{5,3}=-\frac{2\Gamma(5/2-3)}{4^3\pi^{5/2}\Gamma(3)}
 =\frac1{32\pi^2}.
 \tag{1.3}
 \]
 This is the leading coefficient in (0.2), and at the critical order it only yields a linear term; the sign of the next term is not determined by the archived theorem.
4. **Open boundary.** Open point 1 of `smy3n6sgg/m3` explicitly leaves the boundary value $s=(n+1)/2$ unsettled. The accepted report `smy53zv3c_m1` resolved the positive side for $S^2$ ($1<s\le3/2$, where the boundary is a metric), but did not treat $S^n$ for $n\ge3$.

The present report does not reprove any archived statement; it computes the second-order term at the boundary for $S^5$ and proves its strict positivity.

---

## 2. Exact integral representation at $s=3$

### 2.1 Gegenbauer expansion

Write $x=\cos\gamma$. Since $P_l^{(5)}(\cos\gamma)$ satisfies
\[
\frac{d}{d\gamma}P_l^{(5)}(\cos\gamma)
   =-\sin\gamma\,(P_l^{(5)})'(x),
\]
differentiating (1.1) gives
\[
R_3'(\gamma)=\frac{2}{\pi^3}\sin\gamma
 \sum_{l=1}^{\infty}N_l\lambda_l^{-3}\,(P_l^{(5)})'(x).
\tag{2.1}
\]
For the Gegenbauer polynomials,
\[
\frac{d}{dx}C_l^{(2)}(x)=4\,C_{l-1}^{(3)}(x),\qquad l\ge1,
\tag{2.2}
\]
and
\[
\sum_{k=0}^{\infty}C_k^{(3)}(x)r^k=(1-2xr+r^2)^{-3}.
\tag{2.3}
\]
Using $N_l/C_l^{(2)}(1)=(l+2)/2$ from (1.2), and setting $k=l-1$, one obtains
\[
R_3'(\gamma)=\frac{4}{\pi^3}\sin\gamma\sum_{k=0}^{\infty}b_k\,C_k^{(3)}(x),
\qquad
b_k:=\frac{k+3}{\bigl((k+3)^2-4\bigr)^3}.
\tag{2.4}
\]
(At this stage the series is understood in the Abel sense $r\uparrow1$; the argument below passes to the limit.)

### 2.2 A Laplace moment and the Bessel density

Put $m=k+3\ge3$. Since $4/m^2\le4/9<1$,
\[
m\,(m^2-4)^{-3}
 =m^{-5}\Bigl(1-\frac4{m^2}\Bigr)^{-3}
 =\sum_{j=0}^{\infty}\binom{j+2}{2}4^j m^{-5-2j}
 =\frac12\sum_{j=0}^{\infty}(j+1)(j+2)4^j m^{-5-2j}.
\]
Using $m^{-p}=\Gamma(p)^{-1}\int_0^\infty e^{-mt}t^{p-1}\,dt$ and Tonelli (all terms positive), we get
\[
b_k=\int_0^\infty e^{-(k+3)t}\varrho(t)\,dt,
\qquad
\varrho(t):=\frac12\sum_{j=0}^{\infty}
 \frac{(j+1)(j+2)4^j}{\Gamma(5+2j)}\,t^{4+2j}.
\tag{2.5}
\]
The series defines a positive analytic function. Let
\[
w(t):=t^{5/2}I_{3/2}(2t),\qquad t>0,
\tag{2.6}
\]
where $I_\nu$ is the modified Bessel function. Using the Legendre duplication formula
$\Gamma(2z)=2^{2z-1}\pi^{-1/2}\Gamma(z)\Gamma(z+1/2)$ with $z=j+5/2$, one has
\[
\frac{(j+1)(j+2)4^j}{2\,\Gamma(5+2j)}
 =\frac{\sqrt\pi}{32}\,\frac{1}{j!\,\Gamma(j+5/2)} .
\]
Comparing with the Bessel series
$I_{3/2}(2t)=\sum_{j\ge0}t^{2j+3/2}/(j!\Gamma(j+5/2))$ gives the exact identity
\[
\boxed{\ \varrho(t)=\frac{\sqrt\pi}{32}\,w(t).\ }
\tag{2.7}
\]
Moreover, the elementary formula
\[
I_{3/2}(z)=\sqrt{\frac{2}{\pi z}}\Bigl(\cosh z-\frac{\sinh z}{z}\Bigr)
\]
yields, with $z=2t$,
\[
\boxed{\ w(t)=\frac1{\sqrt\pi}
 \Bigl(t^2\cosh(2t)-\frac t2\sinh(2t)\Bigr).\ }
\tag{2.8}
\]
Formula (2.8) shows that $w(t)\ge0$ for $t>0$ and $w(t)=O(t^4)$ as $t\downarrow0$, while $w(t)\asymp t^2e^{2t}$ as $t\to\infty$.

### 2.3 Abel regularization and passage to the integral

For $r\in(0,1)$ set
\[
R_{3,r}(\gamma):=\frac{2}{\pi^3}\sum_{l=1}^{\infty}N_l\lambda_l^{-3}r^l
 \bigl(1-P_l^{(5)}(\cos\gamma)\bigr).
\]
Because $\sum_lN_l\lambda_l^{-3}<\infty$, $R_{3,r}\to R_3$ uniformly on $[0,\pi]$ as $r\uparrow1$. For fixed $r<1$ we may differentiate termwise (the differentiated series converges uniformly), and arguing as in (2.1)–(2.4),
\[
R_{3,r}'(\gamma)=\frac{4r}{\pi^3}\sin\gamma\,S_r(x),
\qquad
S_r(x):=\sum_{k=0}^{\infty}b_k r^kC_k^{(3)}(x).
\]
Insert (2.5), interchange sum and integral (absolute convergence), and use the generating function (2.3) with $r e^{-t}$ in place of $r$:
\[
\begin{aligned}
S_r(x)
 &=\int_0^\infty e^{-3t}\varrho(t)
   \sum_{k=0}^{\infty}C_k^{(3)}(x)(re^{-t})^k\,dt\\
 &=\int_0^\infty e^{-3t}\varrho(t)
   \bigl(1-2xre^{-t}+r^2e^{-2t}\bigr)^{-3}\,dt .
\end{aligned}
\tag{2.9}
\]
Fix a compact set $|x|\le c<1$. For $r\le1$ and $t\ge0$,
\[
1-2xre^{-t}+r^2e^{-2t}=(re^{-t}-x)^2+1-x^2\ge1-c^2>0,
\]
so the integrands in (2.9) are dominated uniformly in $r\le1$ by $(1-c^2)^{-3}e^{-3t}\varrho(t)$, which is integrable since $e^{-3t}w(t)=O(t^2e^{-t})$. The $x$-derivative of the integrand is bounded uniformly by
$6(1-c^2)^{-4}e^{-3t}\varrho(t)$; hence the family $\{S_r\}$ is uniformly equicontinuous on compact subsets of $(-1,1)$. Dominated convergence gives pointwise convergence $S_r(x)\to S(x)$, where
\[
S(x)=\int_0^\infty e^{-3t}\varrho(t)
 \bigl(1-2xe^{-t}+e^{-2t}\bigr)^{-3}\,dt.
\]
Using $1-2xe^{-t}+e^{-2t}=2e^{-t}(\cosh t-x)$ and (2.7), we get
\[
e^{-3t}\varrho(t)\bigl(2e^{-t}(\cosh t-x)\bigr)^{-3}
 =\frac{\sqrt\pi}{256}\,w(t)(\cosh t-x)^{-3}.
\]
The standard differentiation theorem for a pointwise convergent sequence with derivatives converging uniformly on compacts of $(0,\pi)$ now yields that $R_3\in C^1(0,\pi)$ and
\[
\boxed{\ 
R_3'(\gamma)=K\sin\gamma\,J_3(\cos\gamma),
\qquad
J_p(x):=\int_0^\infty w(t)(\cosh t-x)^{-p}\,dt,
\quad
K:=\frac{1}{64\pi^{5/2}}.
\ }
\tag{2.10}
\]
Indeed $(4/\pi^3)(\sqrt\pi/256)=1/(64\pi^{5/2})$.

### 2.4 The second derivative

For $0<\gamma<\pi$, $z(t)=\cosh t-x\ge1-x>0$, and differentiating (2.10) under the integral is justified by the exponential decay of $e^{-3t}$-type bounds at infinity and the positive lower bound $z(t)\ge1-\cos\gamma$ near $t=0$. Since $\partial_\gamma J_3(\cos\gamma)=-3\sin\gamma\,J_4(\cos\gamma)$, we get
\[
\boxed{\ 
R_3''(\gamma)=K\int_0^\infty w(t)\,
 \frac{x(\cosh t-x)-3(1-x^2)}{(\cosh t-x)^4}\,dt,
 \qquad x=\cos\gamma.
\ }
\tag{2.11}
\]

---

## 3. Local asymptotics of the potential integrals

Set
\[
u:=\cosh t-1\in(0,\infty),\qquad
du=\sinh t\,dt,
\]
and define
\[
\phi(u):=\frac{w(\operatorname{arcosh}(1+u))}{\sinh(\operatorname{arcosh}(1+u))},
\qquad
I_p(d):=\int_0^\infty\phi(u)(u+d)^{-p}\,du\quad(d>0).
\tag{3.1}
\]
Then, with $d=1-x=1-\cos\gamma$,
\[
J_p(x)=I_p(d).
\tag{3.2}
\]

### Lemma 3.1 (local expansion and asymptotics)

Let $\phi$ be as in (3.1). Then, as $u\downarrow0$,
\[
\phi(u)=c_0u^{3/2}+c_1u^{5/2}+O(u^{7/2}),
\qquad
c_0=\frac{8\sqrt2}{3\sqrt\pi},\qquad
c_1=\frac{13}{60}c_0=\frac{26\sqrt2}{45\sqrt\pi}.
\tag{3.3}
\]
Moreover, as $d\downarrow0$,
\[
\boxed{\ 
I_3(d)=\sqrt{2\pi}\,d^{-1/2}+C_*+O(d^{1/2}),
\quad
I_4(d)=\frac{\sqrt{2\pi}}6\,d^{-3/2}+O(d^{-1/2}),
\ }
\tag{3.4}
\]
where
\[
\boxed{\ C_*=\frac{16\pi^2-45}{30\sqrt\pi}.\ }
\tag{3.5}
\]

### 3.1 Proof of (3.3)

From (2.8),
\[
w(t)=\frac1{\sqrt\pi}\Bigl(t^2\cosh(2t)-\frac t2\sinh(2t)\Bigr).
\]
Using the Taylor series of $\cosh(2t)$ and $\sinh(2t)$ at $t=0$,
\[
t^2\cosh(2t)=t^2+2t^4+\frac23t^6+O(t^8),\qquad
\frac t2\sinh(2t)=t^2+\frac23t^4+\frac{2}{15}t^6+O(t^8),
\]
so
\[
w(t)=\frac1{\sqrt\pi}\Bigl(\frac43t^4+\frac{8}{15}t^6+O(t^8)\Bigr)
 =\frac{4}{3\sqrt\pi}t^4\Bigl(1+\frac25t^2+O(t^4)\Bigr).
\tag{3.6}
\]
Also $u=\cosh t-1=\frac12t^2+\frac1{24}t^4+O(t^6)$, hence
$t^2=2u-\frac13u^2+O(u^3)$ and
\[
t^{2}=\,2u\Bigl(1-\frac u6+O(u^2)\Bigr),\qquad
t^3=(2u)^{3/2}\Bigl(1-\frac u4+O(u^2)\Bigr).
\]
Since $\sinh t=t(1+\frac16t^2+O(t^4))$,
\[
\begin{aligned}
\phi(u)
 &=\frac{\frac{4}{3\sqrt\pi}t^4(1+\frac25t^2+O(t^4))}
        {t(1+\frac16t^2+O(t^4))}\\
 &=\frac{4}{3\sqrt\pi}t^3\Bigl(1+\Bigl(\frac25-\frac16\Bigr)t^2+O(t^4)\Bigr)
 =\frac{4}{3\sqrt\pi}t^3\Bigl(1+\frac{7}{30}t^2+O(t^4)\Bigr).
\end{aligned}
\]
Substituting $t^3=(2u)^{3/2}(1-\frac u4+O(u^2))$ and $t^2=2u+O(u^2)$ gives
\[
\phi(u)=\frac{4(2u)^{3/2}}{3\sqrt\pi}
 \Bigl(1+\Bigl(\frac{7}{15}-\frac14\Bigr)u+O(u^2)\Bigr)
 =\frac{8\sqrt2}{3\sqrt\pi}u^{3/2}\Bigl(1+\frac{13}{60}u+O(u^2)\Bigr),
\]
which is (3.3).

### 3.2 The substitution $r=e^{-t}$ and a reduced finite-part problem

Put
\[
r=e^{-t}\in(0,1),\qquad s=1-r\in(0,1),\qquad t=-\log(1-s),\qquad
u=\cosh t-1=\frac{s^2}{2(1-s)}.
\tag{3.7}
\]
Also set
\[
N(s):=4t^2(1+r^4)-2t(1-r^4)
      =4\log^2 r\,(1+r^4)+2\log r\,(1-r^4).
\tag{3.8}
\]
A direct calculation from (2.8) and $dt=ds/(1-s)$ gives, for every $d>0$,
\[
\boxed{\ 
I_3(d)=\frac1{\sqrt\pi}\int_0^1
 \frac{N(s)}{\bigl(s^2+2d(1-s)\bigr)^3}\,ds.
\ }
\tag{3.9}
\]
Indeed, $(u+d)=[s^2+2d(1-s)]/[2(1-s)]$ and the Jacobian factors combine with (2.8). Near $s=0$, expanding $-\log(1-s)=s+\frac{s^2}{2}+\cdots$ gives (for instance by direct power-series expansion)
\[
N(s)=\frac{32}{3}s^4+\frac{784}{315}s^6+\frac{784}{315}s^7+O(s^8).
\tag{3.10}
\]
In particular $N(s)=cs^4+O(s^6)$ at $0$ with $c=32/3$, and $N(s)=O(\log^2(1-s))$ at $s=1$ is integrable.

We now extract the limit in (3.4). Define the Hadamard finite part
\[
\operatorname{FP}(N):=\lim_{\eta\downarrow0}
 \Bigl(\int_\eta^1N(s)s^{-6}\,ds-\frac{c}{\eta}\Bigr),
 \qquad c=\frac{32}{3}.
\tag{3.11}
\]
The following elementary calculation is useful.

**Claim.** $\displaystyle
\lim_{d\downarrow0}\Bigl(I_3(d)-\sqrt{2\pi}\,d^{-1/2}\Bigr)
 =\frac1{\sqrt\pi}\Bigl(\operatorname{FP}(N)+\frac c2\Bigr).$

*Proof of the claim.* Fix small $\eta>0$ and split $\int_0^1=\int_0^\eta+\int_\eta^1$.
On $[\eta,1]$, the kernel $(s^2+2d(1-s))^{-3}$ is uniformly bounded and converges to $s^{-6}$, so
\[
\int_\eta^1\frac{N(s)}{(s^2+2d(1-s))^3}\,ds\longrightarrow \int_\eta^1N(s)s^{-6}\,ds.
\]
On $[0,\eta]$, write $N(s)=cs^4+R(s)$ with $R(s)=O(s^6)$. The $R$-term converges by dominated convergence to $\int_0^\eta R(s)s^{-6}ds$. For the leading term, put $\varepsilon=\sqrt{2d}$ and $s=\varepsilon v$:
\[
c\int_0^\eta \frac{s^4}{(s^2+2d(1-s))^3}\,ds
 =c\varepsilon^{-1}\int_0^{\eta/\varepsilon}
 \frac{v^4}{(1+v^2-\varepsilon v)^3}\,dv.
\tag{3.12}
\]
We use the standard elementary limits
\[
\int_0^\infty\frac{v^4}{(1+v^2)^3}\,dv=\frac{3\pi}{16},
\qquad
\int_R^\infty\frac{v^4}{(1+v^2)^3}\,dv=\frac1R+O(R^{-3}),
\tag{3.13}
\]
and
\[
\frac{d}{d\varepsilon}\Big|_{\varepsilon=0}
 \int_0^\infty \frac{v^4}{(1+v^2-\varepsilon v)^3}\,dv
 =3\int_0^\infty\frac{v^5}{(1+v^2)^4}\,dv=\frac12,
\tag{3.14}
\]
so that the integral in (3.12) equals
$\frac{3\pi}{16}+\frac{\varepsilon}{2}-\frac{\varepsilon}{\eta}+O(\varepsilon^2)$ uniformly for fixed $\eta$. Therefore
\[
c\int_0^\eta\frac{s^4}{(s^2+2d(1-s))^3}\,ds
 =c\Bigl[\frac{3\pi}{16}\varepsilon^{-1}+\frac12-\frac1\eta\Bigr]+o(1).
\]
Multiplying by $1/\sqrt\pi$ and recalling $c=32/3$ and $\varepsilon^{-1}=(2d)^{-1/2}$ gives the leading term
\[
\frac1{\sqrt\pi}\frac{32}{3}\frac{3\pi}{16}\frac1{\sqrt{2d}}
 =\sqrt{2\pi}\,d^{-1/2}.
\]
Adding the three contributions and letting $\eta\downarrow0$, the constant is
\[
\frac1{\sqrt\pi}\Bigl[c\Bigl(\frac12-\frac1\eta\Bigr)
 +\int_0^\eta\!R(s)s^{-6}ds+\int_\eta^1\!N(s)s^{-6}ds\Bigr]
 =\frac1{\sqrt\pi}\Bigl(\frac c2+\operatorname{FP}(N)\Bigr),
\]
because $\int_\eta^1N(s)s^{-6}ds-c/\eta\to\operatorname{FP}(N)$ and $\int_0^\eta R(s)s^{-6}ds\to0$. This proves the claim. $\square$

### 3.3 Evaluation of $\operatorname{FP}(N)$ by a Beta-derivative continuation

For $\Re b>-4$ define
\[
F(b):=\int_0^1N(s)s^{b-1}\,ds.
\tag{3.15}
\]
Near $s=0$, $N(s)=cs^4+O(s^6)$ gives $N(s)s^{b-1}=cs^{b+3}+O(s^{b+5})$, integrable for $\Re b>-4$; near $s=1$, $N(s)=O(\log^2(1-s))$ is integrable. For $\Re b>-4$, substitute $r=1-s$ and use (3.8):
\[
F(b)=\int_0^1\Bigl(4\log^2r\,(1+r^4)+2\log r\,(1-r^4)\Bigr)(1-r)^{b-1}\,dr.
\]
Let
\[
B(\alpha,\beta):=\int_0^1r^{\alpha-1}(1-r)^{\beta-1}\,dr
 =\frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha+\beta)}.
\]
Then, for $\Re b>-4$ (and by analytic continuation for all $b$ away from poles),
\[
F(b)=4\,\partial_\alpha^2B(\alpha,b)\big|_{\alpha=1}
     +4\,\partial_\alpha^2B(\alpha,b)\big|_{\alpha=5}
     +2\,\partial_\alpha B(\alpha,b)\big|_{\alpha=1}
     -2\,\partial_\alpha B(\alpha,b)\big|_{\alpha=5}.
\tag{3.16}
\]
Since the meromorphic continuation of $F(b)$ to $b=-5$ agrees with the Hadamard finite part $\operatorname{FP}(N)$ (this follows by splitting $N=cs^4+R$ as above: the term $c\int_0^\delta s^{b+3}ds=c\delta^{b+4}/(b+4)$ evaluates at $b=-5$ to $-c/\delta$, and the remainder is analytic at $b=-5$), it remains to compute $F(-5)$.

Use the standard identities
\[
\partial_\alpha B=B\bigl(\psi(\alpha)-\psi(\alpha+b)\bigr),
\]
\[
\partial_\alpha^2B=B\Bigl[\bigl(\psi(\alpha)-\psi(\alpha+b)\bigr)^2
 +\psi_1(\alpha)-\psi_1(\alpha+b)\Bigr],
\]
with $\psi=\Gamma'/\Gamma$ and $\psi_1=\psi'$. Set $\varepsilon=b+5\to0$. Then
\[
\psi(\varepsilon-4)=\psi(\varepsilon)-\sum_{j=1}^4\frac1{\varepsilon-j},
\qquad
\psi_1(\varepsilon-4)=\psi_1(\varepsilon)+\sum_{j=1}^4\frac1{(\varepsilon-j)^2}.
\]
Using
\[
\psi(\varepsilon)=-\frac1\varepsilon-\gamma+O(\varepsilon),\qquad
\psi_1(\varepsilon)=\frac1{\varepsilon^2}+O(1),
\]
and, from $B(1,b)=1/b$ and $B(5,b)=24/\prod_{j=0}^4(b+j)$,
\[
B(1,b)=\frac1{\varepsilon-5},\qquad
B(5,b)=\frac{24}{\prod_{j=1}^5(\varepsilon-j)},
\]
one substitutes into (3.16). The Laurent poles at $\varepsilon=0$ cancel; a direct expansion gives
\[
F(-5)=-\frac{41}{6}+\frac{8\pi^2}{15}.
\tag{3.17}
\]
(For transparency, the needed expansions are
$\sum_{j=1}^4(\varepsilon-j)^{-1}=-\frac{25}{12}-\frac{205}{144}\varepsilon+O(\varepsilon^2)$,
$\sum_{j=1}^4(\varepsilon-j)^{-2}=\frac{205}{144}+\frac{2035}{864}\varepsilon+O(\varepsilon^2)$,
$B(1,b)=\frac1{\varepsilon-5}=-\frac15-\frac{\varepsilon}{25}+O(\varepsilon^2)$, and
$B(5,b)=-\frac15-\frac{137}{300}\varepsilon+O(\varepsilon^2)$.)

Combining (3.17) with the claim of Section 3.2 and $c/2=16/3$:
\[
C_*=\frac1{\sqrt\pi}\Bigl(-\frac{41}{6}+\frac{8\pi^2}{15}+\frac{16}{3}\Bigr)
 =\frac1{\sqrt\pi}\Bigl(\frac{8\pi^2}{15}-\frac32\Bigr)
 =\frac{16\pi^2-45}{30\sqrt\pi}.
\]
This proves the first asymptotic in (3.4).

### 3.4 The asymptotic of $I_4$

For $p=4$, scale $u=dv$ in (3.1). Using $\phi(u)=c_0u^{3/2}+O(u^{5/2})$ from (3.3),
\[
I_4(d)=c_0d^{-3/2}\int_0^\infty\frac{v^{3/2}}{(1+v)^4}\,dv+O(d^{-1/2})
 =c_0B\Bigl(\frac52,\frac32\Bigr)d^{-3/2}+O(d^{-1/2}).
\]
Since $B(5/2,3/2)=\pi/16$ and $c_0=8\sqrt2/(3\sqrt\pi)$,
\[
c_0B\Bigl(\frac52,\frac32\Bigr)
 =\frac{8\sqrt2}{3\sqrt\pi}\cdot\frac{\pi}{16}
 =\frac{\sqrt{2\pi}}6.
\]
This proves the second asymptotic in (3.4).

---

## 4. Proof of Theorem 0.1 and Corollary 0.2

From (2.11) and (3.2), with $x=\cos\gamma$ and $d=1-x=1-\cos\gamma$,
\[
R_3''(\gamma)=K\Bigl[xI_3(d)-3(1-x^2)I_4(d)\Bigr]
 =K\Bigl[(1-d)I_3(d)-3d(2-d)I_4(d)\Bigr].
\tag{4.1}
\]
Substitute (3.4), writing $A_3:=\sqrt{2\pi}$ and noting $A_4=A_3/6$:
\[
(1-d)I_3(d)=A_3d^{-1/2}+C_*+O(d^{1/2}),
\]
\[
-3d(2-d)I_4(d)
 =-3d(2-d)\Bigl(\frac{A_3}{6}d^{-3/2}+O(d^{-1/2})\Bigr)
 =-A_3d^{-1/2}+O(d^{1/2}).
\]
The singular $d^{-1/2}$ terms cancel, and therefore
\[
\lim_{\gamma\downarrow0}R_3''(\gamma)
 =K\,C_*
 =\frac1{64\pi^{5/2}}\cdot\frac{16\pi^2-45}{30\sqrt\pi}
 =\frac{16\pi^2-45}{1920\pi^3}
 =:2B.
\tag{4.2}
\]
Also, from (2.10) and the first asymptotic in (3.4),
\[
\lim_{\gamma\downarrow0}R_3'(\gamma)
 =K\lim_{\gamma\downarrow0}\sin\gamma\,\sqrt{2\pi}\,(1-\cos\gamma)^{-1/2}
 =K\,\sqrt{2\pi}\,\sqrt2
 =\frac{1}{32\pi^2}=:A.
\tag{4.3}
\]
Indeed $\sin\gamma\sim\gamma$ and $1-\cos\gamma\sim\gamma^2/2$.

Since $R_3\in C^2(0,\pi)$ and $R_3''$ extends continuously to $\gamma=0$ with value $2B$, we may integrate: for $0<\delta<\gamma$,
\[
R_3'(\gamma)-R_3'(\delta)=\int_\delta^\gamma R_3''(s)\,ds
 \longrightarrow\int_0^\gamma R_3''(s)\,ds
 =2B\gamma+o(\gamma)
\]
as $\delta\downarrow0$. Letting $\delta\downarrow0$ and using (4.3) gives
$R_3'(\gamma)=A+2B\gamma+o(\gamma)$. Integrating once more from $0$ to $\gamma$, using $R_3$ continuous at $0$ and $R_3(0)=0$, yields
\[
R_3(\gamma)=A\gamma+B\gamma^2+o(\gamma^2),
\]
which is (0.2) with
\[
A=\frac1{32\pi^2},\qquad
B=\frac{16\pi^2-45}{3840\pi^3}>0.
\]

Finally, for $X\in S^5$, unit $v\in T_XS^5$ and small $\varepsilon>0$, the points
$X$, $Y_\varepsilon=\exp_X(\varepsilon v)$, $Z_\varepsilon=\exp_X(2\varepsilon v)$
satisfy $d_{S^5}(X,Y_\varepsilon)=d_{S^5}(Y_\varepsilon,Z_\varepsilon)=\varepsilon$ and
$d_{S^5}(X,Z_\varepsilon)=2\varepsilon$ (for $\varepsilon<\pi/2$). Since $R_3$ is a function of geodesic distance,
\[
\begin{aligned}
R_3(X,Z_\varepsilon)-R_3(X,Y_\varepsilon)-R_3(Y_\varepsilon,Z_\varepsilon)
 &=R_3(2\varepsilon)-2R_3(\varepsilon)\\
 &=\bigl(2A\varepsilon+4B\varepsilon^2+o(\varepsilon^2)\bigr)
   -2\bigl(A\varepsilon+B\varepsilon^2+o(\varepsilon^2)\bigr)\\
 &=2B\varepsilon^2+o(\varepsilon^2)>0
\end{aligned}
\]
for all sufficiently small $\varepsilon>0$, because $B>0$. This proves Corollary 0.2.

---

## 5. Deterministic verification

The script `verify.py` (run with `python3`, saved output in `verify_output.txt`) checks, deterministically and in double precision unless stated otherwise:

1. The exact constants $A$, $C_*$, $K$, $B$ and their positivity.
2. The $S^5$ spectral multiplicities, the Gegenbauer ratio $N_l/C_l^{(2)}(1)=(l+2)/2$, and the equality of $A$ with the archived local coefficient $\kappa_{5,3}$.
3. The exact Bessel/Laplace moment identity $\varrho(t)=(\sqrt\pi/32)t^{5/2}I_{3/2}(2t)$ coefficient by coefficient in SymPy, and the moment values $b_k=\int e^{-(k+3)t}\varrho(t)dt$ in 50-digit mpmath arithmetic.
4. The local expansion (3.3) with $c_0,c_1$ exact.
5. The finite part $\operatorname{FP}(N)=8\pi^2/15-41/6$, both by a high-precision numerical finite-part integral and by exact Laurent cancellation in SymPy.
6. The asymptotics (3.4) of $I_3(d)$ and $I_4(d)$ by deterministic quadrature at several $d$.
7. The endpoint limits $R_3'(0+)=A$ and $R_3''(0+)=2B$.
8. The integral representation (2.10) against the direct spectral series (1.1) at $\gamma=1$ (agreement to $2\times10^{-7}$ with 30\,000 terms).
9. Positive excess $R_3(2\varepsilon)-2R_3(\varepsilon)>0$ at $\varepsilon=0.05,0.1,0.2$, and its agreement with $2B\varepsilon^2+O(\varepsilon^3)$.

The saved run ends with `ALL CHECKS PASSED`.

---

## 6. Scope and limitations

* **Geometry.** Only the unit round $S^5$ is treated. The result does not assert anything about other dimensions $n\neq5$, about general closed manifolds, or about non-constant-curvature spaces.
* **Order.** Only the critical order $s=3=(n+1)/2$ is treated. The report does **not** determine the full metric range on $S^5$: it shows failure at $s=3$ and the archived theorem gives failure for $s>3$, but $2.5<s<3$ is not decided here.
* **Nature of the violation.** The violating triple is a small geodesic triple; the theorem proves failure for all sufficiently small $\varepsilon>0$ (with the exact asymptotic excess $2B\varepsilon^2$). No claim is made about the optimal size of $\varepsilon$ or about non-geodesic triples.
* **Other geometries and dimensions.** The method uses the special elementary Bessel function $I_{3/2}$ and the exact value at $n=5$. Although the same integral representation can be written in every dimension, the evaluation of the constant differs; no claim is made here for $S^4$ or $S^n$ with $n\ge6$.
* **No literature-priority claim.** The separation into classical, archived and new material is given in `sources.md`.

---

## 7. Classical inputs used

The following standard facts are used as background; none is claimed as new.

1. Spectral decomposition of $-\Delta_{S^5}$, the addition theorem for spherical harmonics, and the Gegenbauer form of zonal spherical functions (see e.g. standard references on spherical harmonics).
2. Gegenbauer polynomials: $C_l^{(\lambda)}(1)=(2\lambda)_l/l!$ (for $\lambda=2$ this gives $C_l^{(2)}(1)=(l+1)(l+2)(l+3)/6$); derivative identity $\frac{d}{dx}C_l^{(\lambda)}=2\lambda C_{l-1}^{(\lambda+1)}$; generating function $(1-2xr+r^2)^{-\lambda}=\sum_{k\ge0}C_k^{(\lambda)}(x)r^k$.
3. Modified Bessel function $I_\nu$: its positive series, the duplication formula for $\Gamma$, and the elementary expression of $I_{3/2}$.
4. Beta/Gamma identities: $B(a,b)=\Gamma(a)\Gamma(b)/\Gamma(a+b)$, digamma/polygamma recurrences, and the standard Laurent expansions of $\psi$ and $\psi_1$ at $0$.
5. Domination, Fubini–Tonelli, the differentiation theorem for sequences with uniformly convergent derivatives on compact subsets, and Laplace-transform representation of powers.
