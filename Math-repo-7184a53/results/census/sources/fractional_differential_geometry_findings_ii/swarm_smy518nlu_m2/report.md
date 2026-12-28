# Second variation and long-wavelength instability of the periodic fractional half-slab on flat tori

**Member:** `m2` (swarm `smy518nlu`, direction `d4`)
**Status:** self-contained theorem with complete proof; deterministic verification in `verify.py` / `verify_output.txt`. No claim of priority in the literature is made.

---

## 1. Setting, conventions, and inherited results

Let $n\ge 2$ and $0<\alpha<1$. Put
$$
m:=n-1,\qquad \beta:=\frac{n+\alpha}{2},\qquad
p:=1+\alpha,\qquad \gamma:=\frac{1+\alpha}{2}=\frac p2 .
$$
Let $(A_1,\dots,A_m)\in(0,\infty)^m$ and $B>0$. Consider the flat rectangular torus
$$
\mathbb T_A\times \mathbb T_B,\qquad
A=(A_1,\dots,A_m),\qquad |\mathbb T_A|=\prod_{j=1}^m A_j=:V ,
$$
with coordinates $(x,t)$, $x\in\mathbb T_A=\prod_j\mathbb R/A_j\mathbb Z$ and $t\in\mathbb T_B=\mathbb R/B\mathbb Z$. The **unnormalized fractional perimeter** is, exactly as in the archived Part IV,
$$
P_\alpha(E):=\int_E\int_{(\mathbb T_A\times\mathbb T_B)\setminus E}
\bigl(|x-y|^2+(t-s)^2\bigr)^{-\beta}\,dx\,dt\,dy\,ds .
\tag{1.1}
$$
The **periodic half-slab** is
$$
E_0:=\{(x,t)\in\mathbb T_A\times\mathbb T_B:\ 0<t<B/2\}.
\tag{1.2}
$$
The following facts are taken from the archived volume (Part IV):

* (A1) For every $C^1$ boundary and $0<\alpha<1$ the local boundary singularity is integrable, so $P_\alpha(E_0)<\infty$ and smooth graph variations have finite perimeter (Theorem 1(a)).
* (A2) First variation: if $\partial E$ is $C^{1,1}$ and $\varphi$ is a compactly supported normal variation, then
  $\frac d{d\varepsilon}\big|_0 P_\alpha(E_\varepsilon)=\int_{\partial E}H_{\alpha,E}\,\varphi\,d\sigma$ (Theorem 3).
* (A3) Reflection $t\mapsto -t\pmod B$ swaps $E_0$ with its complement and fixes both boundary tori $t=0$ and $t=B/2$. Hence $H_{\alpha,E_0}\equiv0$ on both boundary components (Corollary 5 and the proof of Proposition 4; the same proof applies to rectangular periodicities). In particular $E_0$ is a critical point of $P_\alpha$.

We write $\kappa_0$ and $\kappa_{1/2}$ for the two kernels on $\mathbb T_A$ given by
$$
\kappa_0(d):=\sum_{j\in\mathbb Z}\sum_{\ell\in\mathbb Z^m}
\bigl(|d+A\ell|^2+(jB)^2\bigr)^{-\beta},
\tag{1.3}
$$
$$
\kappa_{1/2}(d):=\sum_{j\in\mathbb Z}\sum_{\ell\in\mathbb Z^m}
\bigl(|d+A\ell|^2+((j+\tfrac12)B)^2\bigr)^{-\beta}.
\tag{1.4}
$$
The first has a singularity $|d|^{-n-\alpha}$ at $d=0$ (the $j=0,\ell=0$ term); the second is smooth because all normal separations are at least $B/2$. Set
$$
K_\Delta:=\kappa_0-\kappa_{1/2},\qquad \kappa_c:=\kappa_{1/2}.
\tag{1.5}
$$
A Fourier convention on $\mathbb T_A$ is fixed by
$$
\Lambda:=\prod_{j=1}^m\frac{2\pi}{A_j}\mathbb Z,\qquad
f(x)=\sum_{k\in\Lambda}\widehat f_k\,e^{ik\cdot x},\qquad
\widehat f_k=\frac1V\int_{\mathbb T_A}f(x)e^{-ik\cdot x}\,dx .
\tag{1.6}
$$
Thus $\int_{\mathbb T_A}|f|^2 dx=V\sum_{k\in\Lambda}|\widehat f_k|^2$.

---

## 2. Kernel identities and Fourier symbols

Let
$$
C:=C_{n,1,\alpha}:=\pi^{m/2}\frac{\Gamma(\gamma)}{\Gamma(\beta)}>0,
\qquad
c_*:=2^{-p}\frac{\Gamma(1-\gamma)}{\Gamma(1+\gamma)}>0,
\tag{2.1}
$$
and, for $z>0$,
$$
\rho(z):=\frac{2^{1-\gamma}}{\Gamma(\gamma)}\,z^\gamma K_\gamma(z),
\tag{2.2}
$$
where $K_\gamma$ is the modified Bessel function of the second kind. We extend $\rho$ by $\rho(0):=1$. Notice that $C$ is exactly the coefficient $C_{n,1,\alpha}$ of formula (4.2) in the archived Part IV.

### Lemma 2.1 (elementary Bessel facts)
For every $\gamma\in(1/2,1)$:
1. $\rho:(0,\infty)\to(0,1)$ is strictly decreasing, $\rho(0+)=1$, and
   $\rho(z)\sim \frac{2^{1-\gamma}\sqrt{\pi/2}}{\Gamma(\gamma)}z^{\gamma-1/2}e^{-z}$ as $z\to\infty$.
2. For every $r>0$ and $k\neq0$,
   $$
   F_r(k):=\int_{\mathbb R^m}\bigl(|x|^2+r^2\bigr)^{-\beta}e^{-ik\cdot x}\,dx
   =\frac{2\pi^{m/2}}{\Gamma(\beta)}
   \left(\frac{|k|}{2r}\right)^\gamma K_\gamma(|k|r)
   =C r^{-p}\rho(|k|r).
   \tag{2.3}
   $$
   If $k=0$, then $F_r(0)=C r^{-p}$.

**Proof.** The Bessel integral formula is the classical formula for the Fourier transform of $(|x|^2+r^2)^{-\beta}$ in $\mathbb R^m$; here $\beta-m/2=(1+\alpha)/2=\gamma$. It gives the first equality of (2.3). Next,
$K_\gamma(z)\sim 2^{\gamma-1}\Gamma(\gamma)z^{-\gamma}$ at $0$, so
$F_r(k)\to \pi^{m/2}\Gamma(\gamma)/\Gamma(\beta)r^{-2\gamma}=Cr^{-p}$ as $k\to0$. Finally,
$d/dz[z^\gamma K_\gamma(z)]=-z^\gamma K_{\gamma-1}(z)<0$ (the standard Bessel identity and positivity $K_{\gamma-1}>0$), so $\rho$ is strictly decreasing; its value at $0$ is $1$ by the small-$z$ limit, and the large-$z$ asymptotic is the classical one. $\square$

### Lemma 2.2 (Fourier coefficients of $\kappa_0$, $\kappa_{1/2}$)
For every $k\in\Lambda\setminus\{0\}$,
$$
\widehat\kappa_0(k):=\int_{\mathbb T_A}\kappa_0(d)e^{-ik\cdot d}\,dd
=C\left[-c_*|k|^p+2\sum_{j=1}^{\infty}(jB)^{-p}\rho(|k|jB)\right],
\tag{2.4}
$$
$$
\widehat\kappa_{1/2}(k)
:= \int_{\mathbb T_A}\kappa_{1/2}(d)e^{-ik\cdot d}\,dd
=2C\sum_{j=0}^{\infty}((j+\tfrac12)B)^{-p}
\rho\bigl(|k|(j+\tfrac12)B\bigr).
\tag{2.5}
$$
The finite parts at $k=0$ that occur below are
$$
\widehat\kappa_0(0):=2CB^{-p}\zeta(p),\qquad
\widehat\kappa_{1/2}(0):=2CB^{-p}(2^p-1)\zeta(p).
\tag{2.6}
$$
Here the value at $k=0$ is fixed by the homogeneous finite-part convention: for the singular continuum term $j=0$ the analytic continuation in (2.8) vanishes at $k=0$, while the smooth image terms are evaluated at $k=0$ by continuity; equivalently, these are the finite limits of the differences
$\widehat\kappa_0(0)-\widehat\kappa_0(k)$ that enter (3.15).

**Proof.** By tiling $\mathbb R^m$ with the cells of $\mathbb T_A$,
$$
\int_{\mathbb T_A}\sum_{\ell\in\mathbb Z^m}(|d+A\ell|^2+r^2)^{-\beta}
e^{-ik\cdot d}\,dd
=\int_{\mathbb R^m}(|x|^2+r^2)^{-\beta}e^{-ik\cdot x}\,dx=F_r(k).
\tag{2.7}
$$
Summing (2.7) over $j\in\mathbb Z$ gives
$\widehat\kappa_0(k)=\sum_{j\in\mathbb Z}F_{jB}(k)$, where the $j=0$ term has to be interpreted as the homogeneous distribution $\mathrm{fp}\,|x|^{-n-\alpha}$ (for $k\neq0$ its Fourier transform is fixed by analytic continuation from $0<\Re\lambda<m$ in the Riesz identity). By the classical Riesz-kernel formula
$$
\int_{\mathbb R^m}|x|^{-2\beta}e^{-ik\cdot x}\,dx
=\pi^{m/2}2^{m-2\beta}
\frac{\Gamma((m-2\beta)/2)}{\Gamma(\beta)}|k|^{2\beta-m},
\tag{2.8}
$$
and here $m-2\beta=-p$, $(m-2\beta)/2=-\gamma$, $2\beta-m=p$. Using
$-\Gamma(-\gamma)=\Gamma(1-\gamma)/\gamma$ and
$\Gamma(1+\gamma)=\gamma\Gamma(\gamma)$ gives the $j=0$ term
$-C c_*|k|^p$. The terms $j\ne0$ are given by Lemma 2.1 and are paired symmetrically ($j$ with $-j$), which proves (2.4). Formula (2.5) is immediate from (2.7) and $F_{-r}=F_r$. Setting $k=0$ in the absolutely summable series (using (2.3) at $k=0$) gives (2.6), since
$\sum_{j\ge1}j^{-p}=\zeta(p)$ and
$\sum_{j\ge0}(j+\frac12)^{-p}=(2^p-1)\zeta(p)$. $\square$

### Lemma 2.3 (pointwise positivity of $K_\Delta$)
$K_\Delta(d)>0$ for every $d\ne0$.

**Proof.** For $d\ne0$,
$$
K_\Delta(d)=\sum_{j\in\mathbb Z}\Bigl[(|d|^2+(jB)^2)^{-\beta}
-\bigl(|d|^2+((j+\tfrac12)B)^2\bigr)^{-\beta}\Bigr].
$$
Use
$(|d|^2+r^2)^{-\beta}=\frac1{\Gamma(\beta)}\int_0^\infty s^{\beta-1}e^{-s|d|^2}e^{-sr^2}\,ds$.
The bracket becomes
$$
\frac1{\Gamma(\beta)}\int_0^\infty s^{\beta-1}e^{-s|d|^2}
\sum_{l\in\mathbb Z}(-1)^l e^{-s(lB/2)^2}\,ds .
\tag{2.9}
$$
By the Poisson summation formula for the alternating Gaussian,
$$
\sum_{l\in\mathbb Z}(-1)^l e^{-al^2}
=\sqrt{\frac\pi a}\sum_{r\in\mathbb Z}e^{-\pi^2(r+1/2)^2/a}>0
\qquad(a>0).
\tag{2.10}
$$
Hence the integrand in (2.9) is strictly positive for $s>0$, so $K_\Delta(d)>0$ for $d\ne0$. $\square$

---

## 3. Exact second variation

For $a,v\in C^\infty(\mathbb T_A)$ define, for small real $\varepsilon$,
$$
E_\varepsilon(a,v):=\{(x,t):\ \varepsilon a(x)<t<B/2+\varepsilon v(x)\}\subset
\mathbb T_A\times\mathbb T_B .
\tag{3.1}
$$
Set
$$
S:=\frac{a+v}{2},\qquad D:=\frac{v-a}{2}.
\tag{3.2}
$$
Thus $a=S-D$, $v=S+D$, and $V_{\mathrm{ol}}(E_\varepsilon(a,v))
=V B/2+2\varepsilon V\!\!\int_{\mathbb T_A}D(x)\,dx$ (exact graph formula). In particular, $D$ has zero mean iff the volume is constant to first order (and, for the linear families below, exactly constant).

### Theorem 3.1 (second variation of the periodic half-slab)
Let $n\ge2$, $0<\alpha<1$, $B>0$, and let $a,v\in C^\infty(\mathbb T_A)$. Then, as $\varepsilon\to0$,
$$
P_\alpha\bigl(E_\varepsilon(a,v)\bigr)
=P_\alpha(E_0)+\varepsilon^2\,Q(S,D)+o(\varepsilon^2),
\tag{3.3}
$$
where
$$
\begin{aligned}
Q(S,D)
={}&\int_{\mathbb T_A}\int_{\mathbb T_A}K_\Delta(x-y)
   \bigl(S(x)-S(y)\bigr)^2\,dx\,dy\\
 &+\int_{\mathbb T_A}\int_{\mathbb T_A}K_\Delta(x-y)
   \bigl(D(x)-D(y)\bigr)^2\,dx\,dy\\
 &\qquad -4\int_{\mathbb T_A}\int_{\mathbb T_A}\kappa_c(x-y)D(x)D(y)\,dx\,dy .
\end{aligned}
\tag{3.4}
$$
Both double integrals in (3.4) are absolutely convergent; the first two because
$K_\Delta(x-y)\sim |x-y|^{-n-\alpha}$ at the diagonal and
$(f(x)-f(y))^2=O(|x-y|^2)$, while the measure in the tangential dimension is
$r^{m-1}dr=r^{n-2}dr$, giving $r^{-\alpha}dr$, integrable for $\alpha<1$. The last integral is finite since $\kappa_c$ is smooth.

If $S$ is replaced by $S+\text{const}$, $Q$ is unchanged; if $S,D$ have zero mean, then in Fourier variables
$$
Q(S,D)=V\sum_{k\in\Lambda\setminus\{0\}}
\Bigl(\sigma_S(k)|\widehat S_k|^2+\sigma_D(k)|\widehat D_k|^2\Bigr),
\tag{3.5}
$$
with the real even symbols
$$
\sigma_S(k):=2\bigl(\widehat\kappa_0(0)-\widehat\kappa_{1/2}(0)
-\widehat\kappa_0(k)+\widehat\kappa_{1/2}(k)\bigr),
\tag{3.6}
$$
$$
\sigma_D(k):=2\bigl(\widehat\kappa_0(0)-\widehat\kappa_{1/2}(0)
-\widehat\kappa_0(k)-\widehat\kappa_{1/2}(k)\bigr).
\tag{3.7}
$$
Moreover $\sigma_S(k)>0$ for all $k\ne0$ (indeed $Q(S,0)>0$ for every nonconstant $S$). The coefficient $\sigma_D(k)$ equals
$$
\sigma_D(k)=2C\left[
c_*|k|^p+2B^{-p}\zeta(p)(2-2^p)
-2B^{-p}\sum_{r=1}^{\infty}\Bigl(\frac r2\Bigr)^{-p}
 \rho\!\left(\frac{|k|rB}{2}\right)\right].
\tag{3.8}
$$

**Proof.** We work on the universal cover and write the periodic extension of $E_\varepsilon$ as the union over $j\in\mathbb Z$ of the intervals $(\varepsilon a(x)+jB,\ B/2+\varepsilon v(x)+jB)$. Thus
$$
P_\alpha(E_\varepsilon(a,v))
=\int_{\mathbb T_A}\int_{\mathbb T_A}\sum_{j\in\mathbb Z}
J_j\bigl(\varepsilon a(x),\,\tfrac B2+\varepsilon v(x);\,
\varepsilon a(y),\,\tfrac B2+\varepsilon v(y);\,x-y\bigr)\,dx\,dy,
\tag{3.9}
$$
where, with
$K_d^\infty(r):=\sum_{\ell\in\mathbb Z^m}(|d+A\ell|^2+r^2)^{-\beta}$,
$$
J_j(p,q;p',q';d):=\int_p^q\!\!\int_{q'+jB}^{p'+(j+1)B}
K_d^\infty(t-s)\,ds\,dt .
\tag{3.10}
$$
For $d\ne0$ we may differentiate under the integral sign and sum over $j$. At the base point
$(p,q,p',q')=(0,B/2,0,B/2)$ the first derivatives sum to zero by (A2)–(A3). The second derivatives are, with $c=B/2$ and after summing over $j$:
$$
\sum_{j}\partial_p^2J_j
=\sum_j\partial_q^2J_j
=\sum_j\partial_{p'}^2J_j
=\sum_j\partial_{q'}^2J_j
=\kappa_0(d)-\kappa_{1/2}(d)=K_\Delta(d),
\tag{3.11}
$$
and
$$
\sum_j\partial_p\partial_{p'}J_j=-\kappa_0(d),\quad
\sum_j\partial_p\partial_{q'}J_j=\kappa_{1/2}(d),
\tag{3.12}
$$
$$
\sum_j\partial_q\partial_{p'}J_j=\kappa_{1/2}(d),\quad
\sum_j\partial_q\partial_{q'}J_j=-\kappa_0(d).
\tag{3.13}
$$
(For instance, $\partial_pJ_j=-\int_{q'+jB}^{p'+(j+1)B}K_d^\infty(p-s)ds$, hence
$\partial_p^2J_j=K_d^\infty(p-p'-(j+1)B)-K_d^\infty(p-q'-jB)$; summing over $j$ gives $\kappa_0-\kappa_{1/2}$, and the other identities are analogous.)

Using the second-order Taylor expansion in the four endpoints at fixed $d\ne0$, then integrating over $x,y$ (all pairings involving $\kappa_0$ being understood in the finite-part sense of Lemma 2.2, fixed by the same homogeneous regularization), gives the finite part of
$$
\begin{aligned}
\varepsilon^2\int_{\mathbb T_A}\int_{\mathbb T_A}\Bigl\{&
\tfrac12K_\Delta(x-y)\bigl(a(x)^2+v(x)^2+a(y)^2+v(y)^2\bigr)\\
&-\kappa_0(x-y)\bigl(a(x)a(y)+v(x)v(y)\bigr)\\
&+\kappa_{1/2}(x-y)\bigl(a(x)v(y)+v(x)a(y)\bigr)\Bigr\}\,dx\,dy .
\end{aligned}
\tag{3.14}
$$
The passage from $d\ne0$ to the diagonal is justified by the standard finite-part distribution $|d|^{-n-\alpha}$ and the estimate $O(|d|^2|d|^{-n-\alpha})$ for the difference quotient; the error is $O(\varepsilon^3)$ on $|d|>\delta$ and $o(\varepsilon^2)$ after subtracting the homogeneous singular part (or, equivalently, by dominated convergence after the usual graph coordinates; the singular part is the same as in the one-boundary single-interface formula, which gives the finite difference integrals below). The diagonal terms combine by symmetry:
$\int\!\!\int K_\Delta(x-y)a(y)^2=\int\!\!\int K_\Delta(x-y)a(x)^2$, etc. Inserting $a=S-D$, $v=S+D$ into (3.14) and using
$$
a^2+v^2=2(S^2+D^2),\quad
a(x)a(y)+v(x)v(y)=2(S(x)S(y)+D(x)D(y)),
$$
$$
a(x)v(y)+v(x)a(y)=2(S(x)S(y)-D(x)D(y)),
$$
a short rearrangement yields exactly (3.4). (By the same token, adding a constant to both $a$ and $v$, which is a normal translation of $E_0$ and leaves $P_\alpha$ invariant, changes $S$ by a constant; hence the constant mode of $S$ is a null direction, and we may subtract the mean of $S$.)

Because $K_\Delta(d)\sim |d|^{-n-\alpha}$ and $\kappa_c$ is smooth, the first two integrals in (3.4) are well-defined for smooth $S,D$; Lemma 2.2 then gives the Fourier representation. More explicitly, for a smooth even kernel $K$ on $\mathbb T_A$ and zero-mean smooth $f$,
$$
\int\!\!\int K(x-y)(f(x)-f(y))^2\,dx\,dy
=V\sum_{k\ne0}2\bigl(\widehat K(0)-\widehat K(k)\bigr)|\widehat f_k|^2
\tag{3.15}
$$
when $\widehat K(0)$ is interpreted by the same homogeneous finite part as in (2.6), while
$\int\!\!\int K(x-y)f(x)f(y)\,dx\,dy=V\sum_k\widehat K(k)|\widehat f_k|^2$.
Applying this to $K_\Delta$ and $\kappa_c$ yields (3.5)–(3.7). Lemma 2.3 gives $Q(S,0)=\int\!\!\int K_\Delta(S(x)-S(y))^2>0$ for nonconstant $S$, so $\sigma_S(k)>0$. Formula (3.8) follows by inserting (2.4)–(2.6) and pairing all positive half-integer multiples of $B$:
$\sum_{j\ge1}(jB)^{-p}\rho(|k|jB)+\sum_{j\ge0}((j+\frac12)B)^{-p}\rho(\dots)=B^{-p}\sum_{r\ge1}(r/2)^{-p}\rho(|k|rB/2)$. $\square$

### Remark 3.1 (the constant-width mode)
The constant $D$ direction changes the volume; for completeness, its second derivative is finite. Indeed, for $a,v$ constant and $\ell=B/2+\varepsilon(v-a)$ the perimeter per unit tangential volume of an interval of width $\ell$ on a circle of length $B$ has second derivative $-2\widehat\kappa_{1/2}(0)$ in $\ell$ at $\ell=B/2$. This gives, for $D_0\ne0$, the negative contribution
$-4V D_0^2\widehat\kappa_{1/2}(0)<0$ in the coefficient of $\varepsilon^2$, consistent with the periodic half-slab being a local maximum in the width direction without a volume constraint. [This remark is not used in the instability proof below; the instability family below is exactly volume preserving.]

---

## 4. Stability and instability consequences

### Corollary 4.1 (common-displacement positivity and the exact modes)
Let $S,D\in C^\infty(\mathbb T_A)$ with $\int D=0$ (volume preservation). If $S$ is not constant and $D=0$, then $Q(S,0)>0$. If $D\ne0$, the sign of the $D$-mode with Fourier wavevector $k\in\Lambda\setminus\{0\}$ is exactly $\operatorname{sgn}\sigma_D(k)$ given by (3.8). Consequently:
1. As $|k|\to0$,
   $$
   \sigma_D(k)\longrightarrow -8C\,B^{-p}\,(2^p-1)\zeta(p)<0.
   \tag{4.1}
   $$
2. As $|k|\to\infty$, $\sigma_D(k)>0$.
   More precisely, by the Bessel asymptotic of Lemma 2.1, for every fixed $B,\alpha$ there is $K_0>0$ so that $\sigma_D(k)>0$ whenever $|k|\ge K_0$. In fact, since $|k|\mapsto\rho(|k|r)$ is strictly decreasing by Lemma 2.1(1), formula (3.8) shows that $t\mapsto\sigma_D$ is strictly increasing on $(0,\infty)$. Together with (1) and (2) this gives a unique threshold $k_*=k_*(n,\alpha,B)>0$ such that
   $$
   \sigma_D(k)<0\iff 0<|k|<k_*,\qquad
   \sigma_D(k)>0\iff |k|>k_*.
   $$
   Thus the unstable $D$-modes on any torus are exactly the dual-lattice vectors in the open ball $0<|k|<k_*$.
3. On a torus with all tangential periods $A_j$ sufficiently small (so every $k\in\Lambda\setminus\{0\}$ has $|k|\ge K_0$), the second variation is strictly positive on every nonzero volume-preserving normal variation modulo normal translations:
   $$
   Q(S,D)>0\qquad\text{whenever }\int D=0\text{ and }(S-\bar S,D)\not\equiv(0,0).
   $$
   Thus $E_0$ is strictly second-variation stable there.

**Proof.** (1) follows from (3.8) and $\rho(0)=1$. The strict monotonicity follows from (3.8) because $c_*|k|^p$ is strictly increasing in $|k|$ and each $\rho(|k|rB/2)$ is strictly decreasing. For (2), use the large-$z$ asymptotic $\rho(z)\le C_1 z e^{-z}$ for $z\ge z_0$; then for $|k|B\ge 2z_0$,
$$
\sum_{r\ge1}\Bigl(\frac r2\Bigr)^{-p}\rho\Bigl(\frac{|k|rB}{2}\Bigr)
\le C_2|k|\sum_{r\ge1}r^{1-p}e^{-|k|rB/2}
\le C_3|k|e^{-|k|B/2},
$$
because $1-p\in(-1,0)$. The positive term $c_*|k|^p$ ($p>1$) and the fixed negative constant in (3.8) are therefore dominated by $c_*|k|^p$ for large $|k|$, so $\sigma_D(k)>0$ eventually. (3) follows because every nonzero dual vector has $|k|\ge 2\pi/\max_j A_j$, and $\sigma_S(k)>0$ by Theorem 3.1; the only null direction is the constant $S$ translation. $\square$

### Theorem 4.2 (exact volume-preserving instability on elongated tori)
Fix $n\ge2$, $0<\alpha<1$, $B>0$ and tangential periods $A_2,\dots,A_m>0$. Then there exists $A_*<\infty$ such that for every $A_1>A_*$ the periodic half-slab $E_0$ is **not** a local minimizer of $P_\alpha$ among smooth sets of the same volume. More explicitly, there exists a nonzero $k\in\Lambda$ (of the form $k=(2\pi/A_1,0,\dots,0)$) such that, with
$$
D_*(x):=\cos(k\cdot x),\qquad E_\varepsilon:=\{\varepsilon D_*(x)<t<B/2-\varepsilon D_*(x)\},
\qquad |\varepsilon|\ \text{small},
\tag{4.2}
$$
one has $\operatorname{Vol}(E_\varepsilon)=\operatorname{Vol}(E_0)$ for all small $\varepsilon$, while
$$
P_\alpha(E_\varepsilon)
=P_\alpha(E_0)+\frac{\varepsilon^2V}{2}\,\sigma_D(k)+o(\varepsilon^2)
<P_\alpha(E_0)\qquad(0<|\varepsilon|\ll1).
\tag{4.3}
$$
Here $\sigma_D(k)<0$ for $A_1$ sufficiently large. In the concrete case $n=2$, $\alpha=1/2$, $B=1$, $A_1=4\pi$, $k=1/2$, one has $\sigma_D(1/2)\approx-57.23686666<0$ (and $Q=V\sigma_D/2\approx-359.62984$).

**Proof.** The family (4.2) has $a=D_*$, $v=-D_*$, hence $S=0$ and $D=D_*$ (up to the sign convention (3.2)); its graph volume is
$\int_{\mathbb T_A}(B/2-2\varepsilon D_*(x))dx=V B/2$ because $\int_{\mathbb T_A}D_*=0$. It stays a smooth graph inside $0<t<B$ for $|\varepsilon|$ small. For the Fourier coefficients of $D_*=\cos(k\cdot x)$ with $k=(2\pi/A_1,0,\dots)$, one has
$|\widehat D_{*,k}|=|\widehat D_{*,-k}|=1/2$, all others zero, so
$V\sum_{k'\ne0}|\widehat D_{*,k'}|^2=V/2$ and (3.5) gives $Q(0,D_*)=\frac V2\sigma_D(k)$. By (4.1), as $A_1\to\infty$ the wavevector $k\to0$ and $\sigma_D(k)\to -8C B^{-p}(2^p-1)\zeta(p)<0$. Hence for all sufficiently large $A_1$ the coefficient of $\varepsilon^2$ is strictly negative. By (3.3) with $o(\varepsilon^2)$, for all sufficiently small nonzero $\varepsilon$ the perimeter is strictly below $P_\alpha(E_0)$. $\square$

### Remark 4.1 (what is and is not proved)
The exact second variation (3.4)–(3.8) gives the complete mode decomposition: all nonconstant common-displacement modes $S$ are strictly stabilizing; the width modes $D$ are destabilizing for an open band $0<|k|<k_*$ (on every fixed torus, only finitely many modes can be unstable since $\sigma_D(k)>0$ for large $|k|$). We have proved an explicit long-torus instability (Theorem 4.2) and a strict second-variation stability statement for sufficiently thin tangential tori (Corollary 4.1(3)); the exact critical aspect ratio for a given $ (n,\alpha,B)$ is determined by the scalar equation $\sigma_D(k)=0$ with $k$ in the dual lattice, but we do not claim a closed-form threshold. The theorem is about second variation and local minimality; it makes no claim about global minimizers or about Euclidean fractional CMC cylinders.

---

## 5. Verification

The deterministic script \texttt{verify.py} in this directory checks:
1. the Bessel/gamma constants (2.1)–(2.2), positivity, monotonicity and the large/small-$k$ limits;
2. the Fourier identities (2.4)–(2.6) against direct numerical Fourier integration and high-precision series;
3. the endpoint derivative identities (3.11)–(3.13) by numerical differentiation of the exact $J_j$ functionals for a smooth kernel;
4. the signs and numerical values of $\sigma_S(k)$ and $\sigma_D(k)$, including the concrete example of Theorem 4.2, and a direct real-space one-dimensional integral check of the Fourier symbol $\sigma_D$ for the cosine mode;
5. the pointwise positivity of $K_\Delta$ (Lemma 2.3) and the constant-width check from Remark 3.1.

It prints intermediate values and ends with \texttt{ALL CHECKS PASSED}. Numerical evaluation is used only as corroboration; all statements in Theorems 3.1, Corollary 4.1 and Theorem 4.2 are proved analytically in the text above.
