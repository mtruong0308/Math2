# Modularity and anomaly of the spectral fractional Laplacian of order $s=\tfrac12$ on a flat two-torus

**Swarm** `smy4zvbn2`, **member** m8, **direction** d2, **targets** N9 / N11 (narrow: one theorem package).

**Files of this directory**
`report.md` (this file, complete proofs), `sources.md` (imported facts and references),
`verify.py` (deterministic mpmath/numpy verification), `verify_output.txt` (saved output, ends with `ALL CHECKS PASSED`).

**One-sentence outcome.** For the spectral fractional Laplacian $A_\tau=(-\Delta_\tau)^{1/2}$ on the flat torus
$T_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$ its spectral zeta function is *exactly* a non-holomorphic
Eisenstein series up to an explicit factor $\rho^{z/2}$ ($\rho=\operatorname{Im}\tau$); this yields
(i) the exact $S$/$T$ (in fact all of $\mathrm{SL}_2(\mathbb Z)$) transformation law
$\zeta(z;\gamma\tau)=|c\tau+d|^{-z}\zeta(z;\tau)$ with the explicit anomaly $|c\tau+d|^{-z}$,
(ii) the exact zeta determinant $\det_{1/2}(\tau)=\rho\,|\eta(\tau)|^2$ with the non-holomorphic
weight-$-1$ law $\det_{1/2}(\gamma\tau)=|c\tau+d|^{-1}\det_{1/2}(\tau)$, and
(iii) a no-go theorem: *no* nonzero holomorphic function obeys that law (or the holomorphic
weight-$-1$ law), so the anomaly is intrinsic;
(iv) the exact fractional heat trace $K(a;\tau)=\frac{\rho}{2\pi a^2}\sum_{\mathbb Z^2}(1+|m+n\tau|^2/a^2)^{-3/2}-1$
with its exact small-$a$ expansion, its exact $S$-law, and the non-classical exponent set $\{-2,1,3,5,\dots\}$.

Every statement is proved below from the listed imported classical facts; every identity is
checked numerically in `verify.py` (26 checks, 40 decimal digits, output in `verify_output.txt`).

---

## 0. Setting, notation, the operator

Let $\tau=\sigma+i\rho\in\mathbb H$ ($\rho>0$), let
$\Lambda_\tau=\mathbb Z+\tau\mathbb Z\subset\mathbb C\cong\mathbb R^2$
and let $T_\tau=\mathbb C/\Lambda_\tau$ be the flat torus with the metric $|dz|^2$ inherited from $\mathbb C$;
its area is $\rho$. Denote by $-\Delta_\tau=-\partial_x^2-\partial_y^2$ the non-negative Laplace–Beltrami operator.

**Lemma 0.1 (spectrum).** *The characters of $T_\tau$ are $e_\xi(x)=e^{2\pi i\,\xi\cdot x}$ with $\xi$ in the dual lattice
$\Lambda_\tau^*=\{\xi\in\mathbb R^2:\ \xi\cdot\lambda\in\mathbb Z\ \ \forall\lambda\in\Lambda_\tau\}=(i/\rho)\,\Lambda_\tau$;
$-\Delta_\tau e_\xi=4\pi^2|\xi|^2e_\xi$. Consequently, after relabelling,*
$$
-\Delta_\tau:\quad \lambda_{m,n}=\frac{4\pi^2|m+n\tau|^2}{\rho^2},\qquad
A_\tau:=(-\Delta_\tau)^{1/2}:\quad \mu_{m,n}=\frac{2\pi|m+n\tau|}{\rho},\qquad (m,n)\in\mathbb Z^2\setminus\{(0,0)\}.
$$

*Proof.* Writing $\xi=(\xi_1,\xi_2)$, the conditions $\xi\cdot 1\in\mathbb Z$, $\xi\cdot\tau\in\mathbb Z$ read
$\xi_1=m'$, $\xi_1\sigma+\xi_2\rho=n'$ with $m',n'\in\mathbb Z$, hence $\xi=m'+i(n'-m'\sigma)/\rho
=i(n'-m'\tau)/\rho\in(i/\rho)\Lambda_\tau$, and conversely every element of $(i/\rho)\Lambda_\tau$ satisfies the two
conditions. Moreover $|\xi|=|n'-m'\tau|/\rho$, and $(m,n)\mapsto (n,-m)$ is a bijection of $\mathbb Z^2$. The
eigenvalue statement is the Fourier theorem on the flat torus. $\square$

For $\operatorname{Re}z>2$ the **spectral zeta function** of $A_\tau$ is
$$
\zeta(z;\tau):=\sum_{(m,n)\ne(0,0)}\mu_{m,n}^{-z}
      =\sum_{(m,n)\ne(0,0)}\Big(\frac{2\pi|m+n\tau|}{\rho}\Big)^{-z}.
\tag{0.1}
$$
(The series converges absolutely for $\operatorname{Re}z>2$, because $\#\{(m,n):|m+n\tau|\le R\}=O(R^2)$.)
We also write
$$
Z_\tau(w):=\sum_{(m,n)\ne(0,0)}|m+n\tau|^{-2w}\quad(\operatorname{Re}w>1),\qquad
E(\tau,w):=\tfrac12\sum_{\substack{(m,n)\in\mathbb Z^2\\ \gcd(m,n)=1}}\rho^{w}|m+n\tau|^{-2w}\quad(\operatorname{Re}w>1),
\tag{0.2}
$$
so that $Z_\tau(w)=2\zeta_R(2w)\rho^{-w}E(\tau,w)$ by unique factorisation $(m,n)=d(m_0,n_0)$.
Here $\zeta_R$ is the Riemann zeta function and $E$ is the standard real-analytic (non-holomorphic) Eisenstein series
(imported fact **I6**). Note $E$ is $\mathrm{SL}_2(\mathbb Z)$-invariant: $E(\gamma\tau,w)=E(\tau,w)$.

**Dedekind eta.** $\eta(\tau)=q^{1/24}\prod_{n\ge1}(1-q^n)$, $q=e^{2\pi i\tau}$, holomorphic, zero-free on $\mathbb H$,
and $\eta(\gamma\tau)=\varepsilon(\gamma)(c\tau+d)^{1/2}\eta(\tau)$ with $|\varepsilon(\gamma)|=1$ (**I8**).

**Remark 0.2 (spectral = restricted on $T_\tau$; no dichotomy).** On $\mathbb R^2$ the integral (restricted) fractional
Laplacian $(-\Delta)^s u(x)=c_{2,s}\,\mathrm{p.v.}\!\int_{\mathbb R^2}(u(x)-u(y))|x-y|^{-2-2s}dy$,
$c_{2,s}=4^s\Gamma(1+s)/(\pi|\Gamma(-s)|)$, is the Fourier multiplier $|\xi|^{2s}$ (**I3**); at $s=\frac12$,
$c_{2,\frac12}=\frac{1}{2\pi}$, and indeed
$\frac1{2\pi}\int_{\mathbb R^2}(1-\cos(\xi\cdot h))|h|^{-3}dh=|\xi|$ (checked in `verify.py`, C0).
For a periodic function $u=\sum_{\xi\in\Lambda_\tau^*}u_\xi e_\xi$ the same operator acts by
multiplication of $u_\xi$ by $|2\pi\xi|^{2s}=|2\pi i(n-m\tau)/\rho|^{2s}$, which is exactly the eigenvalue of the
*spectral* fractional Laplacian $(-\Delta_\tau)^s$ (compare (0.1) at $s=\frac12$; note $A_\tau=(-\Delta_\tau)^{1/2}$ so
$(-\Delta_\tau)^s=A_\tau^{2s}$, not $A_\tau^s$). Thus on the closed torus the
two operators of Part I of the findings volume coincide (there is no boundary), and the order-$s$ operator is simply
the Fourier multiplier $|\xi|^{2s}$. The critical order $s=\frac12$ is distinguished below by a *modular* parity
obstruction (Theorem 4), not by a boundary layer.

---

## Imported classical facts

Each item is used as a black box; exact statements and references are collected in `sources.md`.

* **I1** Fourier theorem on flat tori (Lemma 0.1 above is its elementary part).
* **I2** Poisson summation on a lattice in $\mathbb R^2$; applied to $f(x)=e^{-t|x|^2}$ it gives (1.4) below.
* **I3** The integral fractional Laplacian on $\mathbb R^2$ is the Fourier multiplier $|\xi|^{2s}$ (and $c_{2,s}$ above).
* **I4** Mellin representation $\Gamma(w)Z(w)=\int_0^\infty t^{w-1}(\Theta(t)-1)dt$ ($\operatorname{Re}w>1$).
* **I5** Riemann zeta: $\zeta_R(0)=-\frac12$, $\zeta_R'(0)=-\frac12\ln(2\pi)$, $\zeta_R(-1)=-\frac1{12}$; $\zeta_R$ has a simple pole at $1$ and is regular at $2$.
* **I6** Fourier expansion of the non-holomorphic Eisenstein series (formula (1.7) below).
* **I7** Kronecker's first limit formula (used only as an independent check, Corollary 3.3).
* **I8** Dedekind eta: product formula and modular law.
* **I9** Modified Bessel: $K_{1/2}(z)=\sqrt{\pi/(2z)}\,e^{-z}$, and $K_\nu(z)$ is entire in $\nu$ for $z>0$.
* **I10** Stable subordination identity $e^{-a\sqrt\mu}=\frac{a}{2\sqrt\pi}\int_0^\infty s^{-3/2}e^{-a^2/(4s)}e^{-s\mu}ds$ ($a>0,\mu\ge0$).
* **I11** If $f$ is holomorphic on $\mathbb H$, $k\in\mathbb Z$ is odd and $f(\gamma\tau)=(c\tau+d)^k f(\tau)$ for all
$\gamma\in\mathrm{SL}_2(\mathbb Z)$ (trivial multiplier), then $f\equiv0$ (apply $\gamma=-I$).
* **I12** (only for the consistency check C14) Ray–Singer: $\det'(-\Delta_\tau)=\rho^2|\eta(\tau)|^4$.

---

## Theorem 1 (the zeta function is an Eisenstein series; continuation; functional equation; cusp expansion)

**Theorem 1.** Let $\tau\in\mathbb H$, $\rho=\operatorname{Im}\tau$, $t_0:=\pi/\rho$, $\Theta_\tau(t):=\sum_{(m,n)\in\mathbb Z^2}e^{-t|m+n\tau|^2}$.

1. For $\operatorname{Re}z>2$:
   $$
   \zeta(z;\tau)=\Big(\frac{\rho}{2\pi}\Big)^{z}Z_\tau(z/2)
                =2\,(2\pi)^{-z}\,\zeta_R(z)\,\rho^{z/2}\,E(\tau,z/2).
   \tag{1.1}
   $$
2. $\zeta(\cdot;\tau)$ extends to a meromorphic function on $\mathbb C$ whose only pole is a simple pole at $z=2$ with
   $$
   \operatorname{Res}_{z=2}\zeta(z;\tau)=\frac{\rho}{2\pi},
   $$
   and it has the values $\zeta(0;\tau)=-1$ and $\zeta(-2k;\tau)=0$ for every integer $k\ge1$.
3. (Functional equation.) Identically in $z\in\mathbb C$,
   $$
   \zeta(z;\tau)=2^{\,2-2z}\,\pi^{\,1-z}\,\rho^{\,z-1}\,
      \frac{\Gamma(1-z/2)}{\Gamma(z/2)}\,\zeta(2-z;\tau).
   \tag{1.2}
   $$
4. (Cusp expansion.) With $\varphi(w)=\sqrt\pi\,\dfrac{\Gamma(w-\frac12)\,\zeta_R(2w-1)}{\Gamma(w)\,\zeta_R(2w)}$,
   for $\rho\to\infty$ with $\sigma$ in a compact set and $z$ in a compact set avoiding the pole,
   $$
   \zeta(z;\tau)=2(2\pi)^{-z}\zeta_R(z)\Big(\rho^{\,z}+\rho\,\varphi(z/2)\Big)+O\!\big(e^{-2\pi\rho}\big).
   \tag{1.3}
   $$

**Proof.**
*Step 1 (Poisson/theta).* With $\Theta_\tau$ as above, Poisson summation (**I2**) for $f(x)=e^{-t|x|^2}$ on the lattice
$\Lambda_\tau$ of covolume $\rho$, using $\widehat f(\xi)=\frac{\pi}{t}e^{-\pi^2|\xi|^2/t}$ and
$\Lambda_\tau^*=(i/\rho)\Lambda_\tau$ (Lemma 0.1), gives
$$
\Theta_\tau(t)=\frac{\pi}{\rho t}\,\Theta_\tau\!\Big(\frac{\pi^2}{\rho^2t}\Big),\qquad t>0.
\tag{1.4}
$$
*Step 2 (Mellin representation of $Z_\tau$).* For $\operatorname{Re}w>1$ (**I4**),
$\Gamma(w)Z_\tau(w)=\int_0^\infty t^{w-1}(\Theta_\tau(t)-1)\,dt$. Split at $t_0=\pi/\rho$:
$$
\Gamma(w)Z_\tau(w)=\int_0^{t_0}t^{w-1}(\Theta_\tau(t)-1)dt+\int_{t_0}^{\infty}t^{w-1}(\Theta_\tau(t)-1)dt .
$$
In the first integral insert (1.4) and substitute $v=\pi^2/(\rho^2t)$ (so $t=\pi^2/(\rho^2v)$, $dt=-\pi^2v^{-2}\rho^{-2}dv$,
$t\to0^+\Rightarrow v\to\infty$, $t=t_0\Rightarrow v=t_0$):
$$
\int_0^{t_0}t^{w-1}\Theta_\tau(t)\,dt
 =\pi^{2w-1}\rho^{1-2w}\int_{t_0}^{\infty}v^{-w}\Theta_\tau(v)\,dv,
$$
(the powers: $(\pi^2/\rho^2)^{w-1}v^{1-w}\cdot\frac{\rho v}{\pi}\cdot\frac{\pi^2}{\rho^2v^2}
 =\pi^{2w-1}\rho^{1-2w}v^{-w}$). Writing $\Theta_\tau=1+(\Theta_\tau-1)$ and
$\int_{t_0}^\infty v^{-w}dv=t_0^{1-w}/(w-1)$ (valid initially for $\operatorname{Re}w>1$) gives, after analytic
continuation in $w$ (all remaining integrals converge for every $w\in\mathbb C$ since $\Theta_\tau(v)-1=O(e^{-v})$),
$$
\Gamma(w)Z_\tau(w)=-\frac{t_0^{\,w}}{w(1-w)}+I(w)+\pi^{2w-1}\rho^{1-2w}I(1-w),
\qquad I(w):=\int_{t_0}^{\infty}t^{w-1}\big(\Theta_\tau(t)-1\big)dt,
\tag{1.5}
$$
where $I$ is entire. (Algebra: with $\pi^{2w-1}\rho^{1-2w}t_0^{1-w}=t_0^w$,
$\int_0^{t_0}t^{w-1}(\Theta_\tau-1)dt
=\pi^{2w-1}\rho^{1-2w}I(1-w)+\frac{t_0^w}{w-1}-\frac{t_0^w}{w}
=\pi^{2w-1}\rho^{1-2w}I(1-w)-\frac{t_0^w}{w(1-w)}$,
and adding $\int_{t_0}^\infty t^{w-1}(\Theta_\tau-1)dt=I(w)$ gives (1.5).)

*Step 3 (meromorphic continuation and special values).* Set $G(w):=\Gamma(w)Z_\tau(w)$ equal to the right side of
(1.5). By (1.5), $G$ is meromorphic on $\mathbb C$ with simple poles only at $w=0$ and $w=1$, of residues
$\operatorname{Res}_{w=0}G=-1$ and $\operatorname{Res}_{w=1}G=+t_0=\pi/\rho$. Hence
$Z_\tau(w)=G(w)/\Gamma(w)$ is meromorphic with no pole at $w=0$ (simple pole $\times$ simple zero),
$$
Z_\tau(0)=\lim_{w\to0}wG(w)=-1,
$$
with a simple pole at $w=1$ and $\operatorname{Res}_{w=1}Z_\tau=G$'s residue $=\pi/\rho$, no other poles, and simple
zeros at $w=-1,-2,\dots$ (from $1/\Gamma(w)$). Now (1.1) is (0.1)+(0.2), and
$\zeta(z;\tau)=(\rho/2\pi)^zZ_\tau(z/2)$ inherits: the only pole is at $z=2$ (from $w=1$) with residue
$(\rho/2\pi)^2\cdot 2\cdot(\pi/\rho)=\rho/(2\pi)$ (the factor $2$ because $w=z/2$ maps a residue $\mathrm{Res}_{w=1}$
to $2\,\mathrm{Res}_{w=1}$ as a residue in $z$), $\zeta(0;\tau)=Z_\tau(0)=-1$, and
$\zeta(-2k;\tau)=(\rho/2\pi)^{-2k}Z_\tau(-k)=0$.

*Step 4 (functional equation).* Replace $w$ by $1-w$ in (1.5), multiply by $\pi^{2w-1}\rho^{1-2w}$ and use
$\pi^{2w-1}\rho^{1-2w}t_0^{1-w}=t_0^w$:
$$
\pi^{2w-1}\rho^{1-2w}\Gamma(1-w)Z_\tau(1-w)
 =-\frac{t_0^w}{w(1-w)}+\pi^{2w-1}\rho^{1-2w}I(1-w)+I(w)=\Gamma(w)Z_\tau(w).
\tag{1.6}
$$
Put $w=z/2$ and $Z_\tau(z/2)=(2\pi)^z\rho^{-z}\zeta(z;\tau)$; (1.6) becomes (1.2) after collecting powers
($\pi^{z-1}\rho^{1-z}(2\pi)^{2-z}\rho^{z-2}(2\pi)^{-z}\rho^{z}=2^{2-2z}\pi^{1-z}\rho^{z-1}$).

*Step 5 (cusp expansion).* The classical Fourier expansion of the Eisenstein series (**I6**) is, with
$\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta_R(s)$,
$$
E(\tau,w)=\rho^{w}+\frac{\Lambda(2w-1)}{\Lambda(2w)}\rho^{1-w}
 +\frac{4}{\Lambda(2w)}\sum_{n\ge1}n^{w-\frac12}\sigma_{1-2w}(n)\sqrt\rho\,K_{w-\frac12}(2\pi n\rho)\cos(2\pi n\sigma),
\tag{1.7}
$$
and $\Lambda(2w-1)/\Lambda(2w)=\varphi(w)$. Since $|K_\nu(z)|\le C_\nu z^{-1/2}e^{-z}$ (**I9**), the last sum is
$O(e^{-2\pi\rho})$ for $\rho\to\infty$ uniformly for $w$ in compacta; inserting (1.7) into
$\zeta=2(2\pi)^{-z}\zeta_R(z)\rho^{z/2}E(\tau,z/2)$ gives (1.3). $\square$

---

## Theorem 2 (exact modular law and the anomaly)

**Theorem 2.** For every $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$ and every
$z\in\mathbb C$ (as an identity of meromorphic functions),
$$
\boxed{\ \zeta(z;\gamma\tau)=|c\tau+d|^{-z}\,\zeta(z;\tau)\ }
\tag{2.1}
$$
In particular
$$
\zeta(z;\tau+1)=\zeta(z;\tau)\quad(\text{no anomaly}),\qquad
\zeta(z;-1/\tau)=|\tau|^{-z}\zeta(z;\tau)\quad(\text{anomaly }|\tau|^{-z}).
\tag{2.2}
$$
Equivalently, with $\;\Xi(z;\tau):=2(2\pi)^{-z}\zeta_R(z)E(\tau,z/2)$ one has
$\Xi(z;\gamma\tau)=\Xi(z;\tau)$ and
$$
\zeta(z;\tau)=\rho^{\,z/2}\,\Xi(z;\tau),\qquad \rho(\gamma\tau)^{z/2}=|c\tau+d|^{-z}\rho^{z/2}.
\tag{2.3}
$$
Thus $\zeta(z;\cdot)$ is an $\mathrm{SL}_2(\mathbb Z)$-invariant function of $\tau$ multiplied by the
*non-holomorphic* factor $\rho^{z/2}$; the "anomaly" in (2.1) is exactly that factor.

**Proof.** Let $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}$. For a lattice vector $\lambda=m+n\tau$,
$$
m+n\gamma\tau=\frac{m(c\tau+d)+n(a\tau+b)}{c\tau+d}=\frac{m'\tau+n'}{c\tau+d},
\qquad \binom{m'}{n'}=\begin{pmatrix}c&a\\ d&b\end{pmatrix}\binom{m}{n}.
$$
The matrix $\begin{pmatrix}c&a\\ d&b\end{pmatrix}$ has determinant $cb-ad=-1$, so it is a bijection of $\mathbb Z^2$
permuting $\mathbb Z^2\setminus\{0\}$. Hence $|m+n\gamma\tau|=|m'\tau+n'|/|c\tau+d|$ and
$$
Z_{\gamma\tau}(w)=|c\tau+d|^{2w}Z_\tau(w).
\tag{2.4}
$$
Also $\operatorname{Im}(\gamma\tau)=\rho/|c\tau+d|^2$. Therefore
$$
\zeta(z;\gamma\tau)=\Big(\frac{\rho(\gamma\tau)}{2\pi}\Big)^{z}Z_{\gamma\tau}(z/2)
 =\Big(\frac{\rho}{2\pi}\Big)^{z}|c\tau+d|^{-2z}\cdot|c\tau+d|^{z}Z_\tau(z/2)
 =|c\tau+d|^{-z}\zeta(z;\tau).
$$
The identity extends from $\operatorname{Re}z>2$ to all $z$ by analytic continuation (Theorem 1(2)). The form (2.3)
follows from (1.1) and the invariance $E(\gamma\tau,w)=E(\tau,w)$, which is (2.4) combined with the unimodularity
argument applied to $\rho^w|m+n\tau|^{-2w}$. $\square$

**Corollary 2.1 (anomaly is not a coboundary of a holomorphic factor).** If one writes
$\zeta(z;\tau)=\rho^{z/2}\Xi(z;\tau)$, then $\Xi$ is invariant and $\rho^{z/2}$ carries the whole transformation
law; at $z=0$ the weight is $0$ and $\zeta(0;\tau)\equiv-1$ is invariant, consistent with (2.1).

---

## Theorem 3 (the zeta determinant, its weight, and the general order $s$)

**Lemma 3.1.** For all $\tau\in\mathbb H$,
$$
Z_\tau'(0)=-2\ln(2\pi)-4\ln|\eta(\tau)|.
\tag{3.1}
$$
**Proof.** Insert (1.7) with $w\to0$ into
$Z_\tau(w)=2\zeta_R(2w)\rho^{-w}E(\tau,w)$ and use
$\Lambda(2w)=\pi^{-w}\Gamma(w)\zeta_R(2w)$, $\Lambda(2w-1)=\pi^{-(2w-1)/2}\Gamma(w-\tfrac12)\zeta_R(2w-1)$:
$$
Z_\tau(w)=2\zeta_R(2w)
 +\frac{2\sqrt\pi\,\rho^{1-2w}\,\Gamma(w-\frac12)}{\Gamma(w)}\zeta_R(2w-1)
 +\frac{8\pi^{w}\rho^{\frac12-w}}{\Gamma(w)}\sum_{n\ge1}n^{w-\frac12}\sigma_{1-2w}(n)K_{w-\frac12}(2\pi n\rho)\cos(2\pi n\sigma).
\tag{3.2}
$$
The $n$-series converges locally uniformly in $w$ (exponentially, by **I9**), hence may be differentiated termwise at
$w=0$, where $1/\Gamma(w)=w+O(w^2)$ and $K_{1/2}(2\pi n\rho)=\tfrac{1}{2\sqrt{n\rho}}e^{-2\pi n\rho}$. Using **I5**:
$$
\frac{d}{dw}\Big|_{w=0}Z_\tau(w)
 =\underbrace{4\zeta_R'(0)}_{-2\ln(2\pi)}
 +\underbrace{2\sqrt\pi\,\rho\,\Gamma(-\tfrac12)\zeta_R(-1)}_{\pi\rho/3}
 +\underbrace{4\sum_{n\ge1}\frac{\sigma_1(n)}{n}e^{-2\pi n\rho}\cos(2\pi n\sigma)}_{=:4S(\tau)} .
\tag{3.3}
$$
On the other hand the product formula for $\eta$ (**I8**) gives
$\ln\eta(\tau)=\frac{\pi i\tau}{12}-\sum_{n\ge1}\frac{\sigma_1(n)}{n}q^n$ with $q=e^{2\pi i\tau}$ (expand
$\sum_m\ln(1-q^m)=-\sum_{m,k}q^{mk}/k$ and use $\sum_{d\mid n}1/d\cdot\frac1{n/d}=\sigma_1(n)/n$), so
$$
\ln|\eta(\tau)|=-\frac{\pi\rho}{12}-S(\tau)\quad\Longrightarrow\quad
-4\ln|\eta(\tau)|=\frac{\pi\rho}{3}+4S(\tau).
$$
Inserting this into (3.3) yields (3.1). $\square$

**Theorem 3.** Let $\zeta(\cdot;\tau)$ be the zeta function (0.1) of $A_\tau=(-\Delta_\tau)^{1/2}$.
1. (Determinant.)
   $$
   \zeta'(0;\tau)=-\ln\!\big(\rho\,|\eta(\tau)|^2\big),\qquad
   \boxed{\ \det_{1/2}(\tau):=\exp\!\big(-\zeta'(0;\tau)\big)=\rho\,|\eta(\tau)|^2\ }
   \tag{3.4}
   $$
2. (Weight $-1$ law.)
   $$
   \det_{1/2}(\gamma\tau)=|c\tau+d|^{-1}\det_{1/2}(\tau),\qquad \gamma\in\mathrm{SL}_2(\mathbb Z),
   \tag{3.5}
   $$
   and $\det_{1/2}(\tau)=\rho^{1/2}\,\Phi(\tau)$ with $\Phi(\tau):=\rho^{1/2}|\eta(\tau)|^2$
   exactly $\mathrm{SL}_2(\mathbb Z)$-invariant. In particular $\det_{1/2}$ is *not* holomorphic.
3. (General order $s\in(0,1)$.) For the order-$s$ operator $B_s:=(-\Delta_\tau)^{s}=A_\tau^{2s}$
   (eigenvalues $\lambda_{m,n}^{s}=\mu_{m,n}^{2s}$) one has
   $\zeta_s(z;\tau):=\sum'\lambda_{m,n}^{-sz}=\zeta(2sz;\tau)$, $\zeta_s(0;\tau)=-1$, and
   $$
   \det_{s}(\tau)=\big(\rho\,|\eta(\tau)|^2\big)^{2s},\qquad
   \det_s(\gamma\tau)=|c\tau+d|^{-2s}\det_s(\tau),
   \tag{3.6}
   $$
   the weight being $-2s$. At $s=1$ this is Ray–Singer's $\det'(-\Delta_\tau)=\rho^2|\eta(\tau)|^4$ (**I12**);
   at $s=\frac12$ the weight is the odd integer $-1$.

**Proof.** From $\zeta(z;\tau)=(\rho/2\pi)^zZ_\tau(z/2)$,
$\zeta'(0;\tau)=\ln(\rho/2\pi)Z_\tau(0)+\tfrac12Z_\tau'(0)=-\ln(\rho/2\pi)-\ln(2\pi)-2\ln|\eta(\tau)|$ by Lemma 3.1
and $Z_\tau(0)=-1$; the logarithms combine to $-\ln\rho-2\ln|\eta|$, which is (3.4).
For (3.5): by **I8**, $|\eta(\gamma\tau)|=|c\tau+d|^{1/2}|\eta(\tau)|$ and
$\rho(\gamma\tau)=\rho|c\tau+d|^{-2}$, hence
$\det_{1/2}(\gamma\tau)=\rho|c\tau+d|^{-2}\cdot|c\tau+d||\eta|^2=|c\tau+d|^{-1}\det_{1/2}(\tau)$, and
$\rho(\gamma\tau)^{1/2}|\eta(\gamma\tau)|^2=\rho^{1/2}|\eta|^2$.
Non-holomorphy: $\partial_{\bar\tau}\rho=-i/2\ne0$ while $|\eta|^2>0$ is real-analytic, so
$\partial_{\bar\tau}\det_{1/2}\ne0$; see also Theorem 4(2).
Finally (3.6): the eigenvalues of $B_s=(-\Delta_\tau)^s$ are $\lambda_{m,n}^{s}=\mu_{m,n}^{2s}$, hence
$\zeta_s(z;\tau)=\sum'\lambda_{m,n}^{-sz}=\sum'\mu_{m,n}^{-2sz}=\zeta(2sz;\tau)$; therefore
$\zeta_s'(0;\tau)=2s\,\zeta'(0;\tau)$ and $\det_s=\exp(-\zeta_s'(0;\tau))=\exp(-2s\,\zeta'(0;\tau))$
$=(\rho|\eta|^2)^{2s}$, and
$\det_s(\gamma\tau)=\big(\rho(\gamma\tau)|\eta(\gamma\tau)|^2\big)^{2s}
=\big(\rho|c\tau+d|^{-2}\cdot|c\tau+d||\eta|^2\big)^{2s}=|c\tau+d|^{-2s}\det_s(\tau)$. $\square$

**Corollary 3.2 (explicit $S$ and $T$ laws of the determinant).**
$\det_{1/2}(\tau+1)=\det_{1/2}(\tau)$ and $\det_{1/2}(-1/\tau)=|\tau|^{-1}\det_{1/2}(\tau)$.

**Corollary 3.3 (Kronecker's first limit formula; independent check).** With
$E_{\rm all}(\tau,w):=\sum_{\mathbb Z^2\setminus\{0\}}\rho^w|m+n\tau|^{-2w}=2\zeta_R(2w)E(\tau,w)$,
$E_{\rm all}(\tau,w)=\frac{\pi}{w-1}+2\pi\big(\gamma-\ln2-\ln(\sqrt\rho|\eta(\tau)|^2)\big)+O(w-1)$.
Conversely, using this classical formula (**I7**) instead of (3.2) reproduces (3.1), hence (3.4). Both are checked
numerically (`verify.py`, C11, C12).

---

## Theorem 4 (obstruction: the anomaly cannot be made holomorphic)

**Theorem 4.** Let $f$ be holomorphic on $\mathbb H$.
1. If $f(\gamma\tau)=(c\tau+d)^{-1}f(\tau)$ for all $\gamma\in\mathrm{SL}_2(\mathbb Z)$, then $f\equiv0$.
   (More generally, for odd $k\in\mathbb Z$ there is no nonzero holomorphic weight-$k$ form with trivial multiplier.)
2. If $f(\gamma\tau)=|c\tau+d|^{-1}f(\tau)$ for all $\gamma\in\mathrm{SL}_2(\mathbb Z)$ (the law (3.5) actually
   satisfied by $\det_{1/2}$), then $f\equiv0$.
3. Consequently $\det_{1/2}=\rho|\eta|^2$ is not holomorphic, and it admits **no** factorisation
   $\det_{1/2}=h\cdot G$ with $h$ holomorphic and $G$ a nowhere-vanishing $\mathrm{SL}_2(\mathbb Z)$-invariant
   function.
4. (Canonical form of the anomaly.) A positive $C^\infty$ function $g$ on $\mathbb H$ satisfies
   $g(\gamma\tau)=|c\tau+d|^{-1}g(\tau)$ for all $\gamma$ iff $g=\rho^{1/2}\cdot(\text{invariant})$; thus the
   factor $\rho^{1/2}$ in Theorem 3(2) is canonical (up to invariants).
5. (Parity.) For the order-$s$ operator the weight in (3.6) is $-2s$. Among $s\in(0,1)$ this is an odd integer
   exactly at $s=\frac12$, where the obstruction 1. (equivalently the trivial-multiplier parity **I11**) bites.
   At $s=1$ the weight is $-2$ and no parity obstruction exists, yet $\det'(-\Delta_\tau)=\rho^2|\eta|^4$ is still
   non-holomorphic, so also there holomorphic modularity fails.

**Proof.**
1. Apply the law to $\gamma=-I=\begin{pmatrix}-1&0\\0&-1\end{pmatrix}$, which acts trivially on $\mathbb H$:
   $f(\tau)=(-1)^{-1}f(\tau)=-f(\tau)$, so $f\equiv0$.
2. It suffices to use $S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$:
   $f(-1/\tau)=|\tau|^{-1}f(\tau)$. If $f\not\equiv0$ then $f(-1/\tau)\ne0$ on $\{f\ne0\}$, and on the nonempty open
   set $\{f\ne0\}$ the identity $|\tau|=f(\tau)/f(-1/\tau)$ writes the positive real non-constant function $|\tau|$
   as a quotient of two holomorphic functions. A meromorphic function that is real on a nonempty open set is
   constant, contradiction. (Equivalently, $\partial_{\bar\tau}|\tau|=\tau/(2|\tau|)\ne0$, while
   $\partial_{\bar\tau}\big(f(\tau)/f(-1/\tau)\big)=0$.)
3. If $\det_{1/2}=hG$ with $h$ holomorphic and $G$ invariant, then (3.5) gives
   $h(\gamma\tau)=\det_{1/2}(\gamma\tau)/G(\gamma\tau)=|c\tau+d|^{-1}h(\tau)$, so $h\equiv0$ by 2., contradicting
   $\det_{1/2}>0$. Taking $G\equiv1$ gives non-holomorphy.
4. $(\Rightarrow)$ $g/\rho^{1/2}$ is invariant because $\rho^{1/2}(\gamma\tau)=|c\tau+d|^{-1}\rho^{1/2}$;
   $(\Leftarrow)$ immediate.
5. $\det_s$ has weight $-2s$ by (3.6) (equivalently $\zeta_s(z;\cdot)$ has weight $-2sz$). The final claim is
   Ray–Singer's formula (**I12**) together with 3.
   $\square$

**Remark 4.1.** Statements 1 and 2 show two independent mechanisms: the *centre* $\{\pm I\}$ kills odd integer
weights, and even the weaker *modulus* law (which is consistent under composition, since
$|c_1(\gamma_2\tau)+d_1|\,|c_2\tau+d_2|=|c'\tau+d'|$) has no nonzero holomorphic solution. What survives is exactly
the non-holomorphic factor $\rho^{1/2}$, i.e. the anomaly is not a convention.

---

## Theorem 5 (the exact fractional heat trace)

For $a>0$ let $K(a;\tau):=\sum_{(m,n)\ne(0,0)}e^{-a\mu_{m,n}}=\operatorname{Tr}\big(e^{-aA_\tau}\big)$
(the trace over the non-constant modes).

**Theorem 5.** For every $a>0$ and $\tau\in\mathbb H$, with $\rho=\operatorname{Im}\tau$,
$$
\boxed{\ K(a;\tau)+1=\frac{\rho}{2\pi a^2}\sum_{(m,n)\in\mathbb Z^2}
        \Big(1+\frac{|m+n\tau|^2}{a^2}\Big)^{-3/2}\ }
\tag{5.1}
$$
(the sum converges absolutely, its terms being $O(a^3|m+n\tau|^{-3})$). Consequences:

1. (Exact small-$a$ expansion.) For $a>0$,
   $$
   K(a;\tau)=\frac{\rho}{2\pi a^2}-1+\frac{\rho}{2\pi}Z_\tau\!\big(\tfrac32\big)a+E(a;\tau),
   \qquad
   |E(a;\tau)|\le\frac{3\rho}{4\pi}\,Z_\tau\!\big(\tfrac52\big)a^3 .
   \tag{5.2}
   $$
   The constant term equals $\zeta(0;\tau)=-1$; the exhibited powers are $a^{-2}$ then $a^{+1},a^{+3},\dots$;
   in particular the would-be coefficients of $a^{-1}$ and of the nonzero-mode contribution at $a^0$ vanish
   identically.
2. (Exact modular/time law.) For $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$,
   $$
   K(a;\gamma\tau)=K\big(a\,|c\tau+d|\,;\,\tau\big),
   \tag{5.3}
   $$
   i.e. the conformal factor $\lambda=|c\tau+d|$ rescales the *fractional time* $a$ by $\lambda$ (order $1$),
   whereas for the classical heat flow (order $2$) the time is rescaled by $\lambda^2$.
3. $K(a;\tau)>0$, $a\mapsto K(a;\tau)$ is strictly decreasing, $K(a;\tau)\to0$ as $a\to\infty$, and for $\tau$ in
   the standard fundamental domain with $|\tau|>1$, $K(a;\tau)\sim2e^{-2\pi a/\rho}$ (spectral gap
   $\mu_1=2\pi/\rho$, multiplicity $2$).

**Proof.** By subordination (**I10**), for every eigenvalue $\mu\ge0$,
$e^{-a\sqrt{\mu}}=\frac{a}{2\sqrt\pi}\int_0^\infty s^{-3/2}e^{-a^2/(4s)}e^{-s\mu}ds$.
Since $\mu_{m,n}^2=\lambda_{m,n}=4\pi^2|m+n\tau|^2/\rho^2$, summing over $(m,n)\ne(0,0)$ and exchanging sum and
integral by Tonelli (all summands are nonnegative; the resulting iterated integral equals
$K(a;\tau)=\sum'e^{-a\mu_{m,n}}<\infty$, since $\#\{\mu\le R\}=O(R^2)$ and the summands decay exponentially)
gives
$$
K(a;\tau)=\frac{a}{2\sqrt\pi}\int_0^\infty s^{-3/2}e^{-a^2/(4s)}
   \Big(\Theta_\tau\!\Big(\frac{4\pi^2s}{\rho^2}\Big)-1\Big)ds .
\tag{5.4}
$$
Using $1=\frac{a}{2\sqrt\pi}\int_0^\infty s^{-3/2}e^{-a^2/(4s)}ds$ and the substitution $u=a^2/(4s)$
($s=a^2/(4u)$, $ds=-\frac{a^2}{4u^2}du$; then
$\frac{a}{2\sqrt\pi}s^{-3/2}ds=\frac{1}{\sqrt\pi}u^{-1/2}du$) we get
$$
K(a;\tau)+1=\frac{1}{\sqrt\pi}\int_0^\infty u^{-1/2}e^{-u}\,
   \Theta_\tau\!\Big(\frac{\pi^2a^2}{\rho^2u}\Big)\,du .
\tag{5.5}
$$
Now apply the theta modular relation (1.4) with $t=\pi^2a^2/(\rho^2u)$, i.e.
$\Theta_\tau(t)=\frac{\pi}{\rho t}\Theta_\tau(\frac{\pi^2}{\rho^2t})
=\frac{\rho u}{\pi a^2}\,\Theta_\tau(\frac{u}{a^2})$:
$$
K(a;\tau)+1=\frac{\rho}{\pi^{3/2}a^2}\int_0^\infty u^{1/2}e^{-u}\sum_{(m,n)\in\mathbb Z^2}e^{-|m+n\tau|^2u/a^2}du
 =\frac{\rho}{\pi^{3/2}a^2}\,\Gamma\!\big(\tfrac32\big)
   \sum_{(m,n)\in\mathbb Z^2}\Big(1+\frac{|m+n\tau|^2}{a^2}\Big)^{-3/2},
$$
by Tonelli and $\int_0^\infty u^{1/2}e^{-cu}du=\Gamma(3/2)c^{-3/2}$ with $c=1+|m+n\tau|^2/a^2$.
Since $\Gamma(3/2)=\sqrt\pi/2$, this is (5.1).

1. The term $(m,n)=(0,0)$ of (5.1) equals $1$. Using
$\big(1+|m+n\tau|^2/a^2\big)^{-3/2}=a^3\big(a^2+|m+n\tau|^2\big)^{-3/2}$ for the remaining terms,
$$
K(a;\tau)=\frac{\rho}{2\pi a^2}-1+\frac{\rho a}{2\pi}\sum_{(m,n)\ne0}\big(a^2+|m+n\tau|^2\big)^{-3/2}.
\tag{5.2a}
$$
Now $|(1+x)^{-3/2}-1|\le\frac32x$ for $x\ge0$ applied with $x=a^2/|m+n\tau|^2$ gives
$$
\Big|\sum_{(m,n)\ne(0,0)}\big(a^2+|m+n\tau|^2\big)^{-3/2}-Z_\tau(\tfrac32)\Big|
 \le\frac32a^2\sum_{(m,n)\ne(0,0)}|m+n\tau|^{-5}=\frac32a^2Z_\tau(\tfrac52),
$$
which is (5.2) (both $Z_\tau(\frac32)$ and $Z_\tau(\frac52)$ converge absolutely).
The power pattern follows from the exact identity: writing the summand as
$a^{-2}\big(1+\frac{|m+n\tau|^2}{a^2}\big)^{-3/2}$, the $(0,0)$ term contributes exactly
$\frac{\rho}{2\pi a^2}$, and the nonzero terms contribute $\frac{\rho a}{2\pi}\sum'(a^2+|m+n\tau|^2)^{-3/2}$,
whose expansion in powers of $a^2$ produces $a^{1},a^{3},a^{5},\dots$ only; there is no $a^{-1}$ term and the
only $a^0$ term is the constant $-1$.
2. Immediate from (5.1) (or from the eigenvalue scaling): for $\gamma$ fixed, the multiset
$\{\mu_{m,n}(\gamma\tau)\}$ equals $\{|c\tau+d|\,\mu_{m',n'}(\tau)\}$ by (2.4).
3. Every term $e^{-a\mu}>0$ and is strictly decreasing in $a$; for $a\ge1$, $K(a)\le\sum'e^{-\mu_{m,n}}<\infty$
because $\sum'\mu^{-z}$ converges for $\operatorname{Re}z>2$, so $K(a)\to0$ as $a\to\infty$ by dominated
convergence. For the gap: if $|\sigma|\le\frac12$ and $|\tau|\ge1$ then
$|m+n\tau|^2=m^2+2mn\sigma+n^2|\tau|^2\ge m^2-|mn|+n^2\ge1$ with equality iff $(m,n)=\pm(1,0)$. Hence
$\mu_1=2\pi/\rho$ with multiplicity $2$ and $K(a)=2e^{-2\pi a/\rho}(1+O(e^{-\delta a}))$. $\square$

**Corollary 5.1 (consistency with Theorem 1).** Since $K(a;\tau)=\sum'e^{-a\mu}$ with $\mu^{-z}$ summable for
$\operatorname{Re}z>2$, $K(a)=\frac{1}{2\pi i}\int_{\operatorname{Re}z=c}\Gamma(z)\zeta(z;\tau)a^{-z}dz$
($c>2$); the pole of $\zeta$ at $z=2$ with residue $\rho/(2\pi)$ produces $\Gamma(2)\frac{\rho}{2\pi}a^{-2}$,
the leading term of (5.2), and $\zeta(0)=-1$ is the constant term of (5.2), as it must.

**Corollary 5.2 (the two limits of (5.1)).** As $a\downarrow0$ the leading term of (5.1) is the Weyl term
$\frac{\rho}{2\pi a^2}$ of (5.2). As $a\to\infty$, (5.1) gives
$\frac{\rho}{2\pi a^2}\sum_{\mathbb Z^2}(1+|m+n\tau|^2/a^2)^{-3/2}=1+K(a;\tau)\to1$; the same number is the limit of
the corresponding Riemann sum,
$\frac{\rho}{2\pi a^2}\cdot\frac1\rho\int_{\mathbb R^2}(1+|x|^2/a^2)^{-3/2}dx
=\int_0^\infty\frac{r\,dr}{(1+r^2)^{3/2}}=1$,
so the exact identity interpolates consistently between both limits.

---

## What is established, and what is not

**Established** (all proved above; numerics in `verify_output.txt`):
Theorem 1 (Eisenstein form, continuation, functional equation, values, cusp expansion);
Theorem 2 (exact $\mathrm{SL}_2(\mathbb Z)$ law with anomaly, $S$ and $T$ cases, canonical factorisation);
Theorem 3 (determinant $\rho|\eta(\tau)|^2$, weight $-1$ law, general order $s$ with weight $-2s$, Ray–Singer
consistency);
Theorem 4 (three no-go statements on holomorphic realisations, canonical form of the anomaly, parity selection of
$s=\frac12$);
Theorem 5 (exact heat trace identity, exact small-$a$ expansion with remainder bound, exact time-rescaling law,
positivity/monotonicity/gap).

**Not claimed / open here.**
* No literature-priority claim is made.
* Holomorphic modular forms are only discussed with trivial multiplier; half-integral weights (metaplectic
  multipliers) are not analysed.
* Theorems 1–4 treat the one-parameter family of flat tori $\mathbb C/(\mathbb Z+\tau\mathbb Z)$, which is all flat
  tori up to isometry and rotation, but no higher-dimensional flat tori, higher-genus surfaces or non-flat metrics.
* Theorem 5 is a statement about $A_\tau=(-\Delta_\tau)^{1/2}$; the analogous exact formula for general order
  $s\ne\frac12$ is not derived here (only the scaling $\zeta_s(z)=\zeta(2sz)$ of Theorem 3(3) is).
* The Fourier expansion (1.7) of $E$ and Kronecker's formula are used as imported classical facts; both are
  verified numerically (`verify.py` C4, C8, C12) rather than re-proved.

## Novelty ledger (what is derived here, what is imported)

*Imported* (list above, with references in `sources.md`): the Fourier theorem on flat tori, Poisson summation,
the symbol of the integral fractional Laplacian on $\mathbb R^2$, the Mellin representation of the Epstein zeta
function, the classical special values of $\zeta_R$, the Fourier expansion (1.7) of the real-analytic Eisenstein
series, Kronecker's first limit formula, the product formula and modular law of $\eta$, $K_{1/2}(z)$, the
subordination identity, the odd-weight parity argument, and Ray–Singer's torus determinant (used as a check only).

*Derived here* (not consequences of a single imported formula without work, and stated here for the operator in
question):
1. the exact identity $\zeta(z;\tau)=2(2\pi)^{-z}\zeta_R(z)\rho^{z/2}E(\tau,z/2)$ together with the analytic
   continuation (1.5), the functional equation (1.2), the values $\zeta(0)=-1$, $\zeta(-2k)=0$ and
   $\operatorname{Res}_{z=2}\zeta=\rho/(2\pi)$ (Theorem 1);
2. the exact modular covariance (2.1) with the anomaly $|c\tau+d|^{-z}$ and the canonical factorization
   $\zeta=\rho^{z/2}\Xi$, $\Xi$ invariant (Theorem 2);
3. the determinant identity $\det_{1/2}(\tau)=\rho|\eta(\tau)|^2$ with weight $-1$, its general-order form
   $\det_s=(\rho|\eta|^2)^{2s}$ of weight $-2s$, and the derivation of the Epstein value
   $Z_\tau'(0)=-2\ln(2\pi)-4\ln|\eta(\tau)|$ from (1.7)+(1.8) (Theorem 3, Lemma 3.1);
4. the three no-go statements of Theorem 4 — in particular statement 2 (no nonzero holomorphic $f$ obeys the
   *modulus* law $f(\gamma\tau)=|c\tau+d|^{-1}f(\tau)$), statement 3 (no holomorphic $\times$ invariant
   factorization of $\det_{1/2}$) and statement 5 (the weight $-2s$ is odd precisely at $s=\frac12$);
5. the exact fractional heat trace identity (5.1) with exponent $-3/2$, its exact small-$a$ expansion (5.2) with
   the remainder bound, the exact time-rescaling law (5.3) and the exponent pattern $\{-2,1,3,5,\dots\}$
   (Theorem 5).

No statement here is taken from, or reproves, an archived result of `.ultramath/smy3j7b6h/` or
`results/fractional_pde_findings.tex`.

## Numerical verification summary (see `verify.py`, `verify_output.txt`)

| check | what it certifies | measured error |
|---|---|---|
| C0 | symbol of the integral $(-\Delta)^{1/2}$ on $\mathbb R^2$ equals $|\xi|$ | exact to 40 digits |
| C1 | Poisson summation (1.4) | $1.4\cdot10^{-40}$ |
| C2 | theta formula (1.5) vs direct lattice sum | $1.0\cdot10^{-9}$ (truncation) |
| C3 | $Z_\tau(0)=-1$ and $\operatorname{Res}_{w=1}Z_\tau=\pi/\rho$ | $2.7\cdot10^{-16}$, $10^{-12}$ |
| C4 | $\zeta=2(2\pi)^{-z}\zeta_R(z)\rho^{z/2}E(\tau,z/2)$, $E$ from (1.7) | $1.9\cdot10^{-29}$ |
| C5 | functional equation (1.2), 5 values of $z$ | $4.1\cdot10^{-41}$ |
| C6 | $\zeta(0)=-1$, $\zeta(-2)=\zeta(-4)=0$, $\operatorname{Res}_{z=2}\zeta=\rho/(2\pi)$ | $5\cdot10^{-18}$, $2.5\cdot10^{-11}$ |
| C7 | modular law (2.1), 5 elements $\gamma$, 3 values of $z$ | $3.4\cdot10^{-41}$ |
| C8 | cusp expansion (1.3) at $\rho=3$ | $2.2\cdot10^{-9}$ ($e^{-2\pi\rho}=6.5\cdot10^{-9}$) |
| C9 | $\ln|\eta|=-\pi\rho/12-\sum\frac{\sigma_1(n)}n\operatorname{Re}q^n$ | $5.7\cdot10^{-42}$ |
| C10 | $\zeta'(0;\tau)=-\ln(\rho|\eta(\tau)|^2)$ | $10^{-25}$ (26 digits) |
| C11 | $Z_\tau'(0)=-2\ln(2\pi)-4\ln|\eta(\tau)|$ (3.1) | exact to 40 digits |
| C12 | Kronecker's first limit formula | $4.8\cdot10^{-9}$ |
| C13 | law (3.5) and invariance of $\Phi=\rho^{1/2}|\eta|^2$ | $7\cdot10^{-41}$ |
| C14 | Ray–Singer $\det'(-\Delta)=\rho^2|\eta|^4$ (consistency) | $10^{-25}$ |
| C15a | $\det_{1/2}$ is not holomorphic | directional quotients differ by $0.19$ |
| C15b | the anomaly is the modulus, not $(c\tau+d)^{-1}$ | ratio $=0.5470937610302972$ |
| C16 | subordination identity | $2.3\cdot10^{-41}$ |
| C17 | subordination representation (5.4) vs direct trace | $2.3\cdot10^{-18}$ |
| C18 | closed form (5.1) (hybrid tail subtraction, $R=400,1200$) | $9.8\cdot10^{-9}$, $3.7\cdot10^{-10}$ ($R^{-3}$) |
| C19 | small-$a$ expansion (5.2) | relative deviation $1.8\cdot10^{-3},4.6\cdot10^{-4},1.2\cdot10^{-4}$ ($a^2$ law) |
| C20 | remainder bound of (5.2) | $|E|=1.5365\cdot10^{-5}\le1.5374\cdot10^{-5}$ |
| C21 | heat-trace law (5.3) | $3.6\cdot10^{-40}$ |
| C22 | $K(a)>0$ and strictly decreasing | $0.335,0.0159,6.7\cdot10^{-5},1.9\cdot10^{-9}$ |
| C23 | order $s$: $\zeta_s(z)=\sum'\lambda^{-sz}=\zeta(2sz;\tau)$; $\zeta_s'(0)=2s\zeta'(0)$, $\det_s=(\rho|\eta|^2)^{2s}$ | $2.5\cdot10^{-7}$ (truncation), $4.4\cdot10^{-25}$ |

Test values: $\tau=0.37+1.21i$ for every check except C8 (cusp expansion, $\tau=0.3+3i$) and C7/C13/C21, which
also use the images $\gamma\tau$ ($5$ elements $\gamma\in\mathrm{SL}_2(\mathbb Z)$); precision `mpmath.mp.dps=40`;
all series truncations are fixed monotone windows; `numpy` float64 is used only for the lattice sums in C18-C20.
