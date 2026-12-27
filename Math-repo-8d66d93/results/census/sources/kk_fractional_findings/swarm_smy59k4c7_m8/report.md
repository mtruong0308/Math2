# Caputo time-fractional Kaluza--Klein tower: exact two-ended asymptotics, convergence threshold, and survival-probability loss

**Member:** m8 (swarm `smy59k4c7`, direction `d8`).
**Status:** complete, self-contained analytic proof with explicit constants and deterministic numerical verification (`verify.py`, output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result in one page

We study the quantum mechanics of a Kaluza--Klein (KK) tower on an internal circle with the ordinary (not fractional) KK Hamiltonian
$$
H_{\gamma}:=\omega_0 N_\gamma,\qquad (N_\gamma\psi)_n=|n|^{\gamma}\psi_n
\quad\text{on }\ell^2(\mathbb Z),\qquad \omega_0>0,\quad \gamma>0,
\tag{0.1}
$$
and replace the time derivative in the Schr\"odinger equation by the Caputo fractional derivative ${}^{C}D_{0+}^{\alpha}$ of order $0<\alpha<1$ (the time-fractional Schr\"odinger model archived in Part I of the fractional-QM volume). After the dimensionless rescaling
$$
x:=c_\alpha t^\alpha,\qquad c_\alpha:=\frac{\tau^{1-\alpha}\omega_0}{\hbar}>0,
$$
the mode associated with the KK level $n\in\mathbb Z$ evolves by the Mittag--Leffler function
$$
\psi_n(t)=E_{\alpha}(-i x |n|^{\gamma})\,\psi_n(0).
\tag{0.2}
$$
The object of the report is the internal KK spectral trace
$$
A_{\alpha,\gamma}(x):=\sum_{n\in\mathbb Z}E_{\alpha}\!\left(-i x |n|^{\gamma}\right),
\qquad x>0 .
\tag{0.3}
$$
The main results are the following.

**Theorem A (sharp tower-index threshold -- convergence of the KK trace).** Let $0<\alpha<1$ and $\gamma>0$.
1. The series (0.3) converges absolutely for every $x>0$ if and only if $\gamma>1$.
2. If $0<\gamma\le1$, the symmetric partial sums $A_{\alpha,\gamma}^{(N)}(x):=1+2\sum_{n=1}^{N}E_{\alpha}(-i x n^{\gamma})$ satisfy, for every fixed $x>0$,
   $$
   A_{\alpha,\gamma}^{(N)}(x)
   =1-\frac{2i}{x\,\Gamma(1-\alpha)}\,H_N^{(\gamma)}+o\!\left(H_N^{(\gamma)}\right),
   \qquad H_N^{(\gamma)}:=\sum_{n=1}^{N}n^{-\gamma},
   \tag{0.4}
   $$
   so $|A_{\alpha,\gamma}^{(N)}(x)|\sim \dfrac{2}{x\Gamma(1-\alpha)}\dfrac{N^{1-\gamma}}{1-\gamma}$ for $0<\gamma<1$ and $|A_{\alpha,\gamma}^{(N)}(x)|\sim \dfrac{2}{x\Gamma(1-\alpha)}\log N$ for $\gamma=1$.
3. For the ordinary KK circle one has $\gamma=2$, which lies in the convergent regime. If the internal operator is the spectral fractional Laplacian $(-\Delta_\theta)^r$ on the circle (eigenvalues $|n|^{2r}$), then $\gamma=2r$ and the trace converges absolutely for every $x>0$ if and only if
   $$
   r>\tfrac12.
   $$
   At $r=\tfrac12$ the symmetric partial sums diverge logarithmically.

**Theorem B (small-$x$ master expansion).** Let $0<\alpha<1$ and $\gamma>1$. For every integer $N\ge1$, as $x\downarrow0$,
$$
A_{\alpha,\gamma}(x)
=
C_{\alpha,\gamma}\,x^{-1/\gamma}
+
2\sum_{n=1}^{N}R_{\alpha,\gamma,n}\,x^{n}
+
O_{\alpha,\gamma,N}\!\left(x^{N+1/2}\right),
\tag{0.5}
$$
where
$$
C_{\alpha,\gamma}
:=\frac{2\pi\,e^{-i\pi/(2\gamma)}}{\gamma\,\sin(\pi/\gamma)\,\Gamma(1-\alpha/\gamma)},
\qquad
R_{\alpha,\gamma,n}
:=\frac{(-i)^{n}\,\zeta(-n\gamma)}{\Gamma(1+\alpha n)}.
\tag{0.6}
$$
In the standard KK case $\gamma=2$, all coefficients $R_{\alpha,2,n}$ vanish because $\zeta(-2n)=0$ for every $n\ge1$. Hence
$$
\boxed{\;
A_{\alpha,2}(x)=\frac{\pi\,e^{-i\pi/4}}{\Gamma(1-\alpha/2)}\,x^{-1/2}
+O_{\alpha,M}\!\left(x^{M+1/2}\right)
\quad\text{for every }M\ge1,
\;}
\tag{0.7}
$$
i.e. the approach to the small-time singularity is **superalgebraic** (faster than every power of $x$). In particular
$$
A_{\alpha,2}(x)\sim \frac{\pi\,e^{-i\pi/4}}{\Gamma(1-\alpha/2)}\,x^{-1/2},
\qquad
|A_{\alpha,2}(x)|\sim \frac{\pi}{\sqrt2\,\Gamma(1-\alpha/2)}\,x^{-1/2},
\qquad x\downarrow0,
\tag{0.8}
$$
with exact phase $-i\pi/4$.

**Theorem C (large-$x$ expansion and zero-mode dominance).** Let $0<\alpha<1$ and $\gamma>1$. For every integer $N\ge1$, as $x\to\infty$,
$$
A_{\alpha,\gamma}(x)
=
1
-
2\sum_{n=1}^{N}\frac{i^{n}\,\zeta(n\gamma)}{\Gamma(1-\alpha n)}\,x^{-n}
+
O_{\alpha,\gamma,N}\!\left(x^{-N-1/2}\right),
\tag{0.9}
$$
where a summand is omitted whenever $1-\alpha n\in\{0,-1,-2,\dots\}$ (then $1/\Gamma(1-\alpha n)=0$). In particular $A_{\alpha,\gamma}(x)\to1$ (the zero KK mode dominates) with the exact leading correction
$$
A_{\alpha,\gamma}(x)=1-\frac{2i\,\zeta(\gamma)}{\Gamma(1-\alpha)}\,x^{-1}+O(x^{-2}),
\qquad
A_{\alpha,2}(x)=1-\frac{i\pi^2}{3\,\Gamma(1-\alpha)}\,x^{-1}+O(x^{-2}).
\tag{0.10}
$$

**Theorem D (sharp state-level survival-probability loss).** Let $0<\alpha<1$, $\gamma>0$, and let $\psi=\sum_{n\in\mathbb Z}c_n\varphi_n\in\ell^2(\mathbb Z)$ in the Fourier basis of $H_\gamma$. Then
$$
\lim_{t\to\infty}\;(c_\alpha t^\alpha)^2\left(\|U_\alpha(t)\psi\|^2-|c_0|^2\right)
=
\frac{1}{\Gamma(1-\alpha)^2}\sum_{n\in\mathbb Z\setminus\{0\}}|c_n|^2\,|n|^{-2\gamma}.
\tag{0.11}
$$
Equivalently, for each nonzero KK level,
$$
\left|E_{\alpha}\!\left(-i x |n|^{\gamma}\right)\right|^2
\sim \frac{1}{\Gamma(1-\alpha)^2\,x^2\,|n|^{2\gamma}}\qquad(x\to\infty),
\tag{0.12}
$$
and for a general state the excited part of the squared norm decays as $x^{-2}=c_\alpha^{-2}t^{-2\alpha}$ with the explicit $\Gamma(1-\alpha)^{-2}$ coefficient. Since $|n|^{-2\gamma}\le1$ for $n\ne0$, the sum in (0.11) is finite for every $\psi\in\ell^2(\mathbb Z)$.

**Corollary E (critical order $\alpha=1$ and no trace for $\alpha>1$).** For $0<\alpha<1$ and $\gamma>1$, $U_\alpha(t)$ is trace class with trace $A_{\alpha,\gamma}(x)$. At $\alpha=1$, $|E_1(-iy)|=1$ for every $y$, so the series (0.3) is never absolutely convergent. For $1<\alpha\le2$ the moduli $|E_\alpha(-iy)|$ grow without bound along the imaginary axis, so no KK trace exists.

All constants above are explicit. The remainder constants $O_{\alpha,\gamma,N}(\cdot)$ depend only on $\alpha,\gamma,N$ and are obtained from the vertical-line bounds in Lemma 3 below (they are not needed in numerical form).

---

## 1. Scope, notation, and archived inputs

### 1.1 The time-fractional KK model

Let $0<\alpha<1$. For an absolutely continuous scalar function $f$ on $(0,\infty)$ we use the Caputo derivative
$$
{}^{C}D_{0+}^{\alpha}f(t)=\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha} f'(s)\,ds,
$$
and the Mittag--Leffler function
$$
E_{\alpha}(z)=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+1)},\qquad z\in\mathbb C.
\tag{1.1}
$$
We use the dimensionally consistent Caputo time-fractional Schr\"odinger equation archived in Part I of `fractional_quantum_mechanics_findings`:
$$
i\,\frac{\hbar}{\tau^{1-\alpha}}\,{}^{C}D_{0+}^{\alpha}\psi(t)=H\psi(t),\qquad 0<\alpha<1,
\tag{1.2}
$$
with initial datum $\psi(0)=\psi_0$ and self-adjoint (possibly unbounded) $H$. For every eigenvalue $\omega_0|n|^\gamma$ of $H_\gamma$, the scalar mode is (archived Part I, Proposition 2.1; see also volume III report m6)
$$
\psi_n(t)=E_{\alpha}\!\left(-i\,\frac{\tau^{1-\alpha}\omega_0}{\hbar}\,t^\alpha |n|^\gamma\right)\psi_n(0).
\tag{1.3}
$$
Set $c_\alpha:=\tau^{1-\alpha}\omega_0/\hbar$ and $x:=c_\alpha t^\alpha$, so (1.3) is $E_\alpha(-i x|n|^\gamma)\psi_n(0)$. Write $U_\alpha(t)=E_\alpha(-i x N_\gamma)$ for the diagonal operator on $\ell^2(\mathbb Z)$.

The model is the ordinary KK tower (a massless field on $S^1$ has energies proportional to $n^2$, i.e. $\gamma=2$ in (0.1)); the fractional ingredient here is the **Caputo time derivative**, not a fractional internal Laplacian. This makes the direction distinct from the spectral fractional circle/zeta-Casimir direction (`d1`) and the fractional spatial dispersion direction (`d7`).

### 1.2 Archived facts used without reproof

From the accepted archived reports (`fractional_quantum_mechanics_findings`, Part I; `fractional_quantum_mechanics_findings_ii/swarm_smy530777_m8`; `fractional_quantum_mechanics_findings_iii/swarm_smy54xc8w_m6`):

1. **Spectral solution (Part I).** For self-adjoint $H$, the solution of (1.2) is defined by the Borel functional calculus as $E_\alpha(-i c t^\alpha H)\psi_0$, $c=\tau^{1-\alpha}/\hbar$; on an eigenvector with eigenvalue $E$ it equals $E_\alpha(-i c E t^\alpha)$.
2. **Laplace representation and non-atomic probability measure (vol. II, m8, Theorem 1.1).** For $0<\alpha<1$ there is a probability measure $\nu_\alpha$ on $(0,\infty)$ with
   $$
   E_\alpha(-z)=\int_0^\infty e^{-zt}\,d\nu_\alpha(t)
   \qquad(\operatorname{Re}z\ge0),
   \tag{1.4}
   $$
   and $|E_\alpha(-iy)|<1$ for every $y>0$.
3. **Classical real-axis integral (vol. II, m8, Lemma 2.1).** For $s>0$,
   $$
   E_\alpha(-s)=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty
   e^{-r}\,\frac{s\,r^{\alpha-1}}{r^{2\alpha}+2s r^\alpha\cos(\pi\alpha)+s^2}\,dr .
   \tag{1.5}
   $$
4. **Single-mode imaginary-axis asymptotic (vol. II, m8, eq. (0.4)).**
   $$
   E_\alpha(-iy)=-\frac{i}{y\,\Gamma(1-\alpha)}+O(y^{-2})\qquad(y\to\infty,\ 0<\alpha<1),
   \tag{1.6}
   $$
   together with the growth for $1<\alpha\le2$ (vol. II, m8, Corollary 1.3):
   $$
   |E_\alpha(-iy)|\sim \frac{1}{\alpha}\exp\!\left(y^{1/\alpha}\cos\frac{\pi}{2\alpha}\right)\to\infty
   \qquad(y\to\infty,\ 1<\alpha\le2).
   \tag{1.7}
   $$
5. **KK tower context.** The map $H_\gamma$ with $\gamma=2$ is the internal KK tower of the standard circle compactification (energies $E_n\propto n^2/R^2$); the KK programmes archived under `results/kk_findings` and `results/kk_roadmap.md` discuss the classical tower. No open item of the roadmap is claimed solved here; this report supplies a controlled analytic model for the fractional-time evolution of such a tower.

We never use any claim of literature priority. The classical analytic ingredients used are Mellin inversion, Stirling's formula, the standard vertical-strip bounds for $\zeta$, the identity $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$, and the classical sectorial estimate for $E_\alpha$ (recorded as Lemma 2 below).

---

## 2. Analytic lemmas

### Lemma 1 (Mellin transform on the imaginary axis)

Let $0<\alpha<1$ and $0<\operatorname{Re}z<1$. Then
$$
M_\alpha(z):=\int_0^\infty y^{z-1}E_\alpha(-iy)\,dy
=
e^{-i\pi z/2}\,\frac{\Gamma(z)\Gamma(1-z)}{\Gamma(1-\alpha z)}
=
\frac{\pi\,e^{-i\pi z/2}}{\sin(\pi z)\,\Gamma(1-\alpha z)}.
\tag{2.1}
$$

#### Proof

**Step 1 (real argument).** Define $R_\alpha(z):=\int_0^\infty s^{z-1}E_\alpha(-s)\,ds$. We first prove
$$
R_\alpha(z)=\frac{\Gamma(z)\Gamma(1-z)}{\Gamma(1-\alpha z)},\qquad 0<\operatorname{Re}z<1.
\tag{2.2}
$$
Insert (1.5) and use absolute convergence of the double integral (the denominator is bounded below by $(1-|\cos\pi\alpha|)(s^2+r^{2\alpha})$, as in archived (2.6), and $0<\operatorname{Re}z<1$). For fixed $r>0$ put $a=r^\alpha$. The elementary integral (proved by scaling $s=au$, partial fractions at $u=-e^{\pm i\pi\alpha}$, or the standard beta integral)
$$
\int_0^\infty \frac{s^{z}}{s^2+2a s\cos(\pi\alpha)+a^2}\,ds
=
a^{z-1}\frac{\pi\sin(\pi\alpha z)}{\sin(\pi z)\sin(\pi\alpha)}
\tag{2.3}
$$
is valid for $-1<\operatorname{Re}z<1$. Hence, with $r^{\alpha-1}\cdot r^{\alpha(z-1)}=r^{\alpha z-1}$,
$$
R_\alpha(z)
=
\frac{\sin\pi\alpha}{\pi}\int_0^\infty e^{-r}r^{\alpha-1}
\cdot \frac{\pi\sin(\pi\alpha z)}{\sin(\pi z)\sin(\pi\alpha)}\,r^{\alpha(z-1)}\,dr
=
\frac{\sin(\pi\alpha z)}{\sin(\pi z)}\,\Gamma(\alpha z).
$$
Using $\Gamma(\alpha z)\Gamma(1-\alpha z)=\pi/\sin(\pi\alpha z)$ and $\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)$ gives (2.2).

**Step 2 (complex argument).** For $\operatorname{Re}a>0$ define $F_z(a):=\int_0^\infty s^{z-1}E_\alpha(-as)\,ds$. By (1.4),
$$
|E_\alpha(-as)|\le\int_0^\infty e^{-s(\operatorname{Re}a)t}\,d\nu_\alpha(t),
$$
so with $\sigma=\operatorname{Re}z\in(0,1)$ Tonelli's theorem gives
$$
\int_0^\infty s^{\sigma-1}|E_\alpha(-as)|\,ds
\le \Gamma(\sigma)(\operatorname{Re}a)^{-\sigma}\int_0^\infty t^{-\sigma}\,d\nu_\alpha(t)<\infty,
$$
because $\Gamma(\sigma)\int_0^\infty t^{-\sigma}d\nu_\alpha(t)=R_\alpha(\sigma)$ is finite by (2.2) and positive. Inserting (1.4) and using Tonelli/Fubini,
$$
F_z(a)=\int_0^\infty s^{z-1}\!\left(\int_0^\infty e^{-ast}d\nu_\alpha(t)\right)ds
=\Gamma(z)a^{-z}\int_0^\infty t^{-z}\,d\nu_\alpha(t)
=a^{-z}R_\alpha(z),
\tag{2.4}
$$
since $\Gamma(z)\int_0^\infty t^{-z}d\nu_\alpha(t)=R_\alpha(z)$ by analytic continuation in $z$ (both sides holomorphic in the strip, equal for real $z$). Here $a^{-z}$ uses the principal branch, $\arg a\in(-\pi/2,\pi/2)$.

Now let $a\to i$ through the closed right half-plane. We need the following classical bound (its $N=1$ case is enough).

**Lemma 2 (sectorial estimate).** Let $0<\alpha<1$ and $\delta>0$. There is $C_{\alpha,\delta}<\infty$ such that
$$
|E_\alpha(w)|\le \frac{C_{\alpha,\delta}}{1+|w|}
\qquad\text{for }|w|\ge1,\quad \pi\alpha/2+\delta\le|\arg w|\le\pi .
\tag{2.5}
$$
This is the standard first-order Mittag--Leffler asymptotic $E_\alpha(w)=-w^{-1}/\Gamma(1-\alpha)+O(|w|^{-2})$ on sectors $|\arg w|\ge\pi\alpha/2+\delta$; it follows by deforming the Hankel contour representation of $E_\alpha$ (Gorenflo--Kilbas--Mainardi--Rogosin; we use only this $N=1$ bound).

For $a$ in a fixed compact neighbourhood of $i$ with $\operatorname{Re}a\ge0$ and $s>0$, the number $w=-as$ satisfies $|\arg w|=|\arg(-a)|\ge\pi/2$ (because $\operatorname{Re}a\ge0$), while $\pi\alpha/2+\delta<\pi/2$ for $\delta<(\pi/2-\pi\alpha/2)$. Hence (2.5) gives the uniform majorant
$$
|E_\alpha(-as)|\le \frac{C}{1+s\,|a|}\le \frac{C'}{1+s}\qquad(s>0),
$$
and also $|E_\alpha(-as)|\le1$ by (1.4). Dominated convergence therefore yields
$$
F_z(i)=\lim_{\substack{a\to i\\ \operatorname{Re}a>0}}F_z(a)
=i^{-z}R_\alpha(z)=e^{-i\pi z/2}R_\alpha(z).
$$
Since $F_z(i)=\int_0^\infty s^{z-1}E_\alpha(-is)\,ds=M_\alpha(z)$, (2.1) follows. $\square$

### Lemma 3 (vertical growth of the Mellin kernel)

Fix $0<\sigma_1<\sigma_2<1$. There exist $C=C(\alpha,\sigma_1,\sigma_2)$ and $K\in\mathbb R$ such that
$$
|M_\alpha(\sigma+it)|\le C\,(1+|t|)^K\,e^{-\frac\pi2(1-\alpha)|t|}
\qquad(\sigma\in[\sigma_1,\sigma_2],\ |t|\ge1).
\tag{2.6}
$$
Equivalently, for some $c_\alpha=\pi(1-\alpha)/2>0$, $|M_\alpha(\sigma+it)|\le C(1+|t|)^K e^{-c_\alpha|t|}$.

#### Proof

From (2.1),
$$
|M_\alpha(\sigma+it)|
= \frac{\pi\,e^{\pi t/2}}{|\sin\pi(\sigma+it)|\,|\Gamma(1-\alpha\sigma+i\alpha t)|}.
$$
For $|t|\ge1$ one has $|\sin\pi(\sigma+it)|\ge \tfrac14 e^{\pi|t|}$ (since $\sin^2\pi\sigma+\sinh^2\pi t\ge\sinh^2\pi t\ge \tfrac14 e^{2\pi|t|}$ for large $|t|$, with a harmless adjustment of the constant). By the Stirling lower bound, for $1-\alpha\sigma$ in a compact interval,
$$
|\Gamma(1-\alpha\sigma+i\alpha t)|\ge c\,(1+|t|)^{1/2-\alpha\sigma}e^{-\pi\alpha|t|/2},
$$
hence $|1/\Gamma(1-\alpha z)|\le C(1+|t|)^{\alpha\sigma-1/2}e^{\pi\alpha|t|/2}$. Multiplying, for $t>0$ the exponent is $-\pi t+\pi t/2+\pi\alpha t/2=-\pi(1-\alpha)t/2$; for $t<0$ it is $-\pi|t|-\pi|t|/2+\pi\alpha|t|/2=-(3-\alpha)\pi|t|/2\le-\pi(1-\alpha)|t|/2$. This gives (2.6). $\square$

We shall also use the standard bound: for every fixed vertical strip $u\le\operatorname{Re}s\le v$,
$$
|\zeta(s)|\le C_{u,v}(1+|\operatorname{Im}s|)^{A_{u,v}} .
\tag{2.7}
$$
(This follows from Euler--Maclaurin for $\operatorname{Re}s>-1$ and from the functional equation for general strips.)

### Lemma 4 (Mellin inversion and the trace representation)

Let $0<\alpha<1$.
1. For $c\in(0,1)$ and $y>0$,
   $$
   E_\alpha(-iy)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}M_\alpha(z)\,y^{-z}\,dz
   \tag{2.8}
   $$
   (absolutely convergent integral).
2. For $\gamma>1$, $x>0$ and any $c\in(1/\gamma,1)$,
   $$
   A_{\alpha,\gamma}(x)
   =1+\frac{1}{\pi i}\int_{c-i\infty}^{c+i\infty}M_\alpha(z)\,\zeta(\gamma z)\,x^{-z}\,dz .
   \tag{2.9}
   $$

#### Proof

(1) Since $|E_\alpha(-iy)|\le1$ for $y\le1$ and $|E_\alpha(-iy)|\le C/y$ for $y\ge1$ (Lemma 2 applied to $w=-iy$ with $\pi/2>\pi\alpha/2+\delta$), the function $y\mapsto y^{c-1}E_\alpha(-iy)$ is in $L^1(0,\infty)$ for $0<c<1$. Its Mellin transform is $M_\alpha$, which is holomorphic in $0<\operatorname{Re}z<1$ and of exponential decay on vertical lines by Lemma 3. Standard Mellin inversion (Fourier inversion in the variable $\log y$) yields (2.8).

(2) By (2.8) applied to $y=xn^\gamma$,
$$
\sum_{n=1}^\infty E_\alpha(-i x n^\gamma)
=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}M_\alpha(z)x^{-z}
\Big(\sum_{n=1}^\infty n^{-\gamma z}\Big)dz
=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}M_\alpha(z)\zeta(\gamma z)x^{-z}dz .
$$
The interchange is justified because for $\operatorname{Re}z=c>1/\gamma$ the Dirichlet series is absolutely convergent and the double integral converges absolutely by Lemma 3 and (2.7). Adding the $n=0$ term $1$ and using evenness $|-n|^\gamma=n^\gamma$ gives (2.9) (the factor $2\times\frac1{2\pi i}=\frac1{\pi i}$). $\square$

---

## 3. Proofs of the main results

### 3.1 Proof of Theorem A

**Convergence for $\gamma>1$.** By Lemma 2 at $w=-iy$ for $y\ge1$ and $|E_\alpha(-iy)|\le1$ for $y\le1$ (archived bound), there is $C<\infty$ with $|E_\alpha(-iy)|\le C/(1+y)$ for all $y>0$. Thus for fixed $x>0$,
$$
\sum_{n\ne0}|E_\alpha(-i x |n|^\gamma)|\le 2\sum_{n\ge1}\frac{C}{1+xn^\gamma}<\infty
\iff \gamma>1,
$$
and $n=0$ contributes $E_\alpha(0)=1$. Note that at $y=0$ the bound is replaced by $|E_\alpha(0)|=1$.

**Divergence and asymptotics for $0<\gamma\le1$.** Let $A_N:=A_{\alpha,\gamma}^{(N)}(x)$. By the archived asymptotic (1.6),
$$
A_N
=1+2\sum_{n=1}^{N}\left(-\frac{i}{x n^\gamma\Gamma(1-\alpha)}+O\!\left((x n^\gamma)^{-2}\right)\right)
=1-\frac{2i}{x\Gamma(1-\alpha)}H_N^{(\gamma)}+O\!\left(x^{-2}\sum_{n=1}^{N}n^{-2\gamma}\right).
\tag{3.1}
$$
For $\gamma>1/2$, $\sum_{n\le N}n^{-2\gamma}=O(1)=o(H_N^{(\gamma)})$ since $H_N^{(\gamma)}\to\infty$. For $\gamma=1/2$, $\sum_{n\le N}n^{-1}=O(\log N)=o(\sqrt N)$. For $0<\gamma<1/2$, $\sum_{n\le N}n^{-2\gamma}=O(N^{1-2\gamma})$, while $H_N^{(\gamma)}\sim N^{1-\gamma}/(1-\gamma)$ and $1-2\gamma<1-\gamma$. Finally $H_N^{(\gamma)}\sim N^{1-\gamma}/(1-\gamma)$ for $0<\gamma<1$ and $H_N^{(1)}\sim\log N$. This gives (0.4) and the stated growth. In particular the series diverges for $\gamma\le1$.

**Internal fractional-order reading.** For $(-\Delta_\theta)^r$ on the circle the eigenvalues are $|n|^{2r}$, hence $\gamma=2r$; $\gamma=1\iff r=1/2$. This proves Theorem A. $\square$

### 3.2 Proof of Theorem B

Assume $\gamma>1$ and $0<\alpha<1$. Start from (2.9) with $c\in(1/\gamma,1)$. The integrand
$$
F(z):=M_\alpha(z)\,\zeta(\gamma z)\,x^{-z}
$$
is meromorphic in $z$. We list the poles and residues.

- At $z=1/\gamma$: $\zeta(\gamma z)$ has the simple pole with residue $1/\gamma$, while $M_\alpha(1/\gamma)$ is finite. Thus
  $$
  \operatorname{Res}_{z=1/\gamma}F
  =\frac1\gamma M_\alpha(1/\gamma)\,x^{-1/\gamma}
  =\frac{\pi e^{-i\pi/(2\gamma)}}{\gamma\sin(\pi/\gamma)\Gamma(1-\alpha/\gamma)}\,x^{-1/\gamma}.
  \tag{3.2}
  $$
- At $z=0$: $\Gamma(z)\sim1/z$, $\Gamma(1-z)\to1$, $e^{-i\pi z/2}\to1$, $\Gamma(1-\alpha z)\to1$, hence $M_\alpha(z)\sim1/z$; also $\zeta(0)=-1/2$. Thus $\operatorname{Res}_{z=0}F=-1/2$, and its contribution to $A=1+2I$ is $2(-1/2)=-1$, which cancels the explicit zero-mode term $1$.
- At $z=n\in\{1,2,\dots\}$: $\sin(\pi z)$ has a simple zero with $\pi/\sin(\pi z)\sim(-1)^n/(z-n)$, and $e^{-i\pi n/2}=(-i)^n$; hence
  $$
  \operatorname{Res}_{z=n}M_\alpha(z)=\frac{i^n}{\Gamma(1-\alpha n)}
  \quad\text{(interpreted as $0$ if $1-\alpha n\in\{0,-1,\dots\}$)},
  $$
  and $\operatorname{Res}_{z=n}F=\dfrac{i^n\zeta(n\gamma)}{\Gamma(1-\alpha n)}x^{-n}$.
- At $z=-n$ ($n\ge1$): $\sin(\pi z)$ near $-n$ satisfies $\pi/\sin(\pi z)\sim(-1)^n/(z+n)$ and $e^{-i\pi(-n)/2}=i^n$, so
  $$
  \operatorname{Res}_{z=-n}M_\alpha(z)=\frac{(-1)^n i^n}{\Gamma(1+\alpha n)}=\frac{(-i)^n}{\Gamma(1+\alpha n)},
  $$
  and $\operatorname{Res}_{z=-n}F=\dfrac{(-i)^n\zeta(-n\gamma)}{\Gamma(1+\alpha n)}x^{n}$.

Now shift the contour to the vertical line $\operatorname{Re}z=c'$ with $c'=-N-\frac12$. The rectangle estimate uses Lemma 3 and (2.7): on the horizontal segments $\operatorname{Im}z=\pm T$, $|M_\alpha(z)\,x^{-z}|\le C e^{-cT}$ while $|\zeta(\gamma z)|$ grows at most polynomially, so the horizontal integrals vanish as $T\to\infty$. The vertical-line integral is $O(x^{N+1/2})$ (since $|x^{-z}|=x^{-c'}=x^{N+1/2}$). The poles crossed to the left of $c$ are $1/\gamma$, $0$, and $-1,\dots,-N$. Thus
$$
A_{\alpha,\gamma}(x)
=1+2\Big[\operatorname{Res}_{1/\gamma}+\operatorname{Res}_{0}+\sum_{n=1}^{N}\operatorname{Res}_{-n}\Big]+O(x^{N+1/2}),
$$
which simplifies to (0.5)–(0.6) after the cancellation $1+2(-1/2)=0$.

For $\gamma=2$, $\zeta(-2n)=0$ for every $n\ge1$ (trivial zeros), so all $R_{\alpha,2,n}$ vanish. Shifting to $c'=-N-\frac12$ for arbitrary $N$ gives (0.7); the phase and modulus in (0.8) follow from $e^{-i\pi/4}=(1-i)/\sqrt2$ and $\Gamma(1-\alpha/2)>0$. $\square$

### 3.3 Proof of Theorem C

Start again from (2.9) with $c\in(1/\gamma,1)$ and now shift the contour to the right, to $\operatorname{Re}z=N+\frac12$. The horizontal-segment estimates are identical (now $|x^{-z}|=x^{-N-1/2}\to0$ as $x\to\infty$). The only poles crossed to the right of $c$ are $z=1,2,\dots,N$, with residues computed above. The residue theorem (with the orientation for closing to the right) gives
$$
A_{\alpha,\gamma}(x)
=1-2\sum_{n=1}^{N}\frac{i^n\zeta(n\gamma)}{\Gamma(1-\alpha n)}x^{-n}+O(x^{-N-1/2}),
$$
which is (0.9). For $n=1$ the term is $-2i\zeta(\gamma)x^{-1}/\Gamma(1-\alpha)$; for $\gamma=2$ this is $-i\pi^2 x^{-1}/(3\Gamma(1-\alpha))$. Hence (0.10). $\square$

### 3.4 Proof of Theorem D

Let $\psi=\sum_n c_n\varphi_n\in\ell^2(\mathbb Z)$ and $x=c_\alpha t^\alpha$. Then
$$
\|U_\alpha(t)\psi\|^2
=\sum_{n\in\mathbb Z}|c_n|^2\,\bigl|E_\alpha(-i x|n|^\gamma)\bigr|^2
=|c_0|^2+\sum_{n\ne0}|c_n|^2\,\bigl|E_\alpha(-i x|n|^\gamma)\bigr|^2 .
$$
For fixed $n\ne0$, the archived asymptotic (1.6) gives, as $x\to\infty$,
$$
x^2\bigl|E_\alpha(-i x|n|^\gamma)\bigr|^2
=x^2\left(\frac{1}{x^2|n|^{2\gamma}\Gamma(1-\alpha)^2}+O(x^{-3})\right)
\longrightarrow \frac{1}{\Gamma(1-\alpha)^2|n|^{2\gamma}} .
\tag{3.3}
$$
To pass to the sum, use the global bound obtained from Lemma 2 on the imaginary axis and $|E_\alpha|\le1$ near $y=0$: there is $C_\alpha<\infty$ with $|E_\alpha(-iy)|\le C_\alpha/(1+y)$ for all $y>0$. Hence, for $x\ge1$,
$$
x^2\bigl|E_\alpha(-i x|n|^\gamma)\bigr|^2
\le \frac{C_\alpha^2\,x^2}{(1+x|n|^\gamma)^2}\le \frac{C_\alpha^2}{|n|^{2\gamma}},
$$
and $\sum_{n\ne0}|c_n|^2|n|^{-2\gamma}\le\sum_{n\ne0}|c_n|^2<\infty$ because $|n|\ge1$. Dominated convergence gives
$$
\lim_{x\to\infty}x^2\left(\|U_\alpha(t)\psi\|^2-|c_0|^2\right)
=\frac{1}{\Gamma(1-\alpha)^2}\sum_{n\ne0}|c_n|^2|n|^{-2\gamma},
$$
which is (0.11); the single-mode statement (0.12) is (3.3). $\square$

### 3.5 Proof of Corollary E

For $0<\alpha<1$ and $\gamma>1$, Theorem A gives $\sum_n|E_\alpha(-i x|n|^\gamma)|<\infty$, so the diagonal operator $U_\alpha(t)$ is trace class and its trace is $A_{\alpha,\gamma}(x)$.

At $\alpha=1$, $E_1(z)=e^z$, so $|E_1(-iy)|=1$ for every $y$; the series (0.3) has terms of modulus $1$ and is never absolutely convergent. For $1<\alpha\le2$, the archived asymptotic (1.7) shows that terms grow like $\exp(x^{1/\alpha}|n|^{\gamma/\alpha}\cos(\pi/(2\alpha)))$ (with $\cos(\pi/(2\alpha))>0$ for $\alpha<2$), so no trace exists. Thus $\alpha=1$ is the exact boundary order. $\square$

---

## 4. Relation to archived work and to the KK programme

- **Archived fractional QM.** The accepted volumes `fractional_quantum_mechanics_findings` and `fractional_quantum_mechanics_findings_ii..v` settle single-mode properties of the Caputo Schr\"odinger model (spectral formula, local source identity, global modulus bound $|E_\alpha(-iy)|<1$, maximal regularity, Lindblad positivity). They do not contain a sum over a KK tower, the Mellin transform $M_\alpha$, the tower-index threshold $\gamma>1$, or the two-ended residue expansions proved here. The single-mode asymptotic (1.6), the measure representation (1.4), the real-axis integral (1.5), and the growth (1.7) are archived inputs and are not reproved.
- **Relation to direction `d1`.** `d1` treats the spectral fractional Laplacian on the internal circle (fractional spatial operator) and its zeta determinant/Casimir energy. Here the internal operator is the ordinary KK circle Laplacian ($\gamma=2$); the fractional operator is the Caputo time derivative. The only overlap is the general remark that for an internal $(-\Delta)^r$ the exponent is $\gamma=2r$; everything else (time-fractional trace, residues, probability loss) is different.
- **Relation to direction `d7`.** `d7` replaces the spatial dispersion of each KK mode by $(k^2+m^2)^{\alpha/2}$ and studies emission/velocity thresholds. Here the spatial/dispersion relation is the standard KK one, and the fractional order is in time; no emission or superluminal statement is made.
- **KK roadmap.** The roadmap `results/kk_roadmap.md` lists 64 open items of the classical KK programme. None is claimed solved here. The present report is a mathematically controlled model of the internal KK tower dynamics under a fractional time flow, relevant in spirit to tower-dynamics questions (e.g. the D-cluster items on towers/species), but it makes no claim about those items.
- **No literature-priority claim** is made. The analytic tools (Mittag--Leffler asymptotics, Mellin inversion, zeta residues) are classical; the specific statements of Theorems A--D and Corollary E are proved here from the archived inputs and are new in this archive.

---

## 5. Scope, limitations, and what is not claimed

1. **Model scope.** The report concerns the scalar internal KK tower $H_\gamma=\omega_0 N_\gamma$ with a Caputo time-fractional Schr\"odinger equation of order $0<\alpha<1$. It does not treat fractional *spatial* operators, coupled gravity/radion dynamics, interactions, or a full 5D field theory.
2. **$\alpha$-range.** The theorems are for $0<\alpha<1$. The boundary $\alpha=1$ (ordinary unitary theta dynamics, no absolute convergence) and the range $1<\alpha\le2$ (growth, no trace) are recorded only as Corollary E.
3. **What "trace" means.** $A_{\alpha,\gamma}(x)$ is the internal spectral trace of the Caputo propagator, not a probability. The probabilistic statement is Theorem D (a squared norm $\|U_\alpha(t)\psi\|^2$).
4. **Remainders.** The constants in $O_{\alpha,\gamma,N}(\cdot)$ are not computed numerically; only the explicit leading constants and phases are evaluated. The superalgebraic remainder in (0.7) means faster than every power of $x$ as $x\downarrow0$, with constants depending on the power.
5. **No claim about physical replacement** of ordinary quantum mechanics, no claim about unitarity (the Caputo flow is not unitary; this is the archived content), and no claim of novelty in the literature.
6. **Numerical verification.** `verify.py` evaluates $E_\alpha(-iy)$ by its Taylor series (small $y$) and by the standard large-$y$ asymptotic including the exponentially small term (large $y$), and checks the five main laws on grids in $(\alpha,\gamma,x)$. Tolerances and exact values are printed in `verify_output.txt`.

---

## 6. Numerical verification summary

`verify.py` performs deterministic checks (no random numbers) of:

1. the single-mode Taylor/asymptotic matching (including the exponentially small term for $\alpha>1/2$);
2. the small-$x$ law (0.7)–(0.8) for $\alpha\in\{0.5,0.6,0.75,0.9\}$ at $x=0.03,0.01,0.003$ (relative errors $\lesssim10^{-11}$, and the phase relation $\operatorname{Re}A=-\operatorname{Im}A$ to the same accuracy);
3. the large-$x$ expansion (0.9)–(0.10) at $x=30,100$ (relative errors $\lesssim10^{-7}$ with four residue terms);
4. the general-$\gamma$ leading and first-correction formulas (0.5)–(0.6) for $\gamma=1.5$ and the superalgebraic case $\gamma=4$ at shrinking $x$;
5. the threshold behavior (0.4): growth of partial sums for $\gamma=0.5$ and $\gamma=1$ with ratio to $H_N^{(\gamma)}$ tending to $1$, and decay of Cauchy tails for $\gamma=1.5$;
6. the $\alpha=1$ boundary ($|E_1(-iy)|=1$) and the growth for $\alpha=1.5$;
7. the state-level probability law (0.11) for $\alpha=0.5,0.75$ at $x=100,300,1000$ (relative errors $10^{-9},10^{-11},10^{-13}$).

The output file `verify_output.txt` ends with `ALL CHECKS PASSED`.
