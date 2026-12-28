# The order limit $\alpha\to0^+$ of the confined fractional oscillator: sharp clustering at $\kappa$ and first-order asymptotics

**Member:** m1, swarm `smy530777` (direction d6).
**Target:** archived Part V open point 4 ("Order limit $\alpha\to 0^+$", report of `smy3ieoz7/m8`; volume Part V).
**Status:** complete, self-contained proofs of all statements below, with explicit constants and hypotheses; deterministic numerical verification in `verify.py`, saved output in `verification_output.txt` (ends in `ALL CHECKS PASSED`). No claim of literature priority is made. This report does not reprove archived results: the definitions, the discreteness/min–max theorem and the exact scaling law are quoted from the archived Part V report and are listed as archived inputs in `references.md`.

---

## 0. Result in one page

Let $d\ge 1$, $\alpha,p,\kappa,g>0$ and
$$
T_\alpha=(-\Delta)^{\alpha/2},\qquad \widehat{T_\alpha f}(\xi)=|\xi|^\alpha\widehat f(\xi),
\qquad
H_{\mathrm O}(\alpha,p;\kappa,g)=\kappa\,T_\alpha+g\,|x|^p ,
$$
the self-adjoint operator of the closed form
$$
q^{\mathrm O}_{\alpha,p;\kappa,g}(f)=\kappa\int_{\mathbb R^d}|\xi|^\alpha|\widehat f(\xi)|^2\,d\xi
+g\int_{\mathbb R^d}|x|^p|f(x)|^2\,dx
$$
on $H^{\alpha/2}(\mathbb R^d)\cap L^2(\mathbb R^d,|x|^p dx)$. Let
$E_0(\alpha,p;\kappa,g)\le E_1(\alpha,p;\kappa,g)\le\cdots$ be its eigenvalues counted with multiplicity (archived Theorem 3: the form is closed, coercive, with compact resolvent).

**Main theorem (order limit).** For every fixed $n\in\mathbb N_0$, every $d\ge1$, $p>0$ and $\kappa,g>0$,
$$
E_n(\alpha,p;\kappa,g)
=\kappa+\kappa\,\frac{\alpha}{p}\log\frac1\alpha+O_{n,d,p,\kappa,g}(\alpha)
\qquad(\alpha\downarrow 0).
\tag{0.1}
$$
In particular
$$
\boxed{\ \lim_{\alpha\downarrow0^+}E_n(\alpha,p;\kappa,g)=\kappa\quad\text{for every fixed }n.\ }
\tag{0.2}
$$
Thus the "clustered regime near $\kappa$" observed numerically in archived Part V is exactly the point $\kappa$ at the level of fixed-index eigenvalues: every $E_n(\alpha,p;\kappa,g)$ with fixed $n$ converges to $\kappa$ as $\alpha\downarrow0^+$, and the leading deviation is the positive, $g$- and $n$-independent term $\kappa\frac{\alpha}{p}\log\frac1\alpha$. Since the formal limit operator $\kappa I+g|x|^p$ has purely continuous spectrum $[\kappa,\infty)$ with bottom $\kappa$, the theorem identifies $\kappa$ as the diagonal limit of the eigenvalues and quantifies the boundary layer of low-frequency modes alluded to in the archived open point. (The spectra do not collapse as sets: see Corollary 8 and §6.)

The proof rests on four elementary estimates:

* **(E1) frequency-mass / moment bound** (Lemma 1): for all $f\in L^2\cap L^2(|x|^p dx)$ and all $s>0$,
  $$
  \nu_s(f):=\int_{|\xi|<s}|\widehat f(\xi)|^2d\xi
  \le C_d\,s^{\beta}\Big(\int_{\mathbb R^d}|x|^p|f|^2\Big)^{\gamma}\|f\|_2^{\,2p/(d+p)},
  \qquad
  \beta=\frac{dp}{d+p},\quad \gamma=\frac{d}{d+p},
  $$
  with the explicit constant $C_d=2\bigl(1+(2\pi)^{-d}\omega_d^2\bigr)$, $\omega_d=\pi^{d/2}/\Gamma(d/2+1)$.
* **(E2) logarithmic-moment bound** (Lemma 2): for normalized $f\in C_c^\infty(\mathbb R^d)$ with
  $B=\int|x|^p|f|^2$ and $L=\int\log|\xi|\,|\widehat f(\xi)|^2d\xi$,
  $$
  pL+\log B\ge -K,\qquad
  K:=\frac{p+d}{d}\bigl(1+\log_+ C_d\bigr),
  \qquad \log_+a:=\max(\log a,0).
  $$
* **(E3) Jensen in Fourier space** (Lemma 3): $\log K_\alpha(f)\ge \alpha L$ for normalized $f\in C_c^\infty$, where $K_\alpha(f)=\int|\xi|^\alpha|\widehat f|^2$.
* **(E4) weighted AM–GM** (Lemma 4): for $a,b>0$ and $c:=a^p b^\alpha$,
  $$
  a+b\ \ge\ C(\alpha,p)\,c^{1/(p+\alpha)},\qquad
  C(\alpha,p):=\Bigl(\frac p\alpha\Bigr)^{\alpha/(p+\alpha)}
  +\Bigl(\frac\alpha p\Bigr)^{p/(p+\alpha)}.
  \tag{0.3}
  $$

Combining (E3), (E2) and (E4) gives the explicit lower bound (Theorem 2(A))
$$
E_n(\alpha,p;1,1)\ \ge\ C(\alpha,p)\,e^{-\alpha K/(p+\alpha)}
\ \ge\ \exp\!\Bigl\{\frac{\alpha}{p+\alpha}\bigl[\log(p/\alpha)-K\bigr]\Bigr\},
\tag{0.4}
$$
and the explicit upper bound (Theorem 2(B)), obtained from the min–max principle and an explicitly dilated orthonormal Hermite family,
$$
E_n(\alpha,p;1,1)\ \le\ e^{(\alpha/p)\log(1/\alpha)}\bigl(1+(n+1)c_0\alpha\bigr)+(n+1)c_1\alpha .
\tag{0.5}
$$
Both sides equal $1+\frac{\alpha}{p}\log\frac1\alpha+O(\alpha)$; the archived scaling law
$E_n(\alpha,p;\kappa,g)=\kappa^{p/(p+\alpha)}g^{\alpha/(p+\alpha)}E_n(\alpha,p;1,1)$ then gives (0.1).

All constants in (0.4)–(0.5) are explicit: $K$ and $C(\alpha,p)$ are closed formulas, and $c_0,c_1$ are explicit integrals of the chosen Hermite functions (for $d=1,p=2$: $c_0=1.349227\ldots$ for $n=0,1$, $c_1=0.5,1.5$; see §5).

---

## 1. Setting, archived inputs and the precise open point

We work on $L^2(\mathbb R^d)$ with the unitary Fourier transform
$$
\widehat f(\xi)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{-i\xi\cdot x}f(x)\,dx,
\qquad \|f\|_2=\|\widehat f\|_2 .
$$
$T_\alpha$ is the nonnegative self-adjoint operator with symbol $|\xi|^\alpha$ ($\alpha>0$ real, no branch ambiguity), with quadratic form $K_\alpha(f)=\int|\xi|^\alpha|\widehat f(\xi)|^2d\xi$ on $H^{\alpha/2}(\mathbb R^d)$.

**Archived inputs (not reproved here; see `references.md`).**
From the accepted report of `smy3ieoz7/m8` (volume Part V, Theorem 3):

* **(A1)** For all $\alpha,p,\kappa,g>0$ the form $q^{\mathrm O}$ on $H^{\alpha/2}\cap L^2(|x|^p)$ is closed, bounded below and coercive with compact resolvent; the operator $H_{\mathrm O}(\alpha,p;\kappa,g)$ is self-adjoint with purely discrete spectrum
  $0<E_0\le E_1\le\cdots\to\infty$, and
  $$
  E_n=\min_{\substack{M\subset\mathcal D\\ \dim M=n+1}}\ \max_{0\ne f\in M}\frac{q^{\mathrm O}(f)}{\|f\|_2^2}.
  \tag{1.1}
  $$
* **(A2) (exact scaling, archived (3.12)–(3.13))**
  $$
  U_\varepsilon^{-1}H_{\mathrm O}(\alpha,p;\kappa,g)U_\varepsilon
  =c\,H_{\mathrm O}(\alpha,p;1,1),
  \qquad
  E_n(\alpha,p;\kappa,g)=c\,E_n(\alpha,p;1,1),
  \tag{1.2}
  $$
  with the unitary dilation $(U_\varepsilon f)(x)=\varepsilon^{d/2}f(\varepsilon x)$,
  $c=c(\alpha,p;\kappa,g)=\kappa^{p/(\alpha+p)}g^{\alpha/(\alpha+p)}$,
  and (archived Lemma 1) $U_\varepsilon^{-1}T_\alpha U_\varepsilon=\varepsilon^\alpha T_\alpha$, $U_\varepsilon^{-1}|x|^pU_\varepsilon=\varepsilon^{-p}|x|^p$.

**The open point.** Archived Part V, §7, item 4: the spectral map is continuous on $(0,\infty)$ and has the ordinary oscillator limit at $\alpha=2$, but the formal limit $T_0=I$ does not commute with the confining potential; numerical experiments (not proved there) suggested eigenvalues approaching a clustered regime near $\kappa$ rather than the spectrum of $\kappa I+g|x|^p$, and a rigorous asymptotic analysis was left open. Theorems 1–2 below settle this.

---

## 2. Four elementary lemmas

### Lemma 1 (frequency-mass bound)

Let $d\ge1$, $p>0$, and let $f\in L^2(\mathbb R^d)$ satisfy $B:=\int_{\mathbb R^d}|x|^p|f(x)|^2dx<\infty$. Then for every $s>0$
$$
\nu_s(f):=\int_{|\xi|<s}|\widehat f(\xi)|^2\,d\xi
\ \le\ C_d\,s^{\beta}B^{\gamma}\,\|f\|_2^{\,2p/(d+p)},
\tag{2.1}
$$
with
$$
\beta=\frac{dp}{d+p},\qquad \gamma=\frac{d}{d+p},\qquad
C_d=2\Bigl(1+(2\pi)^{-d}\omega_d^2\Bigr),\qquad
\omega_d=\frac{\pi^{d/2}}{\Gamma(d/2+1)}.
\tag{2.2}
$$

**Proof.** Split $f=f_1+f_2$ with $f_1=f\mathbf 1_{\{|x|\le R\}}$, $f_2=f\mathbf 1_{\{|x|>R\}}$, $R>0$ to be chosen. Then
$$
\nu_s(f)\le 2\int_{|\xi|<s}|\widehat f_1|^2+2\int_{|\xi|<s}|\widehat f_2|^2
\le 2\omega_d s^d\|\widehat f_1\|_\infty^2+2\|f_2\|_2^2 .
$$
By the Fourier integral and Cauchy–Schwarz,
$$
\|\widehat f_1\|_\infty\le (2\pi)^{-d/2}\|f_1\|_1
\le (2\pi)^{-d/2}(\omega_dR^d)^{1/2}\|f_1\|_2
\le (2\pi)^{-d/2}(\omega_dR^d)^{1/2}\|f\|_2,
$$
while $\|f_2\|_2^2\le R^{-p}\int_{|x|>R}|x|^p|f|^2\le R^{-p}B$. Hence
$$
\nu_s(f)\le 2\Bigl[(2\pi)^{-d}\omega_d^2s^dR^d\|f\|_2^2+R^{-p}B\Bigr]
\qquad\text{for every }R>0.
\tag{2.3}
$$
Choose $R=\bigl(B/(s^d\|f\|_2^2)\bigr)^{1/(d+p)}$; both terms between brackets then equal
$s^{dp/(d+p)}B^{d/(d+p)}\|f\|_2^{2p/(d+p)}$. This gives (2.1) with $C_d=2[(2\pi)^{-d}\omega_d^2+1]$. $\square$

*(Remark: (2.3) is the only place where the constant $C_d$ is produced; it is deliberately lossy. Numerically $\nu_s/(C_d s^\beta B^\gamma)\le0.376$ on our Gaussian test grid.)*

### Lemma 2 (logarithmic-moment bound)

Let $f\in C_c^\infty(\mathbb R^d)$ with $\|f\|_2=1$, $B=\int|x|^p|f|^2$ and $L=\int_{\mathbb R^d}\log|\xi|\,|\widehat f(\xi)|^2d\xi$ (finite because $\widehat f\in\mathcal S$). Then
$$
pL+\log B\ \ge\ -K,\qquad
K=\frac{p+d}{d}\bigl(1+\log_+C_d\bigr).
\tag{2.4}
$$

**Proof.** Let $\mu(d\xi)=|\widehat f(\xi)|^2d\xi$, a probability measure by Plancherel. The layer-cake formula for the random variable $\log|\xi|$ gives
$$
L=\int_0^\infty\bigl(1-\nu_{e^t}\bigr)\,dt-\int_0^\infty\nu_{e^{-t}}\,dt\ \ge\ -\int_0^\infty\nu_{e^{-t}}\,dt,
$$
where $\nu_s=\mu(|\xi|<s)$. By Lemma 1 (with $\|f\|_2=1$), $\nu_{e^{-t}}\le\min(1,C_de^{-\beta t}B^\gamma)$. Let $a:=C_dB^\gamma$. Then
$$
\int_0^\infty\min(1,ae^{-\beta t})\,dt=\frac{1}{\beta}\bigl(1+\log_+ a\bigr)
\le\frac{1}{\beta}\bigl(1+\log_+C_d+\gamma\log_+B\bigr).
$$
Therefore
$$
pL+\log B\ \ge\ -\frac{p}{\beta}\bigl(1+\log_+C_d\bigr)-\frac{p\gamma}{\beta}\log_+B+\log B .
$$
Since $p\gamma/\beta=1$ and $\log B\le\log_+B$, the last two terms have nonpositive sum. Hence (2.4). $\square$

### Lemma 3 (Jensen in Fourier space)

For $f\in C_c^\infty(\mathbb R^d)$ with $\|f\|_2=1$ and every $\alpha>0$,
$$
\log K_\alpha(f)=\log\int_{\mathbb R^d}|\xi|^\alpha|\widehat f(\xi)|^2d\xi\ \ge\ \alpha L .
\tag{2.5}
$$

**Proof.** With the probability measure $\mu(d\xi)=|\widehat f(\xi)|^2d\xi$, concavity of the logarithm gives
$\log\int e^{\alpha\log|\xi|}\,d\mu\ge\int \alpha\log|\xi|\,d\mu=\alpha L$. $\square$

### Lemma 4 (weighted AM–GM)

For $a,b,\alpha,p>0$, with $c=a^p b^\alpha$ and $C(\alpha,p)$ as in (0.3),
$$
a+b\ \ge\ C(\alpha,p)\,c^{1/(p+\alpha)}.
\tag{2.6}
$$
Equality holds if and only if $b/a=\alpha/p$.

**Proof.** Put $t=b/a>0$. Then $a=c^{1/(p+\alpha)}t^{-\alpha/(p+\alpha)}$ and
$a+b=c^{1/(p+\alpha)}\bigl(t^{-\alpha/(p+\alpha)}+t^{p/(p+\alpha)}\bigr)$. The bracket is strictly convex on $(0,\infty)$, tends to $+\infty$ at $0$ and at $\infty$, and its derivative vanishes exactly at $t=\alpha/p$; the minimum value is $(\alpha/p)^{-\alpha/(p+\alpha)}+(\alpha/p)^{p/(p+\alpha)}=(p/\alpha)^{\alpha/(p+\alpha)}+(\alpha/p)^{p/(p+\alpha)}=C(\alpha,p)$. $\square$

---

## 3. Lower bound

### Proposition 5 (Rayleigh-quotient bound)

Let $d\ge1$, $p>0$, $0<\alpha\le1$. For every nonzero $f\in C_c^\infty(\mathbb R^d)$,
$$
\frac{q^{\mathrm O}_{\alpha,p;1,1}(f)}{\|f\|_2^2}
=K_\alpha(f)+B_f\ \ge\ C(\alpha,p)\,e^{-\alpha K/(p+\alpha)},
\tag{3.1}
$$
where $B_f=\int|x|^p|f|^2$. Consequently the same inequality holds for every $f$ in the form domain
$\mathcal D=H^{\alpha/2}(\mathbb R^d)\cap L^2(\mathbb R^d,|x|^p dx)$.

**Proof.** Normalize $\|f\|_2=1$. By Lemma 4,
$K_\alpha(f)+B_f\ge C(\alpha,p)\,\bigl(K_\alpha(f)^pB_f^\alpha\bigr)^{1/(p+\alpha)}$.
By Lemma 3 and Lemma 2,
$$
p\log K_\alpha(f)+\alpha\log B_f\ \ge\ \alpha pL+\alpha\log B_f
=\alpha\bigl(pL+\log B_f\bigr)\ \ge\ -\alpha K .
$$
Hence $\bigl(K_\alpha(f)^pB_f^\alpha\bigr)^{1/(p+\alpha)}\ge e^{-\alpha K/(p+\alpha)}$, which is (3.1).

*Extension to $\mathcal D$.* $C_c^\infty(\mathbb R^d)$ is a core for the closed form $q^\mathrm O_{\alpha,p;1,1}$: it is dense in $H^{\alpha/2}$ and in $L^2(|x|^p dx)$ (truncate and mollify), hence dense in the form norm. If $f\in\mathcal D$ and $f_k\in C_c^\infty$ converge to $f$ in the form norm, then $q^\mathrm O(f_k)\to q^\mathrm O(f)$ and $\|f_k\|_2\to\|f\|_2$, so (3.1) passes to the limit. $\square$

### Proposition 6 (min–max lower bound)

For all $d\ge1$, $p>0$, $0<\alpha\le1$ and every $n\in\mathbb N_0$,
$$
E_n(\alpha,p;1,1)\ \ge\ C(\alpha,p)\,e^{-\alpha K/(p+\alpha)}
\ \ge\ \exp\!\Bigl\{\frac{\alpha}{p+\alpha}\bigl[\log(p/\alpha)-K\bigr]\Bigr\}.
\tag{3.2}
$$

**Proof.** By the min–max principle (1.1), every $E_n$ is at least $E_0=\inf_{0\ne f\in\mathcal D}q^\mathrm O(f)/\|f\|_2^2$, so Proposition 5 gives the first inequality. The second follows from $C(\alpha,p)\ge(p/\alpha)^{\alpha/(p+\alpha)}=e^{(\alpha/(p+\alpha))\log(p/\alpha)}$. $\square$

---

## 4. Upper bound

### Proposition 7 (dilated orthonormal family)

Let $d\ge1$, $p>0$, $0<\alpha\le1$, $n\in\mathbb N_0$. Let $\varphi_0,\dots,\varphi_n\in\mathcal S(\mathbb R^d)$ be orthonormal in $L^2(\mathbb R^d)$ (for instance Hermite functions, or products of one-dimensional Hermite functions in $d$ dimensions). Define
$$
c_0:=\max_{0\le j,k\le n}\int_{\mathbb R^d}|\log|\xi||\,(1+|\xi|)\,|\widehat\varphi_j(\xi)|\,|\widehat\varphi_k(\xi)|\,d\xi<\infty,
\tag{4.1}
$$
$$
c_1:=\max_{0\le j,k\le n}\int_{\mathbb R^d}|x|^p\,|\varphi_j(x)|\,|\varphi_k(x)|\,dx<\infty.
\tag{4.2}
$$
Then
$$
E_n(\alpha,p;1,1)\ \le\ e^{(\alpha/p)\log(1/\alpha)}\bigl(1+(n+1)c_0\alpha\bigr)+(n+1)c_1\,\alpha .
\tag{4.3}
$$

**Proof.** For $\delta>0$ set $f_{j,\delta}:=U_{1/\delta}\varphi_j$, i.e. $f_{j,\delta}(x)=\delta^{-d/2}\varphi_j(x/\delta)$. The $f_{j,\delta}$ are orthonormal. Let $M_\delta=\operatorname{span}\{f_{0,\delta},\dots,f_{n,\delta}\}$. By the min–max principle (1.1),
$$
E_n(\alpha,p;1,1)\le\max_{0\ne f\in M_\delta}\frac{q^\mathrm O(f)}{\|f\|_2^2}=\lambda_{\max}(G_\delta),
\tag{4.4}
$$
where, by the dilation covariance of the archived Lemma 1, $G_\delta=(\langle f_{j,\delta},H_{\mathrm O}f_{k,\delta}\rangle)_{j,k=0}^n=\delta^{-\alpha}K^{(\alpha)}+\delta^pV$ with the $(n+1)\times(n+1)$ Hermitian matrices
$$
K^{(\alpha)}_{jk}=\int|\xi|^\alpha\widehat\varphi_j\overline{\widehat\varphi_k}\,d\xi,\qquad
V_{jk}=\int|x|^p\varphi_j\overline{\varphi_k}\,dx .
$$
For $0<\alpha\le1$ and $t>0$ one has the elementary inequality
$$
|t^\alpha-1|\le\alpha\,|\log t|\,(1+t).
\tag{4.5}
$$
Indeed, if $t\ge1$ then $t^\alpha-1\le\alpha(\log t)\,t^\alpha\le\alpha(\log t)\,t$; if $0<t\le1$, then $1-t^\alpha=1-e^{-\alpha\log(1/t)}\le\alpha\log(1/t)$. Using (4.5),
$$
\bigl|K^{(\alpha)}_{jk}-\delta_{jk}\bigr|
=\Bigl|\int(t^\alpha-1)\widehat\varphi_j\overline{\widehat\varphi_k}\Bigr|
\le\alpha c_0 .
$$
Hence the Hermitian matrix $K^{(\alpha)}-I$ has Frobenius norm at most $(n+1)\alpha c_0$, so
$\lambda_{\max}(K^{(\alpha)})\le1+\|K^{(\alpha)}-I\|_2\le1+(n+1)\alpha c_0$.
Similarly $|V_{jk}|\le c_1$ gives $\lambda_{\max}(V)\le\|V\|_F\le(n+1)c_1$. Therefore, using the Weyl-type inequality $\lambda_{\max}(A+B)\le\lambda_{\max}(A)+\lambda_{\max}(B)$ for Hermitian matrices,
$$
\lambda_{\max}(G_\delta)\le \delta^{-\alpha}\bigl(1+(n+1)c_0\alpha\bigr)+\delta^p(n+1)c_1 .
$$
Choosing $\delta=\alpha^{1/p}\in(0,1]$ gives $\delta^p=\alpha$ and $\delta^{-\alpha}=e^{(\alpha/p)\log(1/\alpha)}$, i.e. (4.3). $\square$

---

## 5. Main theorems

### Theorem 1 (sharp order limit)

For every $d\ge1$, $p>0$, $\kappa,g>0$ and every fixed $n\in\mathbb N_0$,
$$
E_n(\alpha,p;\kappa,g)
=\kappa+\kappa\,\frac{\alpha}{p}\log\frac1\alpha+O_{n,d,p,\kappa,g}(\alpha)
\qquad(\alpha\downarrow0^+).
\tag{5.1}
$$
In particular $\lim_{\alpha\downarrow0^+}E_n(\alpha,p;\kappa,g)=\kappa$ for every fixed $n$ (equation (0.2)).

**Proof.** *Step 1: $\kappa=g=1$.*

*Lower bound.* Proposition 6 and $\log(p/\alpha)=\log(1/\alpha)+\log p$ give, for $0<\alpha\le\min(1,p)$,
$$
E_n(\alpha,p;1,1)\ \ge\ 1+\frac{\alpha}{p}\log\frac1\alpha+O(\alpha),
\tag{5.2}
$$
explicitly,
$E_n(\alpha,p;1,1)\ge\exp\bigl\{\frac{\alpha}{p+\alpha}[\log(p/\alpha)-K]\bigr\}$,
and expanding $\frac{\alpha}{p+\alpha}=\frac{\alpha}{p}(1+O(\alpha))$ yields (5.2).

*Upper bound.* Proposition 7 gives, for any fixed orthonormal Hermite family $\varphi_0,\dots,\varphi_n$,
$$
E_n(\alpha,p;1,1)\ \le\ 1+\frac{\alpha}{p}\log\frac1\alpha+O_{n,d,p}(\alpha),
\tag{5.3}
$$
since $e^{(\alpha/p)\log(1/\alpha)}(1+(n+1)c_0\alpha)+(n+1)c_1\alpha=1+\frac{\alpha}{p}\log\frac1\alpha+(n+1)(c_0+c_1)\alpha+O(\alpha^2\log^2\frac1\alpha)$, and $\alpha^2\log^2\frac1\alpha=O(\alpha)$.

Combining (5.2) and (5.3) gives (5.1) for $\kappa=g=1$.

*Step 2: general $\kappa,g$.* By the archived scaling law (1.2),
$$
E_n(\alpha,p;\kappa,g)=c(\alpha)\,E_n(\alpha,p;1,1),\qquad
c(\alpha)=\kappa^{p/(p+\alpha)}g^{\alpha/(p+\alpha)}
=\kappa\exp\Bigl\{\frac{\alpha}{p+\alpha}\log\frac g\kappa\Bigr\}
=\kappa\Bigl(1+O(\alpha)\Bigr).
$$
Multiplying (5.1) (with $\kappa=g=1$) by $c(\alpha)$ yields
$$
E_n(\alpha,p;\kappa,g)=\kappa\Bigl(1+\frac{\alpha}{p}\log\frac1\alpha+O(\alpha)\Bigr)\bigl(1+O(\alpha)\bigr)
=\kappa+\kappa\frac{\alpha}{p}\log\frac1\alpha+O(\alpha).
$$
This proves (5.1) and (0.2). $\square$

### Theorem 2 (explicit two-sided bounds)

Let $d\ge1$, $p>0$, $0<\alpha\le1$, and set
$$
\omega_d=\frac{\pi^{d/2}}{\Gamma(d/2+1)},\qquad
C_d=2\Bigl(1+(2\pi)^{-d}\omega_d^2\Bigr),\qquad
K=\frac{p+d}{d}\bigl(1+\log_+C_d\bigr),
$$
$$
C(\alpha,p)=\Bigl(\frac p\alpha\Bigr)^{\alpha/(p+\alpha)}+\Bigl(\frac\alpha p\Bigr)^{p/(p+\alpha)}.
$$

**(A) (lower bound, all $n$)** For every $n\in\mathbb N_0$,
$$
E_n(\alpha,p;1,1)\ \ge\ E_0(\alpha,p;1,1)\ \ge\ C(\alpha,p)\,e^{-\alpha K/(p+\alpha)}
\ \ge\ \exp\Bigl\{\frac{\alpha}{p+\alpha}\Bigl[\log\frac p\alpha-K\Bigr]\Bigr\}.
\tag{5.4}
$$
More generally, for every $\kappa,g>0$,
$$
E_n(\alpha,p;\kappa,g)\ \ge\ \kappa\exp\Bigl\{\frac{\alpha}{p+\alpha}\Bigl[\log\frac p\alpha-K+\log\frac g\kappa\Bigr]\Bigr\}.
\tag{5.5}
$$
In particular $E_n(\alpha,p;\kappa,g)>\kappa$ whenever
$0<\alpha<\min\{1,\,p\,(g/\kappa)\,e^{-K}\}$ (with $\log(g/\kappa)$ interpreted in the same units as in (1.2)).

**(B) (upper bound)** Let $\varphi_0,\dots,\varphi_n\in\mathcal S(\mathbb R^d)$ be orthonormal in $L^2(\mathbb R^d)$ and let $c_0,c_1$ be given by (4.1)–(4.2). Then
$$
E_n(\alpha,p;1,1)\ \le\ e^{(\alpha/p)\log(1/\alpha)}\bigl(1+(n+1)c_0\alpha\bigr)+(n+1)c_1\,\alpha,
\tag{5.6}
$$
and, for every $\kappa,g>0$,
$$
E_n(\alpha,p;\kappa,g)\ \le\ \kappa^{p/(p+\alpha)}g^{\alpha/(p+\alpha)}
\Bigl[e^{(\alpha/p)\log(1/\alpha)}\bigl(1+(n+1)c_0\alpha\bigr)+(n+1)c_1\alpha\Bigr].
\tag{5.7}
$$

**Proof.** (5.4) is Proposition 6; (5.5) follows from (5.4) and (1.2) exactly as in Step 2 of Theorem 1. (5.6) is Proposition 7; (5.7) is (5.6) multiplied by $c(\alpha,p;\kappa,g)$ using (1.2). $\square$

**Explicit constants in $d=1,2,3$.** $\omega_1=2$, $\omega_2=\pi$, $\omega_3=4\pi/3$; hence
$$
C_1=2\Bigl(1+\frac2\pi\Bigr)=3.2732395447\ldots,\quad
C_2=2\Bigl(1+\frac14\Bigr)=2.5,\quad
C_3=2\Bigl(1+\frac{2}{9\pi}\Bigr)=2.1414710605\ldots\ .
$$
For $d=1,p=2$: $K=6.5573405429\ldots$; at $\alpha=0.05$,
$C(\alpha,p)=1.121498\ldots$, giving $E_n\ge0.955740\ldots$ from the first bound and $E_n\ge0.932429\ldots$ from the simplified bound, while the leading term is $1+\frac{\alpha}{2}\log\frac1\alpha=1.074893\ldots$.
For the $d=1$ Hermite family and $p=2$, the explicit constants are
$c_0=1.34922743\ldots$ ($n=0,1$), $c_0=1.62583713\ldots$ ($n=2$),
$c_1=0.5,\,1.5,\,2.5$ ($n=0,1,2$).

### Corollary 8 (fixed-index clustering at $\kappa$)

For every $\varepsilon>0$ and every $N\in\mathbb N_0$ there is $\alpha_0=\alpha_0(N,\varepsilon,d,p,\kappa,g)>0$ such that for all $0<\alpha<\alpha_0$,
$$
\kappa-\varepsilon\ \le\ E_0(\alpha,p;\kappa,g)\le\cdots\le E_N(\alpha,p;\kappa,g)\le\kappa+\varepsilon .
$$
Hence at least $N+1$ eigenvalues of $H_{\mathrm O}(\alpha,p;\kappa,g)$ lie in $[\kappa-\varepsilon,\kappa+\varepsilon]$; equivalently, $\kappa$ is a diagonal limit of the eigenvalue family in the sense that $E_n(\alpha,p;\kappa,g)\to\kappa$ for every fixed $n$. This is a statement about fixed indices only: the sets $\sigma(H_{\mathrm O}(\alpha,p;\kappa,g))=\{E_n(\alpha,p;\kappa,g):n\ge0\}$ do not collapse as sets. Indeed, if $N_\alpha(E):=\#\{n:E_n(\alpha,p;\kappa,g)\le E\}$ is the eigenvalue counting function, then

* for every fixed $E>\kappa$ one has $N_\alpha(E)\to\infty$ as $\alpha\downarrow0$ (given any $N$, Theorem 1 gives $E_N(\alpha)<E$ for all sufficiently small $\alpha$, hence $N_\alpha(E)\ge N+1$);
* for every fixed $E<\kappa$ one has $N_\alpha(E)=0$ for all sufficiently small $\alpha$ (by the lower bound (5.5): $E_0(\alpha,p;\kappa,g)>E$ eventually).

So the eigenvalue count spreads over $[\kappa,\infty)$ while every fixed index converges to $\kappa$. (Whether eigenvalues accumulate at each individual point of $(\kappa,\infty)$ is not claimed here.)

**Proof.** The first display is immediate from $\lim_{\alpha\downarrow0}E_n(\alpha,p;\kappa,g)=\kappa$ for $n=0,\dots,N$ and the ordering of eigenvalues; the two bullet points are proved as indicated. $\square$

---

## 6. Remarks and scope

1. **What the theorem says about the archived open point.** Archived Part V §7.4 asked for a rigorous asymptotic analysis of the limit $\alpha\to0^+$ of $H_{\mathrm O}(\alpha,p;\kappa,g)$ and reported numerical evidence of eigenvalues clustering near $\kappa$ rather than near the spectrum of $\kappa I+g|x|^p$. Theorem 1 proves that clustering occurs exactly at $\kappa$ for every fixed eigenvalue index $n$ and every $d\ge1$, $p>0$, $\kappa,g>0$, and identifies the leading deviation: $E_n(\alpha,p;\kappa,g)-\kappa\sim\kappa\frac{\alpha}{p}\log\frac1\alpha$ (positive and independent of $g$ and $n$). It does not say that the whole spectrum converges to $\kappa$; Corollary 8 records the precise fixed-index statement and the Weyl-law behaviour for growing indices.
2. **Why $\alpha\log(1/\alpha)$ and not $O(\alpha)$.** The term comes from the sharp weighted AM–GM constant $C(\alpha,p)=(p/\alpha)^{\alpha/(p+\alpha)}+(\alpha/p)^{p/(p+\alpha)}=1+\frac{\alpha}{p}\log\frac1\alpha+O(\alpha)$ multiplied by the fact that the scale-invariant product $(K_\alpha^pB^\alpha)^{1/(p+\alpha)}$ stays $\ge e^{-O(\alpha)}$. The lower and upper bounds (5.4) and (5.6) have the same coefficient $\frac{\alpha}{p}\log\frac1\alpha$; the remaining $O(\alpha)$ terms differ, so the sharp value of the $O(\alpha)$ constant is not claimed here.
3. **Role of the constants.** $K$ is explicit but far from optimal (numerically $\nu_s/(C_d s^\beta B^\gamma)\le0.376$ on Gaussian test grids). The qualitative content of Theorem 1 is insensitive to $K$; only the explicit $O(\alpha)$ constant in (5.4) depends on it. The upper bound constants $c_0,c_1$ depend on the chosen orthonormal family; Hermite functions make them finite and explicitly computable (they are explicit integrals (4.1)–(4.2)).
4. **Hypotheses.** $d\ge1$, $p>0$, $\kappa,g>0$ are arbitrary; no relation between $p$ and $d$ is assumed anywhere (contrast with the fractional Hardy/Coulomb thresholds of archived Part V, which need $\alpha<d$). The order $\alpha$ is restricted to $(0,1]$ in the explicit bounds (5.4)–(5.7); the asymptotic theorem concerns $\alpha\downarrow0$ only and says nothing about $\alpha\to2$ (archived continuity result) or about non-homogeneous potentials.
5. **Non-claims.** No claim of literature priority. No assertion about time-dependent or fractional-in-time models, nor about physical interpretation of spatial fractional operators; this is a statement about the self-adjoint spectral problem $H_{\mathrm O}(\alpha,p;\kappa,g)$ only. The numerical checks corroborate but do not replace the proofs.

---

## 7. Numerical verification (`verify.py`, output in `verification_output.txt`)

`verify.py` is deterministic (no random numbers) and ends with `ALL CHECKS PASSED` (151 individual checks). It checks:

1. **Constants** (§1 of output): $\omega_d$ and $C_d$ for $d=1,2,3$ against exact closed forms; $K(d,p)$ table; the weighted AM–GM formula (0.3) against a direct one-dimensional minimisation over $t=b/a$; and $C(\alpha,p)\ge(p/\alpha)^{\alpha/(p+\alpha)}$.
2. **Lemma 1** on 540 exact Gaussian cases ($d=1,2,3$; $p\in\{0.25,0.5,1,2,4,8\}$; $\varepsilon,s$ grids): using the exact identities $\nu_s=P(d/2,\varepsilon^2s^2)$ (regularised lower incomplete gamma), $B=\frac{\Gamma((d+p)/2)}{\Gamma(d/2)}\varepsilon^p$; all pass with maximum ratio $\nu_s/(C_ds^\beta B^\gamma)=0.375586\le1$.
3. **Lemma 2** on exact Gaussians: $L=-\log\varepsilon+\frac12\psi(d/2)$ and $pL+\log B\ge-K$ with minimum margin $1.924453>0$; **Lemma 3** (Jensen): exact Gaussian values (margin $\ge0$) and a heavy-tailed Cauchy-type function $f(x)\propto(1+x^2)^{-2.2/2}$ with numerical quadrature ($\log K_\alpha-\alpha L>0$ for $\alpha=0.05,0.2,0.5,1$).
4. **Lower-bound chain** on 345 exact Gaussian cases ($d=1,2,3$, $p=0.5,1,2,4$, $\alpha=0.6,0.3,0.1,0.05,0.02,0.01<\min(1,p)$): $A+B\ge C(\alpha,p)(A^pB^\alpha)^{1/(p+\alpha)}\ge C(\alpha,p)e^{-\alpha K/(p+\alpha)}\ge e^{\frac{\alpha}{p+\alpha}(\log\frac p\alpha-K)}$ with minimum margin $4.4\cdot10^{-7}$.
5. **Hermite family** ($d=1$): orthonormality and the Fourier law $\widehat\varphi_j(\xi)=(-i)^j\varphi_j(\xi)$ verified to $10^{-11}$; the constants $c_0,c_1$ of (4.1)–(4.2) computed; and $|K^{(\alpha)}_{jk}-\delta_{jk}|\le\alpha c_0$ verified for $n=0,1,2$, $\alpha\in\{0.8,0.4,0.1,0.03\}$ (maximum ratio $0.703873\le1$).
6. **Upper-bound theorem** (Proposition 7) for $d=1,p=2$, $n=0,1,2$, $\alpha\in\{0.5,0.25,0.1,0.05,0.02\}$: the exact $3\times3$ Hermite Ritz values satisfy the explicit bound (5.6) and match $1+\frac{\alpha}{p}\log\frac1\alpha+O(\alpha)$ (the residual divided by $\alpha$ stays in $[-0.46,2.83]$ and stabilises as $\alpha\downarrow0$: e.g. for $n=0$: $-0.202,-0.343,-0.421,-0.444,-0.460$).
7. **Full Fourier-box diagonalisation** of $H_{\mathrm O}(\alpha,p;1,1)$ ($d=1$, $p=2$ and $p=1$, $\alpha=0.2,0.1,0.05$; boxes $L=40,80,120$ at fixed $dx=0.05$, eigenvalues $E_0,E_1,E_2$ extrapolated quadratically in $1/L$): for $p=2$ the extrapolated ground energies are $1.080677,\ 1.069275,\ 1.050566$ at $\alpha=0.2,0.1,0.05$, all inside the explicit bounds (5.4)/(5.6), all satisfying $|E_n-1-\frac{\alpha}{p}\log\frac1\alpha|\le3\alpha$, and $(E_0-1)/(\frac{\alpha}{2}\log\frac1\alpha)$ increases toward $1$ ($0.501$ at $\alpha=0.2$, $0.675$ at $\alpha=0.05$, consistent with the $1-1/\log(1/\alpha)$ approach predicted by the $-0.5\alpha$ subleading term). The same pattern holds for $p=1$ ($E_0^{\rm extrap}=1.206365,\ 1.165627,\ 1.113350$). A grid refinement $dx:0.05\to0.025$ at fixed $L=40$ changes $E_0$ by less than $10^{-6}$.
8. **Archived scaling law** (1.2) at $(\alpha,p)=(0.4,2)$, $(\kappa,g)=(2,3)$: the ratio $E_0(2,3)/E_0(1,1)$ equals $c=\kappa^{p/(p+\alpha)}g^{\alpha/(p+\alpha)}=2.139826\ldots$ to relative error $2.8\cdot10^{-3},1.0\cdot10^{-3},3.9\cdot10^{-4}$ at $L=40,80,160$, and the $1/L$ Richardson extrapolation gives relative error $2.6\cdot10^{-4}$.

Numerical values in this section are finite-box approximations to the continuum eigenvalues; they are reported as corroboration of the proved inequalities, not as inputs to the proofs.

---

## 8. Sources

See `references.md`: it separates (i) the archived Part V inputs quoted from `smy3ieoz7/m8`, (ii) classical tools used (Plancherel/Fourier, Hermite functions, Jensen, layer-cake, min–max, elementary matrix inequalities), and (iii) the statements proved in this report.
