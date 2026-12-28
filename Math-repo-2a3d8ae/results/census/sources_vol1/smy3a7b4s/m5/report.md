# Thermodynamics of linear fractional viscoelastic contact friction

**Swarm:** `smy3a7b4s`, member `m5` (direction d2).  
**Scope.** Tangential contact of unit area under prescribed slip $\varepsilon(t)$ with tangential traction $\sigma(t)$ given by a causal linear hereditary law. We treat the constitutive/thermodynamic side of fractional contact friction: cycle work, loss and storage moduli, positive-real criteria, free energy, exact fractional models (springpot, fractional Kelvin–Voigt, fractional Maxwell/Zener), and exact hysteresis ingredients. Set-valued dry Coulomb inclusions, rate-and-state friction, identifiability and time discretization are deliberately left to the other swarm directions.

All notation is on $(0,\infty)$:
\[
(f*g)(t)=\int_0^t f(t-s)g(s)\,ds,\qquad
\widehat f(p)=\int_0^\infty e^{-pt}f(t)\,dt\ \ (\Re p>0),
\qquad h_\gamma(t)=\frac{t^{\gamma-1}}{\Gamma(\gamma)}\ (\gamma>0).
\]
The standing constitutive law is the Boltzmann–Volterra (Sonine-type) relation
\[
\sigma(t)=\int_0^\infty G(\tau)\,\dot\varepsilon(t-\tau)\,d\tau=(G*\dot\varepsilon)(t),
\tag{0.1}
\]
with relaxation modulus $G\in L^1_{\rm loc}(0,\infty)$ (or power-type kernels handled by Abel damping below) and a strain history quiescent in the past. For a Sonine pair $(\kappa,k)\in\mathcal L_1$ and the Caputo law $\sigma=c\,{}^CD_k\varepsilon$, one has $G=ck$, $\widehat G(p)=c\,p^{-1}\widehat\kappa(p)^{-1}$; thus the present framework applies directly to fractional contact laws. We use the accepted Sonine/passivity inputs of `.ultramath/smy38lic5/m8/report.md` (P73-8), in particular its Theorem 1 and Theorem 3, and the positive non-CM pair of `.ultramath/smy38lic5/m5/report.md` (P73-5); they are cited where used and are not claimed as new here.

**Summary of results proved here.**
1. **Exact periodic cycle-work theorem** (Theorem 2.1): for $G\in L^1$ and $T$-periodic $\varepsilon\in H^1$,
   \[
   W_T(\varepsilon):=\int_0^T\sigma(t)\dot\varepsilon(t)\,dt
   =4\pi\sum_{n=1}^{\infty}n\,E''(n\omega)\,|\varepsilon_n|^2,\qquad \omega=\frac{2\pi}{T},
   \]
   with $E(i\omega)=E'(\omega)+iE''(\omega)$ the complex modulus. Hence loss passivity on all smooth cycles is equivalent to $E''\ge0$ everywhere. The harmonic formula $W=\pi A^2E''(\omega)$ is the one-harmonic case.
2. **Two distinct positive-real criteria and a new separating kernel** (Section 3): work passivity is positive realness of $\widehat G$ (equivalently $C_G=\Re\widehat G(i\cdot)\ge0$), while storage positivity $E'\ge0$ is nonnegativity of $\Re E(i\cdot)$. These criteria are **incomparable on positive kernels**. P73-8 gave the direction $E'\ge0$ and $E''<0$ (uniform density). We prove the reverse direction by an explicit compactly supported positive kernel
   \[
   G_*(t)=2(1-t)\mathbf1_{[0,1]}+(t-1)\mathbf1_{[1,2]}+(3-t)\mathbf1_{[2,3]},
   \]
   the autocorrelation of $\mathbf1_{[0,1]}+\mathbf1_{[2,3]}$: $C_{G_*}(\omega)=8\sin^2(\omega/2)\cos^2\omega/\omega^2\ge0$ for all $\omega$, yet at $\omega_0=2\pi/3$
   \[
   E'_{G_*}(\omega_0)=2-\frac{15\sqrt3}{4\pi}<0,\qquad E''_{G_*}(\omega_0)=\frac{9}{4\pi}>0.
   \]
   Thus a positive (even normalized) relaxation kernel can be work-passive on every cycle yet have negative "apparent stored modulus" $E'$ at a frequency. This fills the gap listed in P73-8 §9.2 item 3. Consequently $E'$ is **not** a generally valid stored-energy density away from the CM/Maxwell class.
3. **Free energy and dissipation** (Section 4): for a completely monotone (Maxwell–Wiechert) kernel $G(t)=\int e^{-rt}\mu(dr)$ the internal variables $q_r$ obeying $\dot q_r+r q_r=\dot\varepsilon$ give the exact identities
   \[
   \Psi(t)=\frac12\int q_r^2\,\mu(dr)\ge0,\qquad
   \dot\Psi=\sigma\dot\varepsilon-D,\qquad D=\int r\,q_r^2\,\mu(dr)\ge0.
   \]
   For the springpot this yields an explicit continuum free energy and the harmonic identities $\langle\Psi\rangle=\frac{A^2}{4}E'(\omega)$, $\langle D\rangle=\frac{A^2}{2}\omega E''(\omega)=\langle\sigma\dot\varepsilon\rangle$. We prove that a finite-dimensional **inertia-free detailed-balance** realization forces $G$ to be CM (Theorem 4.3), while allowing inertia permits non-CM passive dissipative kernels: the damped oscillator $\widehat G(p)=p/(p^2+p+1)$ has an explicit positive free energy and dissipation yet its relaxation kernel changes sign (Proposition 4.4). We also prove that every continuous work-passive $G$ admits a lossless conservative positive-energy realization via Bochner's theorem (Proposition 4.5); thus passivity alone does not distinguish dissipative from conservative internal realizations.
4. **Kramers–Kronig moment sum rules** (Proposition 5.1), including
   \[
   \int_0^\infty\frac{E''(\omega)}{\omega}\,d\omega=\frac{\pi}{2}\big(G(0+)-G(\infty)\big),
   \qquad
   \int_0^\infty\frac{E'(\omega)-G(\infty)}{\omega^2}\,d\omega
   =\frac{\pi}{2}\int_0^\infty\big(G(t)-G(\infty)\big)\,dt .
   \]
   For the fractional Zener/Maxwell modulus $E(p)=E_\infty+E_1(\tau p)^\alpha/(1+(\tau p)^\alpha)$ we obtain the exact frequency- and order-independent identity
   $\int_0^\infty E''(\omega)\,\omega^{-1}d\omega=\pi E_1/2$.
5. **Exact fractional models** (Section 5): storage/loss moduli, loss-tangent monotonicity, and exact peak laws for fractional Kelvin–Voigt and Zener; in particular for fractional Zener with $E_0=E_\infty+E_1$,
   \[
   \max_{\omega>0}E''(\omega)=\frac{E_1}{2}\tan\frac{\pi\alpha}{4}\quad\text{at }\omega=1/\tau,
   \qquad
   \max_{\omega>0}\frac{E''(\omega)}{E'(\omega)}
   =\frac{E_1\sin(\pi\alpha/2)}{2\sqrt{E_\infty E_0}+(E_\infty+E_0)\cos(\pi\alpha/2)}
   \quad\text{at }\rho=\sqrt{E_\infty/E_0},
   \]
   with $\rho=(\omega\tau)^\alpha$, and both maxima are strictly increasing in $\alpha\in(0,1]$.
6. **Non-sinusoidal hysteresis** (Section 6): for the springpot $G=ch_{1-\alpha}$ under a periodic triangular slip of amplitude $A$ and period $T$,
   \[
   W_T^{\rm tri}
   =\frac{64A^2c}{\pi^3}\sin\frac{\pi\alpha}{2}\,
   \Big(\frac{2\pi}{T}\Big)^\alpha
   \big(1-2^{\alpha-3}\big)\zeta(3-\alpha),
   \]
   exact; at $\alpha=1$ it reduces to the Newtonian dashpot value $16A^2c/T$, and as $\alpha\downarrow0$ it tends to $0$. For a finite monotone ramp $\varepsilon(t)=vt$ on $[0,T]$ the dissipated work is exactly $cv^2T^{2-\alpha}/\Gamma(3-\alpha)$.
7. Explicit separations, a counterexample table, and open problems (Section 7). All exact formulas are checked symbolically/numerically in `verify.py` with saved output `verify_output.txt`.

---

## 1. Definitions, function spaces, and standing inputs

### 1.1 Causal contact law and complex modulus

Let $G\in L^1_{\rm loc}(0,\infty)$ be real. For a strain (slip) history $\varepsilon$ with $\dot\varepsilon\in L^1_{\rm loc}$ and quiescent past, define $\sigma$ by (0.1). For $G\in L^1(0,\infty)$ put
\[
\widehat G(p)=\int_0^\infty e^{-pt}G(t)\,dt\quad(\Re p>0),\qquad
E(p):=p\widehat G(p),\qquad E(i\omega)=E'(\omega)+iE''(\omega)\quad(\omega>0).
\]
Equivalently, with the cosine and sine transforms
\[
C_G(\omega):=\int_0^\infty G(t)\cos(\omega t)\,dt,\qquad
S_G(\omega):=\int_0^\infty G(t)\sin(\omega t)\,dt,
\]
one has $\widehat G(i\omega)=C_G(\omega)-iS_G(\omega)$ and therefore
\[
E'(\omega)=\omega S_G(\omega),\qquad
E''(\omega)=\omega C_G(\omega).
\tag{1.1}
\]
$E'$ is the storage modulus and $E''$ the loss modulus. For power-type kernels not in $L^1(0,\infty)$ (such as the springpot below) these formulas are understood as Abel boundary values
\[
\widehat G(i\omega)=\lim_{\varepsilon\downarrow0}\widehat G(\varepsilon+i\omega),
\]
and the damped kernels $G_\varepsilon(t)=e^{-\varepsilon t}G(t)$ belong to $L^1(0,\infty)$ for $\varepsilon>0$.

A relaxation modulus $G$ is **completely monotone** (CM) if $(-1)^jG^{(j)}(t)\ge0$ for all $j\ge0$, $t>0$. By Bernstein's theorem (used as a classical tool), under the standard exponential-order conventions this is equivalent to
\[
G(t)=\int_{[0,\infty)}e^{-rt}\,\mu(dr)
\tag{1.2}
\]
for a positive Borel measure $\mu$ (allowing an atom at $r=0$, the equilibrium modulus $G_\infty=\mu(\{0\})$). A **Maxwell–Wiechert** relaxation spectrum is precisely such a positive measure; a Sonine power kernel is CM:
\[
h_{1-\alpha}(t)=\frac{t^{-\alpha}}{\Gamma(1-\alpha)}
=\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty r^{\alpha-1}e^{-rt}\,dr,
\qquad0<\alpha<1.
\tag{1.3}
\]

### 1.2 Work, cycles, and passivity criteria

For real $u\in C_c^\infty(\mathbb R)$, let $G_R=G\mathbf1_{(0,\infty)}$ and
\[
Q_G(u):=\int_{\mathbb R}u(t)(G_R*u)(t)\,dt.
\]
P73-8 Theorem 1 proves (for $G\in L^1(0,\infty)$) that
\[
Q_G(u)=\frac{1}{2\pi}\int_{\mathbb R}C_G(\omega)\,|\widehat u(\omega)|^2\,d\omega,\qquad
Q_G\ge0\ \Longrightarrow\ C_G(\omega)\ge0\ \forall\omega,
\tag{1.4}
\]
and conversely $C_G\ge0$ implies $Q_G\ge0$; P73-8 also gives an Abel-damping extension for power-type kernels. We call a kernel **work-passive** if $Q_G(u)\ge0$ for all real $u\in C_c^\infty(\mathbb R)$ (equivalently, by (1.4) and (1.1), if $C_G\ge0$ everywhere when $G\in L^1$). We call it **storage-positive** if $E'(\omega)\ge0$ for all $\omega>0$, and **strictly passive on cycles** if $W_T(\varepsilon)>0$ for every nonconstant smooth $T$-periodic $\varepsilon$.

In accordance with virtual work in frictional contact, $\int_0^T\sigma(t)\dot\varepsilon(t)\,dt$ is the energy dissipated per unit area over one cycle of the slip history. The two conditions $E'\ge0$ and $E''\ge0$ are traditionally stated together as "thermodynamic admissibility"; one of the points of this report is that they are logically independent and have different physical meanings (Section 3).

### 1.3 Periodic steady state

Let $T>0$, $\omega=2\pi/T$, and let $\varepsilon\in H^1(\mathbb T_T)$ be real periodic with Fourier series
\[
\varepsilon(t)=\sum_{n\in\mathbb Z}\varepsilon_n e^{in\omega t},\qquad
\varepsilon_{-n}=\overline{\varepsilon_n},\qquad
u(t)=\dot\varepsilon(t)=\sum_{n\in\mathbb Z}u_n e^{in\omega t},\quad u_n=in\omega\varepsilon_n,\quad u_0=0.
\]
For $G\in L^1(0,\infty)$ define the periodic steady-state traction
\[
\sigma(t):=\int_0^\infty G(\tau)u(t-\tau)\,d\tau.
\tag{1.5}
\]
Since $G\in L^1$ and $u\in L^2(\mathbb T_T)$, this is in $L^2(\mathbb T_T)$ and periodic; its Fourier coefficients satisfy
\[
\sigma_n=\widehat G(in\omega)u_n\quad(n\ne0),\qquad \sigma_0=0.
\tag{1.6}
\]
Indeed $(1/T)\int_0^Tu(t-\tau)e^{-in\omega t}dt=u_n e^{-in\omega\tau}$.

---

## 2. Exact cycle thermodynamics

### 2.1 The Fourier cycle-work theorem

**Theorem 2.1 (cycle work).** Let $G\in L^1(0,\infty)$ be real, $T>0$, $\omega=2\pi/T$. For every real $T$-periodic $\varepsilon\in H^1$ with periodic steady-state traction (1.5),
\[
\boxed{\;
W_T(\varepsilon):=\int_0^T\sigma(t)\dot\varepsilon(t)\,dt
=4\pi\sum_{n=1}^{\infty}n\,E''(n\omega)\,|\varepsilon_n|^2.
\;}
\tag{2.1}
\]
Equivalently, if $\varepsilon(t)=a_0+\sum_{n\ge1}\big(a_n\cos n\omega t+b_n\sin n\omega t\big)$, then
\[
W_T(\varepsilon)=\pi\sum_{n=1}^{\infty}n\,E''(n\omega)\big(a_n^2+b_n^2\big).
\tag{2.2}
\]

**Proof.** Since multiplication by $\widehat G(in\omega)$ is bounded on $\ell^2$ and $u\in L^2$, Plancherel on $[0,T]$ gives
\[
W_T=\int_0^T\sigma\,\overline u\,dt=T\sum_{n\in\mathbb Z}\sigma_n\overline{u_n}.
\]
Because $\sigma,u$ are real, pair $n$ and $-n$. For $n\ge1$,
\[
\sigma_n\overline{u_n}+\sigma_{-n}\overline{u_{-n}}
=2\Re\!\big(\sigma_n\overline{u_n}\big).
\]
Since $\sigma_n=\widehat G(in\omega)u_n$, this equals
\[
2\Re\big(\widehat G(in\omega)u_n\overline{u_n}\big)
=2|u_n|^2\Re\widehat G(in\omega)
=2(n\omega)^2|\varepsilon_n|^2 C_G(n\omega).
\]
Since $E''(n\omega)=n\omega\,C_G(n\omega)$, this equals $2n\omega E''(n\omega)|\varepsilon_n|^2$. Summing over $n\ge1$ and using $T\omega=2\pi$ gives (2.1). The series converges absolutely because $\sigma,u\in L^2(\mathbb T_T)$ and $\sum|\sigma_n||u_n|\le\|\sigma\|_2\|u\|_2$. Formula (2.2) follows from $|\varepsilon_n|^2=(a_n^2+b_n^2)/4$ for $n\ge1$. $\square$

### 2.2 Equivalent loss-passivity criteria

**Corollary 2.2 (cycle passivity $\Longleftrightarrow$ $E''\ge0$).** For $G\in L^1(0,\infty)$ the following are equivalent:
(i) $W_T(\varepsilon)\ge0$ for every $T>0$ and every real $T$-periodic trigonometric polynomial $\varepsilon$;
(ii) $E''(\omega)=\omega C_G(\omega)\ge0$ for all $\omega>0$;
(iii) $C_G(\omega)\ge0$ for all $\omega\ge0$;
(iv) $Q_G(u)\ge0$ for all real $u\in C_c^\infty(\mathbb R)$.
Moreover, for a nonconstant trigonometric polynomial $\varepsilon$, $W_T(\varepsilon)>0$ if and only if some harmonic $n$ with $|\varepsilon_n|>0$ satisfies $C_G(n\omega)>0$; in particular, if $C_G\ge0$ and $C_G$ is not identically zero on the frequency set $\{n\omega:n\ge1,\ \varepsilon_n\ne0\}$, then $W_T(\varepsilon)>0$.

**Proof.** (ii)$\Leftrightarrow$(iii) is (1.1). (iii)$\Leftrightarrow$(iv) is P73-8 Theorem 1. (iii)$\Rightarrow$(i) and the positivity criterion follow immediately from (2.1). Conversely, if $E''(\omega_0)<0$, continuity of $C_G$ (Riemann–Lebesgue, $G\in L^1$) gives a neighbourhood on which $E''<0$; choose $\omega$ there, $T=2\pi/\omega$, and $\varepsilon(t)=A\cos(\omega t)$, for which (2.1) gives $W_T=\pi A^2E''(\omega)<0$. $\square$

**Corollary 2.3 (harmonic traction–strain ellipse).** For the forcing $\varepsilon(t)=A\cos(\omega t)$ ($A>0$), the steady-state traction is
\[
\sigma(t)=A\big(E'(\omega)\cos(\omega t)-E''(\omega)\sin(\omega t)\big).
\tag{2.3}
\]
The parametric curve $(\varepsilon(t),\sigma(t))$ in the traction–slip plane is an ellipse of signed area
\[
W_T=\pi A^2 E''(\omega),
\tag{2.4}
\]
and average dissipated power $\omega A^2E''(\omega)/2$. Its semiaxes are determined by $E',E''$; for a springpot $E''/E'=\tan(\pi\alpha/2)$ is frequency-independent, so the ellipse has fixed aspect ratio at all frequencies.

**Proof.** Insert $\varepsilon=A(e^{i\omega t}+e^{-i\omega t})/2$ into (1.6) and use $E(i\omega)=\omega S+i\omega C$. Then $\sigma_n=E(in\omega)\varepsilon_n$ for $n=1$ and the conjugate for $n=-1$; taking real parts gives (2.3). The area of the ellipse is $\int_0^{2\pi/\omega}\sigma\dot\varepsilon\,dt=\pi A^2E''(\omega)$ by Theorem 2.1. $\square$

### 2.3 Power-type extension of the cycle theorem

The springpot kernel $G=ch_{1-\alpha}$ is not in $L^1(0,\infty)$. We need the periodic formula for it in Section 6.

**Proposition 2.5 (Abel extension).** Let $0<\alpha<1$, $c>0$, $G=c\,h_{1-\alpha}$, and let $\varepsilon$ be a real $T$-periodic $H^1$ function with Fourier coefficients $\varepsilon_n$ satisfying
\[
\sum_{n=1}^{\infty}n^{1+\alpha}|\varepsilon_n|^2<\infty.
\tag{2.5}
\]
Then the periodic steady-state traction exists in the Abel (equivalently $L^2$-limit) sense and
\[
W_T(\varepsilon)=4\pi c\sin\frac{\pi\alpha}{2}\sum_{n=1}^{\infty}n^{1+\alpha}\omega^\alpha\,|\varepsilon_n|^2
=4\pi c\sin\frac{\pi\alpha}{2}\,\omega^\alpha\sum_{n=1}^{\infty}n^{1+\alpha}|\varepsilon_n|^2.
\tag{2.6}
\]
In particular, Theorem 2.1 holds for $G=c h_{1-\alpha}$ with $E''(\omega)=c\omega^\alpha\sin(\pi\alpha/2)$.

**Proof.** Put $G_\varepsilon(t)=e^{-\varepsilon t}G(t)\in L^1(0,\infty)$ for $\varepsilon>0$. Then
\[
\widehat{G_\varepsilon}(p)=c(p+\varepsilon)^{\alpha-1}.
\]
Let $\sigma_\varepsilon=G_\varepsilon*u$ be the periodic steady state of Theorem 2.1. For $n\ge1$,
\[
|\widehat{G_\varepsilon}(in\omega)|\le c|n\omega|^{\alpha-1},
\]
so
\[
|\sigma_{\varepsilon,n}|^2\le c^2|n\omega|^{2\alpha-2}|u_n|^2
=c^2 n^{2\alpha}\omega^{2\alpha}|\varepsilon_n|^2.
\]
Since $2\alpha<1+\alpha$ for $\alpha<1$, (2.5) implies
$\sum_n|\sigma_{\varepsilon,n}|^2\le C\sum n^{1+\alpha}|\varepsilon_n|^2<\infty$
uniformly in $\varepsilon$. Thus $\sigma_\varepsilon\to\sigma$ in $L^2(\mathbb T_T)$ and $W_T(G_\varepsilon)\to W_T(G)$ (as the pairing of $L^2$ functions). For each fixed $\varepsilon>0$, Theorem 2.1 gives
\[
W_T(G_\varepsilon)=4\pi\sum_{n\ge1}n\,E_\varepsilon''(n\omega)|\varepsilon_n|^2,
\qquad
E_\varepsilon(in\omega)=(in\omega)c(\varepsilon+in\omega)^{\alpha-1}.
\]
As $\varepsilon\downarrow0$, $E_\varepsilon''(n\omega)\to c(n\omega)^\alpha\sin(\pi\alpha/2)$. Moreover
\[
|E_\varepsilon''(n\omega)|\le |E_\varepsilon(in\omega)|\le c(n\omega)^\alpha,
\]
so the summand is dominated by $c\,n(n\omega)^\alpha|\varepsilon_n|^2=c\omega^\alpha n^{1+\alpha}|\varepsilon_n|^2$, summable by (2.5). Dominated convergence gives (2.6). $\square$

*Remark 2.6.* The condition (2.5) is satisfied by every $C^2$ periodic function: two integrations by parts give $\varepsilon_n=O(n^{-2})$, hence $n^{1+\alpha}|\varepsilon_n|^2=O(n^{\alpha-3})$, summable since $\alpha<2$. If $\varepsilon\in C^{2+\delta}$ ($\delta>0$), the sharper bound $\varepsilon_n=O(n^{-2-\delta})$ holds. Although the triangular wave below is not $C^2$, its explicit Fourier series gives the same $|\varepsilon_n|=O(n^{-2})$ bound, so (2.5) holds for it as well.

---

## 3. Two positive-real criteria and their incomparability on positive kernels

### 3.1 Positive-real functions and the two criteria

Recall that a real-valued function $f$ analytic in the open right half-plane $\mathbb C_+$ is **positive real** (PR) if $\Re f(p)\ge0$ for all $p\in\mathbb C_+$.

**Proposition 3.1 (loss passivity $\leftrightarrow$ $\widehat G$ positive real).** Let $G\in L^1(0,\infty)$ be real. Then $\widehat G\in H^\infty(\mathbb C_+)$ with continuous boundary values $\widehat G(i\omega)=C_G(\omega)-iS_G(\omega)$ and $\widehat G(i\cdot)\in C_0(\mathbb R)$. The following are equivalent:
(i) $C_G(\omega)\ge0$ for all $\omega\in\mathbb R$;
(ii) $\Re\widehat G(p)\ge0$ for all $p\in\mathbb C_+$ (i.e. $\widehat G$ is positive real);
(iii) $G$ is work-passive.
Moreover, if (i) holds then the Poisson representation holds in $\mathbb C_+$:
\[
\widehat G(p)=\frac1\pi\int_{-\infty}^{\infty}\frac{\Re p}{(\Re p)^2+(\Im p-s)^2}\,\widehat G(is)\,ds,
\tag{3.1}
\]
with the integral converging absolutely and its real part nonnegative.

**Proof.** Since $G\in L^1$, $\widehat G$ is bounded and analytic in $\mathbb C_+$, and continuous on the imaginary axis with boundary values $C_G-iS_G$ vanishing at infinity by Riemann–Lebesgue. Poisson's formula for bounded analytic functions in a half-plane gives (3.1) (one can also verify it by taking the inverse Fourier transform of the boundary function, which is $G(t)\mathbf1_{t>0}$, and convolving with the Poisson kernel). Taking real parts yields (i)$\Rightarrow$(ii). Conversely, if $\Re\widehat G(p)\ge0$ in $\mathbb C_+$, then by Fatou's theorem the nontangential boundary value satisfies $\Re\widehat G(i\omega)\ge0$ for almost every $\omega$; since $C_G$ is continuous, it is nonnegative everywhere. (ii)$\Leftrightarrow$(iii) is P73-8 Theorem 1 (or (1.4)). $\square$

**Proposition 3.2 (storage positivity and positive-realness of $E$).** Suppose $G\in L^1(0,\infty)$ is of bounded variation on compact subsets of $(0,\infty)$ with finite right limit $G(0+)$ and $G'\in L^1(0,\infty)$ (distributional derivative). Then $E(p)=p\widehat G(p)=G(0+)+\widehat{G'}(p)$ is bounded analytic in $\mathbb C_+$ with continuous boundary value $E(i\omega)=E'(\omega)+iE''(\omega)$. Consequently
\[
E'(\omega)\ge0\ \forall\omega>0\quad\Longleftrightarrow\quad E\text{ is positive real in }\mathbb C_+.
\tag{3.2}
\]
For a general locally integrable kernel, storage positivity is by definition the boundary condition $\Re E(i\omega)\ge0$; when $E$ belongs to the Herglotz class, it is equivalent to $\Re E(p)\ge0$ in $\mathbb C_+$.

**Proof.** Integration by parts gives $p\widehat G(p)=G(0+)+\widehat{G'}(p)$; since $G'\in L^1$, $E$ is bounded analytic with continuous boundary values and $E(i\omega)=E'+iE''$. Poisson's formula as in Proposition 3.1 gives the equivalence. $\square$

**Remark 3.3.** The title "two positive-real criteria" refers to the pair $\widehat G$ (input = slip rate $u=\dot\varepsilon$, output = traction $\sigma$) and $E$ (input = slip $\varepsilon$, output = $\sigma$). They are different transfer functions: $E=p\widehat G$. The first is exactly work passivity. The second is a statement about the in-phase traction component, not directly about work. We now show that even for positive kernels neither implies the other.

### 3.2 The reverse separation: a positive work-passive kernel with negative storage modulus

P73-8 Example 7.1 gave the kernel $G_{\rm unif}=\mathbf1_{(0,1)}$, for which $E'(\omega)=1-\cos\omega\ge0$ and $E''(\omega)=\sin\omega<0$ on $(\pi,2\pi)$. We prove the opposite separation, which was left open in P73-8 §9.2.

**Theorem 3.4 (positive work-passive kernel with $E'<0$ somewhere).** Let $h(t)=\mathbf1_{[0,1]}(t)+\mathbf1_{[2,3]}(t)$ and let $G_*$ be its causal autocorrelation:
\[
G_*(t):=\int_{\mathbb R}h(s)h(s+t)\,ds\qquad(t\ge0).
\tag{3.3}
\]
Then
\[
G_*(t)=
\begin{cases}
2(1-t),&0\le t\le1,\\
t-1,&1\le t\le2,\\
3-t,&2\le t\le3,\\
0,&t\ge3.
\end{cases}
\tag{3.4}
\]
The kernel $G_*$ is continuous, nonnegative, compactly supported, belongs to $L^1(0,\infty)$, and $g_*:=G_*/2$ is a probability density on $(0,\infty)$. Its cosine and sine transforms are, for $\omega>0$,
\[
C_{G_*}(\omega)=\frac{8\sin^2(\omega/2)\cos^2\omega}{\omega^2}\ge0,
\tag{3.5}
\]
\[
S_{G_*}(\omega)=\frac{2\omega-3\sin\omega+2\sin(2\omega)-\sin(3\omega)}{\omega^2}.
\tag{3.6}
\]
Hence
\[
E''_{G_*}(\omega)=\omega C_{G_*}(\omega)
=\frac{8\sin^2(\omega/2)\cos^2\omega}{\omega}\ge0
\qquad(\omega>0),
\tag{3.7}
\]
so $G_*$ is work-passive on all compactly supported test histories and on every smooth periodic cycle. Nevertheless, at $\omega_0=2\pi/3$,
\[
C_{G_*}(\omega_0)=\frac{27}{8\pi^2}>0,\qquad
E''_{G_*}(\omega_0)=\frac{9}{4\pi}>0,
\tag{3.8}
\]
and
\[
\boxed{\;
S_{G_*}(\omega_0)=\frac{24\pi-45\sqrt3}{8\pi^2}<0,\qquad
E'_{G_*}(\omega_0)=\omega_0 S_{G_*}(\omega_0)
=2-\frac{15\sqrt3}{4\pi}<0.
\;}
\tag{3.9}
\]
The last inequality is equivalent to $8\pi<15\sqrt3$, whose square is $64\pi^2<675$; using $\pi<22/7$ gives $64\pi^2<64\cdot484/49=30976/49<675$.

**Proof.** (3.4): The autocorrelation of $\mathbf1_{[0,1]}$ with itself is $(1-t)_+$ and the same for $[2,3]$; the cross term $\int\mathbf1_{[0,1]}(s)\mathbf1_{[2,3]}(s+t)\,ds$ equals $t-1$ for $1\le t\le2$ and $3-t$ for $2\le t\le3$, while the reverse cross term vanishes for $t\ge0$. This gives (3.4); all assertions on positivity and support are immediate, $\int_0^3G_*(t)\,dt=\frac12(\int_{\mathbb R}G_*)=\frac12(\int h)^2=2$, so $g_*=G_*/2$ has integral $1$, and $G_*(1)=0<G_*(2)=1$ shows that $G_*$ is not nonincreasing, hence not CM.

Let $G_{*,e}(t):=G_*(|t|)$ be the even extension. Then $G_*(t)$ is the autocorrelation of $h$ for all real $t$ and
\[
\widehat{G_{*,e}}(\omega)=|\widehat h(\omega)|^2\ge0,
\qquad
\widehat h(\omega)=\int_0^3h(t)e^{-i\omega t}\,dt
=\frac{(1+e^{-2i\omega})(1-e^{-i\omega})}{i\omega}.
\]
Since $C_{G_*}(\omega)=\frac12\widehat{G_{*,e}}(\omega)$ by evenness,
\[
C_{G_*}(\omega)
=\frac12\,\frac{|1-e^{-i\omega}|^2|1+e^{-2i\omega}|^2}{\omega^2}
=\frac12\,\frac{(4\sin^2(\omega/2))(4\cos^2\omega)}{\omega^2}
=\frac{8\sin^2(\omega/2)\cos^2\omega}{\omega^2},
\]
which is (3.5) for $\omega\ne0$, and extends continuously to $\omega=0$ with value $2$. Direct integration of (3.4) against $\sin(\omega t)$ gives (3.6) (equivalently integrate by parts twice using the piecewise-linear form of $G_*$). At $\omega_0=2\pi/3$, $\sin\omega_0=\sqrt3/2$, $\sin2\omega_0=-\sqrt3/2$, $\sin3\omega_0=0$, so
\[
S_{G_*}(\omega_0)=\frac{\frac{4\pi}{3}-\frac{3\sqrt3}{2}-\sqrt3}{\frac{4\pi^2}{9}}
=\frac{9}{4\pi^2}\Big(\frac{4\pi}{3}-\frac{5\sqrt3}{2}\Big)
=\frac{3(8\pi-15\sqrt3)}{8\pi^2}.
\]
This is (3.9) after multiplying by $1/(?)$: indeed $3(8\pi-15\sqrt3)/(8\pi^2)=(24\pi-45\sqrt3)/(8\pi^2)$. And
\[
C_{G_*}(\omega_0)=\frac{8\cdot\frac34\cdot\frac14}{\frac{4\pi^2}{9}}
=\frac{27}{8\pi^2}>0,
\]
so $E''_{G_*}(\omega_0)=\frac{2\pi}{3}\frac{27}{8\pi^2}=\frac{9}{4\pi}>0$, and
\[
E'_{G_*}(\omega_0)=\frac{2\pi}{3}\cdot\frac{24\pi-45\sqrt3}{8\pi^2}
=\frac{2(8\pi-15\sqrt3)}{8\pi}=2-\frac{15\sqrt3}{4\pi}<0.
\]
Finally, (3.7) gives $C_{G_*}\ge0$, so P73-8 Theorem 1 or Theorem 2.1 proves work passivity and nonnegative cycle work. $\square$

**Corollary 3.5 (incomparability).** Define
\[
G_{\rm unif}(t)=\mathbf1_{(0,1)}(t),\qquad G_*(t)\text{ as in (3.4)}.
\]
Then both are nonnegative, bounded, compactly supported and not Sonine-admissible (by the local boundedness obstruction, first-wave m5 Lemma 1.1). For $G_{\rm unif}$, $E'\ge0$ everywhere while $E''(\frac{3\pi}{2})=-1<0$; hence $E$ is positive real (indeed $\Re(1-e^{-p})\ge0$ in $\mathbb C_+$) while $\widehat G_{\rm unif}$ is not positive real. For $G_*$, $\widehat G_*$ is positive real ($C_{G_*}\ge0$) while $E_{G_*}$ is not positive real ($E'_{G_*}(2\pi/3)<0$). Therefore
\[
\{\text{positive real }\widehat G\}\ \not\subset\ \{\text{positive real }E\},
\qquad
\{\text{positive real }E\}\ \not\subset\ \{\text{positive real }\widehat G\}
\]
even within nonnegative compactly supported kernels. In particular, storage positivity $E'\ge0$ is independent of work passivity $E''\ge0$.

**Remark 3.6 (physical interpretation).** For $G_*$, a harmonic slip of frequency $\omega_0$ and amplitude $A$ dissipates positive work
\[
W=\pi A^2E''_{G_*}(\omega_0)=\frac{9A^2}{4}>0
\]
per cycle, yet the naive "apparent stored energy" $A^2E'(\omega_0)/4$ is negative. Thus $A^2E'/4$ cannot be interpreted as a state function (free energy) for a general passive kernel. In the CM/Maxwell–Wiechert class it does equal the average free energy (Section 4.2), which explains the special status of complete monotonicity. $\square$

---

## 4. Free energy, dissipation, and the role of complete monotonicity

### 4.1 Free-energy/dissipation pairs

Let $u=\dot\varepsilon$ be a slip-rate history, quiescent in the past. A **free-energy/dissipation pair** for the constitutive law (0.1) is a nonnegative functional $\Psi$ of the current memory state and a nonnegative dissipation density $D(t)$ such that
\[
\dot\Psi(t)=\sigma(t)u(t)-D(t)
\tag{4.1}
\]
along every admissible history starting from rest. Equation (4.1) is the isothermal Clausius–Duhem equality: the input power $\sigma u$ is split into stored energy rate $\dot\Psi$ and dissipated power $D\ge0$. Different internal representations can give different pairs $(\Psi,D)$ for the same input-output map; only (4.1) and positivity are intrinsic requirements.

### 4.2 Maxwell–Wiechert free energy

**Theorem 4.1 (CM kernel admits a positive dissipative realization).** Let $\mu$ be a finite positive Borel measure on $[0,\infty)$ and
\[
G(t)=\int_{[0,\infty)}e^{-rt}\,\mu(dr).
\tag{4.2}
\]
For $u\in C_c^\infty(\mathbb R)$ supported in $(0,\infty)$ and quiescent past ($u=0$ for $t\le0$), define the internal variables
\[
q_r(t):=\int_{-\infty}^t e^{-r(t-s)}u(s)\,ds\quad(r>0),\qquad
q_0(t):=\int_{-\infty}^t u(s)\,ds=\varepsilon(t).
\tag{4.3}
\]
Then $q_r$ satisfies $\dot q_r+r q_r=u$, and with
\[
\sigma(t):=\int_{[0,\infty)}q_r(t)\,\mu(dr)= (G*u)(t),
\tag{4.4}
\]
\[
\Psi(t):=\frac12\int_{[0,\infty)}q_r(t)^2\,\mu(dr)\ge0,\qquad
D(t):=\int_{(0,\infty)}r\,q_r(t)^2\,\mu(dr)\ge0,
\tag{4.5}
\]
one has (4.1) for every $t$.

**Proof.** For each $r>0$, $\frac{d}{dt}q_r=-r q_r+u$; for $r=0$, $\dot q_0=u$. Since $\mu$ is finite, $q_r$ is bounded uniformly in $r$ on compact time intervals (indeed $|q_r|\le\|u\|_{L^1}$), so all integrals in (4.4)–(4.5) converge absolutely. Fubini gives
\[
\sigma(t)=\int_0^\infty\Big(\int_{[0,\infty)}e^{-r\tau}\mu(dr)\Big)u(t-\tau)\,d\tau
=\int_0^\infty G(\tau)u(t-\tau)\,d\tau=(G*u)(t).
\]
Differentiating (4.5) and using $\dot q_r=u-rq_r$,
\[
\dot\Psi=\int q_r\dot q_r\,\mu(dr)
=\int q_r(u-rq_r)\,\mu(dr)
=u\int q_r\,\mu(dr)-\int r q_r^2\,\mu(dr)
=\sigma u-D.
\]
Every term has the stated sign. $\square$

**Corollary 4.2 (springpot free energy and harmonic averages).** For $0<\alpha<1$ and $G(t)=c\,h_{1-\alpha}(t)$, $c>0$, the positive measure
\[
\mu(dr)=\frac{c\sin(\pi\alpha)}{\pi}r^{\alpha-1}\,dr
\tag{4.6}
\]
satisfies (1.3). For every $u\in C_c^\infty(0,\infty)$ and every $t$, the integrals
\[
\Psi(t)=\frac12\int_0^\infty q_r(t)^2\,\mu(dr),\qquad
D(t)=\int_0^\infty r\,q_r(t)^2\,\mu(dr)
\tag{4.7}
\]
converge absolutely, and (4.1) holds. Under harmonic slip $\varepsilon(t)=A\cos(\omega t)$ in the periodic steady state,
\[
\langle\Psi\rangle=\frac{A^2}{4}E'(\omega)=\frac{A^2c\omega^\alpha}{4}\cos\frac{\pi\alpha}{2},
\tag{4.8}
\]
\[
\langle D\rangle=\frac{A^2}{2}\omega E''(\omega)
=\frac{A^2c\omega^{\alpha+1}}{2}\sin\frac{\pi\alpha}{2}
=\langle\sigma\dot\varepsilon\rangle.
\tag{4.9}
\]

**Proof.** Formula (4.6) is (1.3) with $c$ restored. Fix $u$ supported in $[-M,M]$. For $0<r\le1$, $q_r(t)$ is bounded uniformly (as $|q_r|\le\|u\|_1$), and $r^{\alpha-1}$ is integrable near $0$ since $\alpha>0$. For $r\ge1$, integration by parts gives
\[
q_r(t)=\frac{u(t)}{r}-\frac{1}{r}\int_{-\infty}^t e^{-r(t-s)}u'(s)\,ds=O(r^{-1}),
\]
so $q_r^2r^{\alpha-1}=O(r^{\alpha-3})$, integrable near $+\infty$ since $\alpha<1<2$. The same estimates with an extra factor $r$ show convergence of (4.7). The identity (4.1) follows by differentiating under the integral (justified by these estimates and the same integration-by-parts representation of $\dot q_r$). For the harmonic case, $u=\Re(Ai\omega e^{i\omega t})$ and
\[
q_r(t)=\Re\!\left(\frac{Ai\omega}{r+i\omega}e^{i\omega t}\right),
\qquad
\frac1T\int_0^T q_r(t)^2\,dt=\frac{A^2}{2}\frac{\omega^2}{r^2+\omega^2}.
\]
Using $\mu$ from (4.6),
\[
\langle\Psi\rangle=\frac12\int_0^\infty\frac{A^2}{2}\frac{\omega^2}{r^2+\omega^2}\mu(dr)
=\frac{A^2}{4}\int_0^\infty\frac{\omega^2}{r^2+\omega^2}\mu(dr)
=\frac{A^2}{4}E'(\omega),
\]
because for $E(p)=\int \frac{p}{p+r}\mu(dr)$ one has $\Re E(i\omega)=\int\frac{\omega^2}{r^2+\omega^2}\mu(dr)$. Similarly
\[
\langle D\rangle=\int_0^\infty r\frac{A^2}{2}\frac{\omega^2}{r^2+\omega^2}\mu(dr)
=\frac{A^2}{2}\omega\int_0^\infty\frac{\omega r}{r^2+\omega^2}\mu(dr)
=\frac{A^2}{2}\omega E''(\omega),
\]
and $\langle\sigma u\rangle=\langle D\rangle$ from (4.1). $\square$

*Remark.* For a general CM kernel with finite measure, the same proof gives $\langle\Psi\rangle=A^2E'(\omega)/4$ and $\langle D\rangle=A^2\omega E''(\omega)/2$. Thus in the CM class the storage modulus is genuinely the average free energy and $E'\ge0$ is automatic. The counterexample $G_*$ of Theorem 3.4 shows this interpretation fails outside the CM class.

### 4.3 Why complete monotonicity is the right class for inertia-free relaxational models

The next theorem formalizes a standard but often implicit principle: within a finite-dimensional (or Hilbert-space) linear internal-variable model whose dynamics are purely relaxational and self-adjoint in the energy metric (no inertial/skew part), thermodynamic admissibility with a positive quadratic free energy forces the relaxation modulus to be completely monotone.

**Theorem 4.3 (self-adjoint detailed balance $\Rightarrow$ CM).** Let $A,B,C$ be real matrices of sizes $n\times n$, $n\times1$, $1\times n$, let $P$ be symmetric positive definite and $Q$ symmetric positive semidefinite. Consider
\[
\dot q=Aq+Bu,\qquad \sigma=Cq,
\qquad \Psi(q)=\frac12q^TPq.
\tag{4.10}
\]
Assume the exact energy balance
\[
\frac{d}{dt}\Psi(q(t))=\sigma(t)u(t)-q(t)^TQq(t)
\tag{4.11}
\]
holds for all solutions and all inputs $u$. Assume moreover that $A$ is $P$-self-adjoint:
\[
PA=A^TP.
\tag{4.12}
\]
Then the relaxation modulus $G(t)=Ce^{tA}B$ is a finite positive mixture of exponentials
\[
G(t)=\sum_{j=1}^n w_j e^{-\lambda_jt},\qquad w_j\ge0,\quad \lambda_j\ge0
\tag{4.13}
\]
(possibly after combining equal eigenvalues), hence is completely monotone. If the system is infinite-dimensional with $P$-self-adjoint negative semidefinite generator $A$ and $B,C$ bounded, the spectral theorem gives $G(t)=\int_{[0,\infty)}e^{-\lambda t}\,\mu(d\lambda)$ for a positive measure $\mu$; thus $G$ is again CM.

**Proof.** Expanding (4.11) along $\dot q=Aq+Bu$ and using (4.10),
\[
q^TP(Aq+Bu)=\big(Cq\big)u-q^TQq\qquad\forall q\in\mathbb R^n,\ u\in\mathbb R.
\]
Comparing coefficients of $u$ and of quadratic forms in $q$ gives
\[
PB=C^T,\qquad PA+A^TP=-2Q\le0.
\tag{4.14}
\]
By (4.12), $PA=A^TP$ is symmetric, so (4.14) says $PA=-Q\le0$. Since $P>0$, define the $P$-inner product $\langle x,y\rangle_P=x^TPy$. Then
\[
\langle Ax,y\rangle_P=x^TA^TPy=x^TPAy=\langle x,Ay\rangle_P,
\]
so $A$ is self-adjoint and negative semidefinite in this inner product. The finite-dimensional spectral theorem gives a $P$-orthonormal basis $v_1,\dots,v_n$ with $Av_j=-\lambda_jv_j$, $\lambda_j\ge0$. Write $B=\sum_j\langle B,v_j\rangle_P\,v_j$. Then
\[
e^{tA}B=\sum_{j=1}^n e^{-\lambda_jt}\langle B,v_j\rangle_P\,v_j,
\]
and, using $C=B^TP$ from (4.14),
\[
G(t)=Ce^{tA}B=B^TPe^{tA}B
=\sum_{j=1}^n e^{-\lambda_jt}\big(\langle B,v_j\rangle_P\big)^2.
\]
Thus (4.13) holds with $w_j=(\langle B,v_j\rangle_P)^2\ge0$. A finite positive sum of exponentials is completely monotone: $(-1)^mG^{(m)}(t)=\sum_jw_j\lambda_j^m e^{-\lambda_jt}\ge0$. The infinite-dimensional statement is the spectral theorem for bounded functions of a self-adjoint operator. $\square$

### 4.4 Inertia permits non-CM passive dissipative kernels

Theorem 4.3 fails without the self-adjointness condition (4.12); the skew-symmetric part is precisely inertia (a Hamiltonian/oscillatory internal degree of freedom).

**Proposition 4.4 (damped oscillator: passive, dissipative, non-CM).** Let
\[
\widehat G(p)=\frac{p}{p^2+p+1}.
\tag{4.15}
\]
Then:
(i) $\widehat G$ is positive real: $\Re\widehat G(i\omega)=\omega^2\big((1-\omega^2)^2+\omega^2\big)^{-1}\ge0$ for all $\omega\in\mathbb R$, so $G$ is work-passive.
(ii) $G$ has a finite-dimensional dissipative free-energy realization: with $q=(x,v)$,
\[
\dot x=v,\qquad \dot v=u-v-x,\qquad \sigma=v,\qquad
\Psi=\frac12(x^2+v^2),\qquad D=v^2\ge0,
\tag{4.16}
\]
one has $\dot\Psi=\sigma u-D$.
(iii) The relaxation modulus is
\[
G(t)=e^{-t/2}\Big(\cos\frac{\sqrt3\,t}{2}-\frac{1}{\sqrt3}\sin\frac{\sqrt3\,t}{2}\Big)\qquad(t\ge0),
\tag{4.17}
\]
which changes sign infinitely often and is therefore not completely monotone.

**Proof.** (i) With $p=i\omega$,
\[
\widehat G(i\omega)=\frac{i\omega}{(1-\omega^2)+i\omega}
=\frac{\omega^2+i\omega(1-\omega^2)}{(1-\omega^2)^2+\omega^2},
\]
whose real part is $\omega^2/((1-\omega^2)^2+\omega^2)\ge0$. (ii) The first-order system has state matrix $A=\begin{pmatrix}0&1\\-1&-1\end{pmatrix}$, $B=(0,1)^T$, $C=(0,1)$, $P=I$, $Q=\operatorname{diag}(0,1)$; directly,
\[
\dot\Psi=xv+v(u-v-x)=vu-v^2=\sigma u-D.
\]
The transfer function is $C(pI-A)^{-1}B=p/(p^2+p+1)=\widehat G(p)$. (iii) Inverting the Laplace transform of $p/((p+1/2)^2+3/4)$ gives (4.17). It changes sign because $\cos(\sqrt3t/2)-(1/\sqrt3)\sin(\sqrt3t/2)$ oscillates, e.g. at $t=\pi/\sqrt3$ it equals $\cos(\pi/2)-(1/\sqrt3)\sin(\pi/2)=-1/\sqrt3<0$, while $G(0)=1$. A CM function is nonnegative (since it is a positive mixture of exponentials), so $G$ is not CM. $\square$

This shows that complete monotonicity is not necessary for thermodynamic admissibility if inertial internal degrees of freedom are allowed. The positive non-CM Sonine pair of P73-5/P73-8 (§4 of P73-8) shows an even stronger phenomenon in the quasi-static, positive-kernel class: passivity plus strict positivity can hold without CM. The mechanism of §4.3 explains why any such example must lie outside self-adjoint first-order detailed balance.

### 4.5 Every continuous work-passive kernel has a conservative realization

The following result shows that positive-realness alone is satisfiable by a lossless internal dynamics; hence passivity of $G$ does not by itself select a dissipative steady state.

**Proposition 4.5 (Bochner conservative realization).** Let $G\in C([0,\infty))\cap L^1(0,\infty)$ with $G(t)\to0$ as $t\to\infty$ and $C_G(\omega)\ge0$ for all $\omega\in\mathbb R$. Then there is a finite positive Borel measure $\nu$ on $(0,\infty)$ such that
\[
G(t)=\int_0^\infty\cos(\omega t)\,\nu(d\omega)\qquad(t\ge0),
\tag{4.18}
\]
and $\nu((0,\infty))=G(0)$. For $u\in C_c^\infty(0,\infty)$ with quiescent past, define for every $\omega>0$
\[
q_\omega(t):=\int_{-\infty}^t\frac{\sin(\omega(t-s))}{\omega}\,u(s)\,ds,\qquad
p_\omega(t):=\int_{-\infty}^t\cos(\omega(t-s))\,u(s)\,ds.
\tag{4.19}
\]
Then $\ddot q_\omega+\omega^2q_\omega=u$, $p_\omega=\dot q_\omega$, the functions
\[
\sigma(t):=\int_0^\infty p_\omega(t)\,\nu(d\omega)=(G*u)(t),
\qquad
\Psi(t):=\frac12\int_0^\infty\big(p_\omega(t)^2+\omega^2 q_\omega(t)^2\big)\,\nu(d\omega)
\tag{4.20}
\]
are finite, $\Psi\ge0$, and
\[
\dot\Psi(t)=\sigma(t)u(t)\qquad\text{(no dissipative term: }D=0\text{)}.
\tag{4.21}
\]

**Proof.** The even extension $G_e(t):=G(|t|)$ is continuous at $0$ (since $G$ has a right limit $G(0)$), belongs to $L^1(\mathbb R)$, and satisfies
\[
\int_{\mathbb R}\int_{\mathbb R}G_e(t-s)\varphi(t)\overline{\varphi(s)}\,dt\,ds
=\frac1{2\pi}\int_{\mathbb R}\widehat{G_e}(\xi)|\widehat\varphi(\xi)|^2\,d\xi\ge0
\]
for every $\varphi\in C_c^\infty(\mathbb R)$, because $\widehat{G_e}(\xi)=2C_G(\xi)\ge0$. Hence $G_e$ is continuous positive definite, and Bochner's theorem yields a finite positive symmetric Borel measure $\nu$ on $\mathbb R$ with $G_e(t)=\int_{\mathbb R}e^{i\omega t}\nu(d\omega)$. Symmetry gives (4.18), and evaluating at $t=0$ gives $\nu(\mathbb R)=G(0)$. Since $G(t)\to0$ as $t\to\infty$, the atom at $\omega=0$ is zero (otherwise $G(t)\to\nu(\{0\})$).

For fixed $t$ and $u\in C_c^\infty(0,\infty)$, $|p_\omega(t)|\le\|u\|_1$ and, since $|\sin x|\le|x|$, $|q_\omega(t)|\le\int_{-\infty}^t(t-s)|u(s)|\,ds$ is bounded uniformly in $\omega$; hence both integrals in (4.20) converge absolutely with respect to the finite measure $\nu$. Moreover $\partial_t q_\omega=p_\omega$ and $\partial_t p_\omega=u-\omega^2q_\omega$. Fubini gives
\[
\sigma(t)=\int_{-\infty}^t\Big(\int_0^\infty\cos(\omega(t-s))\,\nu(d\omega)\Big)u(s)\,ds
=\int_{-\infty}^tG(t-s)u(s)\,ds.
\]
Finally, differentiating the second integral in (4.20) under the integral sign is justified by the same bounds (for large $\omega$, integration by parts in $s$ gives $q_\omega=O(\omega^{-2})$ uniformly on compact $t$-intervals because $u$ is smooth and compactly supported, so the terms $\omega^2q_\omega p_\omega$ are integrable against $\nu$),
\[
\dot\Psi=\int_0^\infty\big(p_\omega\dot p_\omega+\omega^2q_\omega\dot q_\omega\big)\nu(d\omega)
=\int_0^\infty p_\omega u\,\nu(d\omega)=\sigma u.
\]
Thus $D=0$. $\square$

**Consequence.** Any work-passive continuous kernel—including $G_*$ of Theorem 3.4—has a positive free energy with zero dissipation in a conservative oscillator realization. However, under a periodic drive of positive cycle work $W_T>0$, (4.21) implies that $\Psi$ increases by $W_T$ each period, so no bounded periodic internal state exists in this realization. A genuine dissipative periodic steady state with bounded storage requires either the CM/Maxwell structure (Theorem 4.1), or inertia with damping as in Proposition 4.4, or additional hidden degrees of freedom. We leave a full classification of inertia-free dissipative realizations of non-CM passive kernels open (Section 7).

---

## 5. Exact fractional models and moment sum rules

### 5.1 Kramers–Kronig moment identities

**Proposition 5.1 (sum rules).** (a) Let $G\in C(0,\infty)\cap L^1(0,\infty)$ satisfy $G(0+):=\lim_{t\downarrow0}G(t)\in\mathbb R$, $\lim_{t\to\infty}G(t)=0$, $G'\in L^1(0,\infty)$ (classical on $(0,\infty)$), and $\int_0^\infty(1+t)|G'(t)|\,dt<\infty$. Assume additionally $E''(\omega)/\omega\in L^1(0,\infty)$. Then
\[
\int_0^\infty\frac{E''(\omega)}{\omega}\,d\omega
=\frac{\pi}{2}\,G(0+).
\tag{5.1}
\]
If $G(\infty)=G_\infty\ne0$ and $G-G_\infty$ satisfies the hypotheses, then
\[
\int_0^\infty\frac{E''(\omega)}{\omega}\,d\omega
=\frac{\pi}{2}\big(G(0+)-G_\infty\big).
\tag{5.2}
\]
(The same Abel-regularized limit holds with $\int_0^\infty e^{-\varepsilon\omega}E''(\omega)\omega^{-1}d\omega\to\pi(G(0+)-G_\infty)/2$ under weaker hypotheses.)

(b) Let $G\in L^1(0,\infty)\cap L^2(0,\infty)$ with $(1+t)G\in L^1(0,\infty)$ and $G(\infty)=0$. Then
\[
\int_0^\infty\frac{E'(\omega)}{\omega^2}\,d\omega
=\frac{\pi}{2}\int_0^\infty G(t)\,dt.
\tag{5.3}
\]
More generally, if $G=G_\infty+\widetilde G$ with $\widetilde G\in L^1\cap L^2$ and $(1+t)\widetilde G\in L^1$, then
\[
\int_0^\infty\frac{E'(\omega)-G_\infty}{\omega^2}\,d\omega
=\frac{\pi}{2}\int_0^\infty\widetilde G(t)\,dt.
\tag{5.4}
\]

**Proof.** (a) Integration by parts for $\Re p>0$ gives
\[
E(p)=p\int_0^\infty e^{-pt}G(t)\,dt
=G(0+)+\int_0^\infty e^{-pt}G'(t)\,dt.
\]
On $p=i\omega$,
\[
E''(\omega)=-\int_0^\infty G'(t)\sin(\omega t)\,dt.
\tag{5.5}
\]
For $\varepsilon>0$, the double integral below is absolutely convergent: bounding
$\int_0^\infty e^{-\varepsilon\omega}|\sin(\omega t)|/\omega\,d\omega\le C_\varepsilon(1+\log(e+t))$ (split at $\omega=1/t$ and use $|\sin x|\le\min(x,1)$) and using $\int_0^\infty(1+t)|G'(t)|dt<\infty$, Fubini gives
\[
\int_0^\infty e^{-\varepsilon\omega}\frac{E''(\omega)}{\omega}\,d\omega
=-\int_0^\infty G'(t)\left(\int_0^\infty e^{-\varepsilon\omega}\frac{\sin(\omega t)}{\omega}\,d\omega\right)dt
=-\int_0^\infty G'(t)\arctan\frac t\varepsilon\,dt.
\]
As $\varepsilon\downarrow0$, $\arctan(t/\varepsilon)\to\pi/2$ for every $t>0$, and $|\arctan|\le\pi/2$, $G'\in L^1$; dominated convergence gives
\[
\lim_{\varepsilon\downarrow0}\int_0^\infty e^{-\varepsilon\omega}\frac{E''(\omega)}{\omega}\,d\omega
=-\frac{\pi}{2}\int_0^\infty G'(t)\,dt
=\frac{\pi}{2}\big(G(0+)-G(\infty)\big)
=\frac{\pi}{2}G(0+).
\]
Since $E''/\omega\in L^1$ by hypothesis, the left side converges to $\int_0^\infty E''(\omega)/\omega\,d\omega$ by dominated convergence (with dominating function $|E''/\omega|$). This proves (5.1); (5.2) follows by replacing $G$ by $G-G_\infty$.

(b) Since $E'(\omega)=\omega S_G(\omega)$ with $S_G(\omega)=\int_0^\infty G(t)\sin(\omega t)\,dt$, we have $E'/\omega^2=S_G/\omega$. For $\varepsilon>0$, the same absolute-convergence argument using $(1+t)G\in L^1$ justifies Fubini:
\[
\int_0^\infty e^{-\varepsilon\omega}\frac{S_G(\omega)}{\omega}\,d\omega
=\int_0^\infty G(t)\arctan\frac t\varepsilon\,dt
\longrightarrow\frac{\pi}{2}\int_0^\infty G(t)\,dt
\]
by dominated convergence ($|G|\in L^1$). Clearly $|S_G(\omega)/\omega|\le\int t|G(t)|dt$ near $0$, and since $G\in L^2$ we have $S_G\in L^2(0,\infty)$; hence $\int_1^\infty|S_G|/\omega\le\|S_G\|_2<∞$, so $S_G/\omega\in L^1$. Dominated convergence as $\varepsilon\downarrow0$ gives (5.3). Formula (5.4) follows by applying (5.3) to $\widetilde G$ and noting that adding $G_\infty$ adds $G_\infty$ to $E'$ and nothing to $E''$. $\square$

**Corollary 5.2 (total damping capacity of fractional Zener/Maxwell).** Let $0<\alpha<1$, $\tau>0$, $E_1>0$, $E_\infty\ge0$, and
\[
E(p)=E_\infty+E_1\frac{(\tau p)^\alpha}{1+(\tau p)^\alpha}.
\tag{5.6}
\]
Then
\[
\boxed{\ \int_0^\infty\frac{E''(\omega)}{\omega}\,d\omega=\frac{\pi E_1}{2}\ }
\tag{5.7}
\]
independently of $\alpha$ and $\tau$.

**Proof.** Put $\theta=\pi\alpha/2$, $\rho=(\omega\tau)^\alpha>0$. Then $(\tau i\omega)^\alpha=\rho e^{i\theta}$ and a direct computation gives
\[
E'(\omega)=E_\infty+E_1\frac{\rho^2+\rho\cos\theta}{1+2\rho\cos\theta+\rho^2},
\qquad
E''(\omega)=E_1\frac{\rho\sin\theta}{1+2\rho\cos\theta+\rho^2}.
\tag{5.8}
\]
Since $d\omega/\omega=d\rho/(\alpha\rho)$,
\[
\int_0^\infty\frac{E''(\omega)}{\omega}\,d\omega
=\frac{E_1\sin\theta}{\alpha}\int_0^\infty\frac{d\rho}{\rho^2+2\rho\cos\theta+1}.
\]
The denominator is $(\rho+\cos\theta)^2+\sin^2\theta$, so
\[
\int_0^\infty\frac{d\rho}{\rho^2+2\rho\cos\theta+1}
=\frac1{\sin\theta}\left[\arctan\frac{\rho+\cos\theta}{\sin\theta}\right]_0^\infty
=\frac1{\sin\theta}\Big(\frac\pi2-\Big(\frac\pi2-\theta\Big)\Big)
=\frac{\theta}{\sin\theta}.
\]
Therefore the integral equals $\frac{E_1\sin\theta}{\alpha}\frac{\theta}{\sin\theta}
=\frac{E_1}{\alpha}\frac{\pi\alpha}{2}=\frac{\pi E_1}{2}$. $\square$

For $0<\alpha<1$, the fractional Zener kernel $G$ is $E_\infty+E_1E_\alpha(-(t/\tau)^\alpha)$, which is not integrable at infinity, so Proposition 5.1(a) in its simple form does not apply; Corollary 5.2 gives the identity directly and shows the sum-rule value persists in the Abel-regularized sense. For fractional Maxwell ($E_\infty=0$) the same formula holds.

### 5.2 Springpot

Let $\sigma(t)=c\,{}^C D^\alpha\varepsilon(t)$ with quiescent past, $0<\alpha<1$, $c>0$. Then
\[
G(t)=c\,h_{1-\alpha}(t)=\frac{c\,t^{-\alpha}}{\Gamma(1-\alpha)},\qquad
\widehat G(p)=c\,p^{\alpha-1},\qquad E(p)=c\,p^\alpha.
\tag{5.9}
\]
On $p=i\omega$, with $\theta=\pi\alpha/2$,
\[
E'(\omega)=c\omega^\alpha\cos\theta,\qquad
E''(\omega)=c\omega^\alpha\sin\theta,\qquad
\frac{E''}{E'}=\tan\theta=\tan\frac{\pi\alpha}{2}.
\tag{5.10}
\]
The kernel is CM with exact Maxwell spectrum (4.6), hence strictly passive. Its creep compliance is
\[
J(t)=\frac{t^\alpha}{c\Gamma(1+\alpha)}
\tag{5.11}
\]
(Laplace transform $\widehat J(p)=1/(cp^{\alpha+1})$). Its harmonic cycle work is
\[
W=\pi A^2c\omega^\alpha\sin\frac{\pi\alpha}{2}.
\tag{5.12}
\]
At $\alpha\downarrow0$, $E'=c\cos(\pi\alpha/2)\to c$, $E''\to0$: a Hookean spring of modulus $c$; at $\alpha\uparrow1$, $G\to c\delta_0$, $E\to c p$, $E'(\omega)\to0$, $E''(\omega)\to c\omega$: a Newtonian dashpot of viscosity $c$. The power kernel is the unique exact scale-covariant Sonine kernel (P73-8 Theorem 5).

### 5.3 Fractional Kelvin–Voigt

Let
\[
\sigma(t)=K\varepsilon(t)+c\,{}^C D^\alpha\varepsilon(t),
\qquad K\ge0,\ c>0,\ 0<\alpha<1.
\tag{5.13}
\]
Then
\[
G(t)=K+c\,h_{1-\alpha}(t),\qquad
E(p)=K+c\,p^\alpha,
\tag{5.14}
\]
\[
E'(\omega)=K+c\omega^\alpha\cos\theta,\qquad
E''(\omega)=c\omega^\alpha\sin\theta.
\tag{5.15}
\]
The loss tangent is
\[
\tan\delta(\omega)=\frac{c\omega^\alpha\sin\theta}{K+c\omega^\alpha\cos\theta}.
\tag{5.16}
\]
If $K>0$, writing $x=c\omega^\alpha>0$,
\[
\frac{d}{dx}\frac{x\sin\theta}{K+x\cos\theta}
=\frac{K\sin\theta}{(K+x\cos\theta)^2}>0,
\]
so $\tan\delta$ increases strictly from $0$ at $\omega\downarrow0$ to $\tan\theta$ as $\omega\to\infty$. If $K=0$, it is the constant $\tan\theta$. The harmonic cycle work is independent of $K$:
\[
W=\pi A^2c\omega^\alpha\sin\theta,
\tag{5.17}
\]
because the parallel spring stores and returns energy reversibly over a cycle.

The creep compliance under unit step traction is, by the Laplace transform $\widehat J(p)=1/[p(K+cp^\alpha)]$ and the standard Mittag-Leffler identity $\mathcal L\{E_\alpha(-\lambda t^\alpha)\}(p)=p^{\alpha-1}/(p^\alpha+\lambda)$,
\[
J(t)=\frac1K\left[1-E_\alpha\!\left(-\frac Kc\,t^\alpha\right)\right]\quad(K>0),
\qquad
J(t)=\frac{t^\alpha}{c\Gamma(1+\alpha)}\quad(K=0).
\tag{5.18}
\]
Indeed
\[
\mathcal L\{J\}(p)=\frac1K\left[\frac1p-\frac{p^{\alpha-1}}{p^\alpha+K/c}\right]
=\frac{1}{p(K+cp^\alpha)}.
\]
As $t\downarrow0$, $J(t)=t^\alpha/(c\Gamma(1+\alpha))+O(t^{2\alpha})$, and as $t\to\infty$, $J(t)\to1/K$ (if $K>0$). At $\alpha=1$, $E_\alpha(z)=e^z$ and (5.18) reduces to the classical Kelvin–Voigt creep $J=(1-e^{-Kt/c})/K$.

### 5.4 Fractional Zener and fractional Maxwell

Let $E_\infty\ge0$, $E_1>0$, $E_0:=E_\infty+E_1$, $\tau>0$, and
\[
E(p)=E_\infty+E_1\frac{(\tau p)^\alpha}{1+(\tau p)^\alpha}
=\frac{E_\infty+E_0(\tau p)^\alpha}{1+(\tau p)^\alpha}.
\tag{5.19}
\]
This is the complex modulus of a spring $E_\infty$ in parallel with a series combination of a spring $E_1$ and a springpot of modulus $E_1\tau^\alpha p^\alpha$. Set
\[
\theta=\frac{\pi\alpha}{2},\qquad \rho=(\omega\tau)^\alpha>0.
\tag{5.20}
\]
Then (5.8) holds.

**Theorem 5.3 (exact damping peaks of fractional Zener).** For $0<\alpha<1$, $E_1>0$, $E_\infty\ge0$:
1. The loss modulus is
   \[
   E''(\omega)=\frac{E_1\rho\sin\theta}{1+2\rho\cos\theta+\rho^2},
   \tag{5.21}
   \]
   and attains its unique maximum over $\rho>0$ at $\rho=1$ (i.e. $\omega=1/\tau$):
   \[
   \max_{\omega>0}E''(\omega)=\frac{E_1}{2}\tan\frac{\theta}{2}
   =\frac{E_1}{2}\tan\frac{\pi\alpha}{4}.
   \tag{5.22}
   \]
2. The loss tangent is
   \[
   \tan\delta(\omega)=\frac{E_1\rho\sin\theta}
   {E_\infty+\rho\cos\theta\,(E_\infty+E_0)+\rho^2E_0}.
   \tag{5.23}
   \]
   If $E_\infty>0$, it attains its unique maximum at
   \[
   \rho_*=\sqrt{\frac{E_\infty}{E_0}},
   \qquad\text{i.e.}\qquad
   \omega_*=\frac1\tau\left(\frac{E_\infty}{E_0}\right)^{1/(2\alpha)},
   \tag{5.24}
   \]
   with
   \[
   \boxed{\;
   \max_{\omega>0}\tan\delta(\omega)
   =\frac{E_1\sin\theta}
   {2\sqrt{E_\infty E_0}+(E_\infty+E_0)\cos\theta}.
   \;}
   \tag{5.25}
   \]
   If $E_\infty=0$ (fractional Maxwell), $\tan\delta(\omega)=\sin\theta/(\rho+\cos\theta)$, which decreases strictly from $\tan\theta$ (as $\rho\downarrow0$) to $0$ (as $\rho\to\infty$); its supremum is $\tan\theta$.
3. For fixed moduli $E_\infty,E_1$ and $\tau$, the peak value in (5.22) and the value in (5.25) (the maximum if $E_\infty>0$, the supremum if $E_\infty=0$) are strictly increasing in $\alpha\in(0,1]$. At $\alpha=1$ with $E_\infty>0$, (5.22) is $E_1/2$ and (5.25) is $E_1/(2\sqrt{E_\infty E_0})$ (the classical Zener/Debye values), with $\omega_*=E_\infty^{1/2}E_0^{-1/2}/\tau$ and loss peak at $1/\tau$. For $E_\infty=0$ at $\alpha=1$, (5.23) reduces to $\tan\delta(\omega)=1/(\omega\tau)$, which diverges as $\omega\downarrow0$ (the Debye-fluid limit).

**Proof.** Write $x=\rho e^{i\theta}$. Then
\[
\frac{x}{1+x}=\frac{\rho e^{i\theta}(1+\rho e^{-i\theta})}{1+2\rho\cos\theta+\rho^2}
=\frac{\rho^2+\rho\cos\theta+i\rho\sin\theta}{D},\quad D=1+2\rho\cos\theta+\rho^2.
\]
Thus $E''=E_1\rho\sin\theta/D$, giving (5.21). Differentiating $\rho/D$,
\[
\frac{d}{d\rho}\frac{\rho}{D}
=\frac{D-\rho D'}{D^2}
=\frac{1-\rho^2}{D^2},
\]
so the unique maximum is at $\rho=1$ and the maximum is
$E_1\sin\theta/[2(1+\cos\theta)]=E_1\tan(\theta/2)/2$.

For (5.23), the denominator of $E''/E'$ is
\[
E_\infty D+E_1(\rho^2+\rho\cos\theta)
=E_\infty+\rho\cos\theta(2E_\infty+E_1)+\rho^2(E_\infty+E_1)
=E_\infty+\rho\cos\theta(E_\infty+E_0)+\rho^2E_0.
\]
Let $f(\rho)=N\rho/[A+B\rho+C\rho^2]$ with $N=E_1\sin\theta$, $A=E_\infty$, $B=\cos\theta(E_\infty+E_0)$, $C=E_0$. Then
\[
f'(\rho)=N\frac{A+B\rho+C\rho^2-\rho(B+2C\rho)}{(A+B\rho+C\rho^2)^2}
=N\frac{A-C\rho^2}{(A+B\rho+C\rho^2)^2}.
\]
If $E_\infty>0$, this vanishes uniquely at $\rho_*=\sqrt{A/C}=\sqrt{E_\infty/E_0}$, positive before and negative after, giving the maximum. Substituting,
\[
f(\rho_*)=\frac{N\rho_*}{A+C\rho_*^2+B\rho_*}
=\frac{N\rho_*}{2A+B\rho_*}
=\frac{N}{2A/\rho_*+B}
=\frac{E_1\sin\theta}{2\sqrt{E_\infty E_0}+(E_\infty+E_0)\cos\theta}.
\]
If $E_\infty=0$, then $A=0$, $B=E_0\cos\theta$, $C=E_0$, and
\[
f(\rho)=\frac{E_1\rho\sin\theta}{E_0\rho(\cos\theta+\rho)}
=\frac{\sin\theta}{\rho+\cos\theta},
\]
after cancelling $E_0$ (and using $E_1=E_0$). This is strictly decreasing for $\rho>0$ with limit $\tan\theta$ as $\rho\downarrow0$.

Monotonicity in $\alpha$: $\theta=\pi\alpha/2$ increases on $(0,\pi/2)$; $\sin\theta$ increases and $\cos\theta$ decreases. Hence the numerator of (5.25) increases and its denominator decreases (both terms: $2\sqrt{E_\infty E_0}$ constant, $(E_\infty+E_0)\cos\theta$ decreases), so the quotient strictly increases. In (5.22), $\tan(\theta/2)$ strictly increases on $(0,\pi/4)$. At $\alpha=1$, $\theta=\pi/2$, $\sin\theta=1$, $\cos\theta=0$, giving the classical values. $\square$

*Relaxation modulus.* From (5.19),
\[
\widehat G(p)=\frac{E(p)}p
=\frac{E_\infty}{p}+\frac{E_1\tau^\alpha p^{\alpha-1}}{1+(\tau p)^\alpha}.
\]
Using $\mathcal L\{E_\alpha(-(t/\tau)^\alpha)\}(p)=p^{\alpha-1}/(p^\alpha+\tau^{-\alpha})=\tau^\alpha p^{\alpha-1}/(1+(\tau p)^\alpha)$, we obtain
\[
G(t)=E_\infty+E_1E_\alpha\!\left(-\left(\frac t\tau\right)^\alpha\right),\qquad t>0,
\tag{5.26}
\]
with $G(0+)=E_0$. For $0<\alpha<1$, $E_\alpha(-(t/\tau)^\alpha)$ is completely monotone (Pollard's theorem; equivalently its Laplace transform is Stieltjes), so $G$ is CM and strictly passive. As $t\to\infty$, $E_\alpha(-(t/\tau)^\alpha)\sim (t/\tau)^{-\alpha}/\Gamma(1-\alpha)\to0$, so $G(t)\to E_\infty$, with a non-integrable algebraic tail—consistent with the low-frequency divergence of the storage sum rule (5.4). In the fractional Maxwell case $E_\infty=0$, the creep compliance is
\[
J(t)=\frac1{E_1}\left[1+\frac{(t/\tau)^\alpha}{\Gamma(1+\alpha)}\right],
\tag{5.27}
\]
since $\widehat J(p)=[pE(p)]^{-1}=E_1^{-1}(p^{-1}+\tau^{-\alpha}p^{-\alpha-1})$; at $\alpha=1$ this is the classical Maxwell fluid $J=(1+t/\tau)/E_1$.

---

## 6. Non-sinusoidal hysteresis

### 6.1 Triangular slip cycle for the springpot

Let $T>0$, $\omega=2\pi/T$, $A>0$. Define the periodic triangular wave $\varepsilon_T$ of period $T$ and amplitude $A$ by
\[
\varepsilon_T(t)=\frac{4A}{T}\,t\quad\Big(-\frac T4\le t\le\frac T4\Big),
\qquad
\varepsilon_T(t+T)=\varepsilon_T(t),
\tag{6.1}
\]
extended linearly with slopes $\pm4A/T$. Its Fourier series is
\[
\varepsilon_T(t)=\frac{8A}{\pi^2}\sum_{m=0}^\infty
\frac{(-1)^m}{(2m+1)^2}\sin\big((2m+1)\omega t\big).
\tag{6.2}
\]
Indeed, (6.2) converges to the odd periodic piecewise-linear function with slope $4A/T$ at $t=0$: at $t=0$ it is $0$, and at $t=T/4$ it equals
$\frac{8A}{\pi^2}\sum_{m\ge0}(-1)^m\sin((2m+1)\pi/2)/(2m+1)^2
=\frac{8A}{\pi^2}\sum_{m\ge0}1/(2m+1)^2=A$.

**Theorem 6.1 (exact triangular hysteresis area).** For the springpot $G=c\,h_{1-\alpha}$, $0<\alpha<1$, $c>0$, and the triangular slip (6.1),
\[
\boxed{\;
W_T^{\rm tri}
=\frac{64A^2c}{\pi^3}\sin\frac{\pi\alpha}{2}
\left(\frac{2\pi}{T}\right)^\alpha
\big(1-2^{\alpha-3}\big)\zeta(3-\alpha),
\;}
\tag{6.3}
\]
where $\zeta$ is the Riemann zeta function. In particular:
- at $\alpha=1$ (Newtonian dashpot), $W_T^{\rm tri}=16cA^2/T$;
- as $\alpha\downarrow0^+$ (Hookean spring limit), $W_T^{\rm tri}\to0$;
- for fixed shape and amplitude, $W_T^{\rm tri}=K_{\rm tri}(\alpha)cA^2T^{-\alpha}$ with $K_{\rm tri}(\alpha)=\frac{64}{\pi^3}\sin(\pi\alpha/2)(2\pi)^\alpha(1-2^{\alpha-3})\zeta(3-\alpha)>0$.

**Proof.** The Fourier coefficients of (6.2) are nonzero only for odd $n=2m+1$:
\[
\varepsilon_n=\frac{1}{2i}\frac{8A}{\pi^2}\frac{(-1)^m}{n^2},\qquad
|\varepsilon_n|^2=\frac{16A^2}{\pi^4n^4}.
\]
The condition (2.5) holds: $n^{1+\alpha}|\varepsilon_n|^2=O(n^{\alpha-3})$, summable since $\alpha<2$. Hence Proposition 2.5 applies with $E''(n\omega)=c(n\omega)^\alpha\sin(\pi\alpha/2)$:
\[
W_T^{\rm tri}
=4\pi c\sin\frac{\pi\alpha}{2}\sum_{\substack{n\ge1\\n\text{ odd}}}n\,(n\omega)^\alpha\frac{16A^2}{\pi^4n^4}
=\frac{64A^2c}{\pi^3}\sin\frac{\pi\alpha}{2}\,\omega^\alpha
\sum_{\substack{n\ge1\\n\text{ odd}}}n^{\alpha-3}.
\]
The odd zeta sum is
\[
\sum_{m=0}^\infty(2m+1)^{\alpha-3}
=\big(1-2^{\alpha-3}\big)\zeta(3-\alpha),
\]
valid since $3-\alpha>1$. This gives (6.3). At $\alpha=1$, $\sin(\pi/2)=1$, $1-2^{-2}=3/4$, $\zeta(2)=\pi^2/6$, and $\omega=2\pi/T$:
\[
W_T^{\rm tri}\Big|_{\alpha=1}
=\frac{64A^2c}{\pi^3}\cdot\frac{2\pi}{T}\cdot\frac34\cdot\frac{\pi^2}{6}
=\frac{16A^2c}{T},
\]
which agrees with the direct dashpot computation $\int_0^T c\dot\varepsilon_T^2dt
=c(4A/T)^2T=16cA^2/T$. As $\alpha\downarrow0$, $\sin(\pi\alpha/2)\to0$ while the remaining factors tend to finite nonzero values, so the limit is $0$. Positivity of $K_{\rm tri}$ is clear from $0<\alpha<1$. $\square$

### 6.2 Finite ramp work

**Proposition 6.2 (monotone ramp).** Let $v>0$, $T>0$, and let $\varepsilon(t)=vt$ for $0\le t\le T$ with $\varepsilon(t)=0$ for $t\le0$ (and held at $vT$ for $t\ge T$, or stopped at $T$). For the springpot $G=c h_{1-\alpha}$,
\[
\sigma(t)=c\,{}^C D^\alpha\varepsilon(t)
=\frac{cv\,t^{1-\alpha}}{\Gamma(2-\alpha)}\qquad(0<t\le T),
\tag{6.4}
\]
and the work supplied up to time $T$ is
\[
\boxed{\;
W_{\rm ramp}(T)=\int_0^T\sigma(t)\dot\varepsilon(t)\,dt
=\frac{cv^2T^{2-\alpha}}{\Gamma(3-\alpha)}.
\;}
\tag{6.5}
\]
At $\alpha=1$, $W_{\rm ramp}=cv^2T$ (dashpot); at $\alpha=0$ (spring), $W_{\rm ramp}=\frac12cv^2T^2=\frac12c(vT)^2$, the elastic energy.

**Proof.** With $\dot\varepsilon=v\mathbf1_{(0,T)}$, (0.1) gives for $0<t\le T$
\[
\sigma(t)=c\int_0^t\frac{(t-s)^{-\alpha}}{\Gamma(1-\alpha)}v\,ds
=\frac{cv}{\Gamma(1-\alpha)}\frac{t^{1-\alpha}}{1-\alpha}
=\frac{cv\,t^{1-\alpha}}{\Gamma(2-\alpha)}.
\]
Hence $\int_0^T v\sigma(t)\,dt=\frac{cv^2}{\Gamma(2-\alpha)}\int_0^Tt^{1-\alpha}dt
=\frac{cv^2T^{2-\alpha}}{(2-\alpha)\Gamma(2-\alpha)}
=\frac{cv^2T^{2-\alpha}}{\Gamma(3-\alpha)}$. $\square$

Unless the ramp is reversed, $W_{\rm ramp}$ is stored (partly) and partly dissipated; if the slip is subsequently returned to $0$ along the reverse ramp, the closed-loop work can be computed by subtracting the reverse-ramp integral; in the harmonic/triangular formulas above it is precisely the hysteretic loss.

### 6.3 A benchmark comparison with rate-independent Coulomb hysteresis

This is only an algebraic comparison of cycle energies, not a study of the Coulomb inclusion (that is direction d1). For a rate-independent Coulomb slider of threshold $F>0$ under harmonic slip $\varepsilon(t)=A\cos\omega t$, the traction is a square wave $\pm F$ in phase with $\dot\varepsilon$, and the work per cycle is
\[
W_{\rm Coul}=4FA,
\tag{6.6}
\]
independent of $\omega$ and $\alpha$, while the linear fractional contact of harmonic formula gives $W_{\rm frac}=\pi A^2E''(\omega)$. For a parallel combination of the two mechanisms, the exact total cycle loss is
\[
W_{\rm tot}(A,\omega)=4FA+\pi A^2E''(\omega),
\tag{6.7}
\]
with a unique crossover amplitude
\[
A_*(\omega)=\frac{4F}{\pi E''(\omega)}
\tag{6.8}
\]
separating the small-amplitude dry-friction-dominated regime ($W_{\rm Coul}>W_{\rm frac}$ for $A<A_*$) from the large-amplitude hereditary-dominated regime. For a springpot, $E''(\omega)=c\omega^\alpha\sin(\pi\alpha/2)$, so $A_*\propto\omega^{-\alpha}$: slower slip (smaller $\omega$) shifts the crossover to larger amplitudes. Formula (6.7) is an equality for the sum of two independently defined dissipation functionals (parallel slider and linear viscoelastic element); its dynamical justification requires a specific parallel coupling model and is not claimed here beyond the energy additivity.

---

## 7. Separations, status, and open problems

### 7.1 The new kernel in the property landscape

Table 1 collects the exact status of the examples proved here and the relevant inherited examples. "Pass" means work-passive $C_G\ge0$ ($E''\ge0$); "Store" means $E'\ge0$; "CM" means completely monotone; "Son" means Sonine-admissible in $\mathcal L_1$.

| Kernel $G(t)$ (relaxation modulus) | positive | Pass $E''\ge0$ | Store $E'\ge0$ | CM | Son | Source |
|---|---:|---:|---:|---:|---:|---|
| springpot $c h_{1-\alpha}$, $0<\alpha<1$ | yes | yes | yes | yes | yes | §5.2 / P73-8 |
| uniform density $\mathbf1_{(0,1)}$ | yes | **no** ($E''=\sin\omega<0$) | yes ($E'=1-\cos\omega\ge0$) | no | no (bounded at $0$) | P73-8 Ex. 7.1 |
| triangular density $2(1-t)_+$ | yes | yes | yes | no | no (bounded) | P73-8 Ex. 7.3 |
| $G_*$ of (3.4) (autocorrelation of two intervals) | yes | **yes** ($E''\ge0$) | **no** ($E'_{2\pi/3}<0$) | no (rises on $(1,2)$) | no (bounded at $0$) | Theorem 3.4 here |
| $G(t)=e^{-t}$ | yes | yes | yes | yes | no (bounded) | P73-8 |
| m5 pair $k,\kappa$ ($\alpha=3/10,a=1,b=2$) | yes | yes (strict) | yes (strict) | **no** | yes | P73-5, P73-8 Thm. 3 |
| damped oscillator relaxation (4.17) | no (sign changes) | yes | no ($E'<0$ for $0<\omega<1$) | no | no (bounded) | Prop. 4.4 here |

For the damped oscillator $\widehat G=p/(p^2+p+1)$, an explicit computation gives on $p=i\omega$
\[
\widehat G(i\omega)=\frac{\omega^2+i\omega(1-\omega^2)}{(1-\omega^2)^2+\omega^2},
\]
so $C_G(\omega)=\Re\widehat G(i\omega)=\omega^2/D\ge0$, $E''(\omega)=\omega C_G(\omega)=\omega^3/D\ge0$, and $E'(\omega)=\omega S_G(\omega)$; since $S_G(\omega)=-\Im\widehat G(i\omega)=\omega(\omega^2-1)/D$, $E'(\omega)=\omega^2(\omega^2-1)/D$, which is negative for $0<\omega<1$. Thus this is a further (sign-changing) example of a work-passive kernel with $E'<0$, independently of $G_*$.

Consequences:
1. The two traditional inequalities $E'\ge0$ and $E''\ge0$ are **independent** even for nonnegative compactly supported kernels (Theorem 3.4, P73-8 Example 7.1).
2. Complete monotonicity is **strictly stronger** than work passivity plus positivity plus $E'\ge0$ (the triangular density is positive, work-passive and storage-positive but not CM). The kernel $G_*$ shows that positivity and work passivity alone do not even imply $E'\ge0$; the m5 pair shows that positivity, strict $E'>0$, $E''>0$ and Sonine admissibility still do not imply CM.
3. For CM/Maxwell–Wiechert kernels, $E'\ge0$ has the exact free-energy interpretation $\langle\Psi\rangle=A^2E'/4$ and $E''\ge0$ is automatic; away from CM, $E'$ need not be a valid storage modulus.

### 7.2 What is proved and what is inherited

**Inherited inputs used (not re-proved):**
- P73-8 Theorem 1 (work passivity $\Leftrightarrow C_G\ge0$, Abel extension), Theorem 2 (convex kernels passive), Theorem 3 (phase threshold for the m5 pair), Theorem 4 (Sonine $\leftrightarrow$ complete Bernstein), Theorem 5 (scale–Sonine rigidity).
- P73-5 (first-wave m5) local boundedness obstruction and the positive non-CM pair; P73-8 §4 properties of the same pair.
- Classical tools: Bernstein's theorem for CM functions, Bochner's theorem for positive-definite functions, Plancherel/Fourier series, standard Mittag–Leffler Laplace transform $\mathcal L\{E_\alpha(-\lambda t^\alpha)\}=p^{\alpha-1}/(p^\alpha+\lambda)$, and basic properties of $\zeta$.

**New exact results proved here:**
- Theorem 2.1 (periodic cycle-work formula) and Corollaries 2.2, 2.3; Proposition 2.5 (Abel power extension).
- Propositions 3.1–3.2 (two positive-real criteria), Theorem 3.4 (explicit positive work-passive kernel with negative storage modulus, exact values at $2\pi/3$), Corollary 3.5 (incomparability).
- Theorem 4.1 (Maxwell–Wiechert energy identity), Corollary 4.2 (springpot free energy and harmonic averages), Theorem 4.3 (self-adjoint detailed balance forces CM), Proposition 4.4 (damped oscillator counterexample), Proposition 4.5 (Bochner conservative realization of every continuous work-passive kernel).
- Proposition 5.1 (two moment sum rules), Corollary 5.2 (exact fractional Zener/Maxwell damping integral), exact formulas for springpot, fractional Kelvin–Voigt and fractional Zener, Theorem 5.3 (exact peak laws and monotonicity in $\alpha$).
- Theorem 6.1 (exact triangular hysteresis area with $\zeta(3-\alpha)$), Proposition 6.2 (exact finite ramp work), and the algebraic benchmark (6.6)–(6.8).

All symbolic and numerical checks are in `verify.py`; exact proofs do not rely on floating-point evaluations.

### 7.3 Open problems raised or left

1. **Positive Sonine kernel with $E''\ge0$ everywhere and $E'<0$ somewhere.** Our Theorem 3.4 provides the separation for continuous compactly supported positive kernels, and P73-8 gives the reverse separation; whether a *power-singular* positive Sonine kernel $G\in C_{-1,0}$ can satisfy $C_G\ge0$ everywhere while $E'(\omega)<0$ at some $\omega$ remains open. The example $G_*$ is bounded at $0$, so it is excluded from $\mathcal L_1$.
2. **Sharp loss-passivity criterion beyond Abel damping.** P73-8 §9.2 item 3 noted that a sharp intrinsic condition on locally integrable $G$ for $Q_G\ge0$ without exponential-order/Abel assumptions is missing. This remains open; our counterexample lies in $L^1$, where the criterion is exact.
3. **Inertia-free dissipative realization of non-CM passive kernels.** Proposition 4.5 gives a conservative positive-energy realization of every continuous work-passive kernel, and Theorem 4.3 shows a self-adjoint purely relaxational model forces CM. Whether every positive non-CM passive Sonine kernel (such as the m5 pair) admits some dissipative inertia-free positive free-energy realization with non-diagonal memory coupling is open. A negative answer would elevate CM to a necessary condition for quasi-static thermodynamic admissibility; a positive answer would require an explicit non-Maxwell internal variable structure.
4. **Nonlinear/aging/finite-strain extensions.** All results here are linear, isothermal, time-translation-invariant and scalar. Nonlinear contact friction with hereditary kernels, temperature coupling, and finite strain require separate entropy-production arguments; the linear counterexample $G_*$ already shows that pointwise positivity of "storage" and "loss" in frequency is not sufficient for a nonlinear free-energy construction.
5. **Higher-order Sonine and boundary defects.** The fractional models here are first-level Sonine ($n=1$). The arbitrary-order case ($n\ge2$) has initial-data/jet obstructions documented in the Sonine findings; their thermodynamic interpretation is not treated.

---

## 8. Verification materials

`verify.py` (output in `verify_output.txt`) checks:
1. Symbolic derivation of $G_*$ as autocorrelation of $h$, the formulas (3.5)–(3.6) for $C_{G_*},S_{G_*}$, and the exact values (3.8)–(3.9) at $\omega_0=2\pi/3$; numerical high-precision scan confirming $C_{G_*}\ge0$ and $S_{G_*}(2\pi/3)<0$.
2. Symbolic and numerical verification of the periodic cycle-work formula (2.1) for triangular and simple harmonic waves, and the closed form (6.3) for several $\alpha,A,T,c$ (Fourier truncation and quadrature).
3. Symbolic checks of the fractional Zener formulas (5.8), (5.22), (5.25) and their derivatives; numerical check of the damping integral (5.7) for several $\alpha,\tau$; monotonicity in $\alpha$.
4. Symbolic check of the Maxwell–Wiechert energy identity and the harmonic averages (4.8)–(4.9) for the springpot; numerical check of the sum rule (5.1) for $e^{-t}$ and (5.7) for Zener.
5. Verification of the damped oscillator example: $\Re\widehat G(i\omega)\ge0$, $G(t)$ sign change, energy balance $\dot\Psi=\sigma u-v^2$; and of the uniform density $E'=1-\cos\omega$, $E''=\sin\omega$.
6. Numerical check of the finite ramp formula (6.5) against direct time integration.
