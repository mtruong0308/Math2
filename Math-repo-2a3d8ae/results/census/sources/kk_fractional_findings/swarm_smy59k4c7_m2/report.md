# Fractional KK graviton dispersion: exact phase-space weight, emission threshold and group-velocity trichotomy

**Member:** m2 — **direction:** d7 — **swarm:** `smy59k4c7`
**Working directory:** `.ultramath/smy59k4c7/m2/`
**Verification:** `verify.py` → `verify_output.txt` (deterministic, 80-digit `mpmath`; ends in `ALL CHECKS PASSED`).

All statements below are proved in this report from the explicitly defined model; no literature-priority claim is made. Archived inputs are quoted only where marked and are separated in `sources.md`.

---

## 0. Setup and main result

Work in units in which a momentum has dimension of inverse length and an energy has dimension of inverse length (or restore $\hbar c$ at the end). Fix a momentum scale $\kappa_*>0$ and an order $\alpha>0$. For a Kaluza–Klein (KK) mode of mass $m>0$ define the **spectral fractional mass-shell dispersion**

$$
E_m(k):=\kappa_*^{\,1-\alpha}\bigl(k^2+m^2\bigr)^{\alpha/2},
\qquad k:=|\mathbf k|\ge 0 .
\tag{0.1}
$$

Equivalently, the one-particle Hamiltonian is the spectral fractional power
$H_{m,\alpha}=\kappa_*^{1-\alpha}(-\Delta_{\mathbb R^3}+m^2)^{\alpha/2}$;
at $\alpha=1$ it is the ordinary relativistic KK mode $E_m(k)=\sqrt{k^2+m^2}$.
This is a spectral fractional power of the mass-shell symbol, **not** the spatial fractional Laplacian $|\mathbf k|^{\alpha}$ and **not** a fractional internal-space Laplacian.

Define the one-particle phase-space density (with the standard $2\pi\delta$ convention)

$$
\rho_m(E):=\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\,2\pi\,\delta\!\bigl(E-E_m(k)\bigr),
\qquad
\Phi_m(Q):=\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\,2\pi\,\Theta\!\bigl(Q-E_m(k)\bigr).
\tag{0.2}
$$

### Theorem 1 (exact threshold, phase-space weight and cumulative weight)

Let $\alpha>0$, $m>0$, $\kappa_*>0$ and set

$$
E_{\rm th}(m,\alpha):=\kappa_*^{\,1-\alpha}m^{\alpha}.
\tag{0.3}
$$

1. **Threshold and monotonicity.** $E_m(k)$ is strictly increasing in $k\ge0$, with minimum $E_m(0)=E_{\rm th}(m,\alpha)$ and $E_m(k)\to\infty$ as $k\to\infty$. Hence a KK mode of mass $m$ can appear on shell in a process with centre-of-mass energy $Q$ only if $Q\ge E_{\rm th}(m,\alpha)$.
2. **Exact density.** For $E>E_{\rm th}(m,\alpha)$,
   $$
   \rho_m(E)=\frac{m^3}{\pi\alpha\,E_{\rm th}}\left(\frac{E}{E_{\rm th}}\right)^{\frac{2}{\alpha}-1}
   \sqrt{\left(\frac{E}{E_{\rm th}}\right)^{\frac{2}{\alpha}}-1}
   =\frac{m\,\kappa_*^{-\frac{2(1-\alpha)}{\alpha}}}{\pi\alpha}\,E^{\frac{2}{\alpha}-1}
   \sqrt{\left(\frac{E}{E_{\rm th}}\right)^{\frac{2}{\alpha}}-1},
   \tag{0.4}
   $$
   and $\rho_m(E)=0$ for $E<E_{\rm th}$.
3. **Exact cumulative weight.** For $Q>E_{\rm th}(m,\alpha)$,
   $$
   \Phi_m(Q)=\int_{E_{\rm th}}^Q\rho_m(E)\,dE
   =\frac{m^3}{3\pi}\left[\left(\frac{Q}{E_{\rm th}}\right)^{\frac{2}{\alpha}}-1\right]^{3/2}
   =\frac{k_{\max}(Q)^3}{3\pi},
   \tag{0.5}
   $$
   where $k_{\max}(Q)=m\sqrt{(Q/E_{\rm th})^{2/\alpha}-1}$, and $\Phi_m(Q)=0$ for $Q\le E_{\rm th}$.
4. **Exact asymptotic laws.** With $U:=E/E_{\rm th}$ and $\delta:=E-E_{\rm th}>0$,
   $$
   \rho_m(E_{\rm th}+\delta)
   =\frac{m^3}{\pi\alpha E_{\rm th}}\sqrt{\frac{2\delta}{\alpha E_{\rm th}}}
   \bigl(1+O(\delta/E_{\rm th})\bigr)
   \qquad(\delta\downarrow0),
   \tag{0.6}
   $$
   $$
   \rho_m(E)=\frac{\kappa_*^{-\frac{3(1-\alpha)}{\alpha}}}{\pi\alpha}\,
   E^{\frac{3}{\alpha}-1}\bigl(1+O((E_{\rm th}/E)^{2/\alpha})\bigr)
   \qquad(E\to\infty),
   \tag{0.7}
   $$
   $$
   \Phi_m(Q)=\frac{\kappa_*^{-\frac{3(1-\alpha)}{\alpha}}}{3\pi}\,
   Q^{\frac{3}{\alpha}}\bigl(1+O((E_{\rm th}/Q)^{2/\alpha})\bigr)
   \qquad(Q\to\infty).
   \tag{0.8}
   $$
5. **Low-energy effective mass.** As $k\downarrow0$,
   $$
   E_m(k)=\kappa_*^{1-\alpha}m^\alpha+\frac{k^2}{2M_{\rm eff}(m,\alpha)}+O(k^4),
   \qquad
   M_{\rm eff}(m,\alpha):=\frac{m^{2-\alpha}}{\alpha\,\kappa_*^{\,1-\alpha}}.
   \tag{0.9}
   $$
   In particular $E_m$ is analytic in $k^2$ at $k=0$ for every $\alpha>0$.

### Theorem 2 (group-velocity trichotomy and exact critical mass)

The group velocity is

$$
v_g(k):=\frac{dE_m}{dk}
=\alpha\kappa_*^{\,1-\alpha}k\bigl(k^2+m^2\bigr)^{\frac{\alpha}{2}-1}
\ge0 ,
\tag{0.10}
$$

with derivative

$$
v_g'(k)=\alpha\kappa_*^{\,1-\alpha}
\bigl(k^2+m^2\bigr)^{\frac{\alpha}{2}-2}
\Bigl[m^2+(\alpha-1)k^2\Bigr].
\tag{0.11}
$$

For $0<\alpha<1$ define the positive constants

$$
C(\alpha):=\frac{(1-\alpha)^{\frac{1-\alpha}{2}}}{(2-\alpha)^{\frac{2-\alpha}{2}}},
\qquad
x_c(\alpha):=\bigl[\alpha\,C(\alpha)\bigr]^{\frac{1}{1-\alpha}},
\qquad
m_c(\alpha):=\kappa_*\,x_c(\alpha).
\tag{0.12}
$$

Then:

1. **$\alpha=1$ (Lorentzian point).** $v_g(k)=k/\sqrt{k^2+m^2}\in(0,1)$ is strictly increasing with $\sup_{k\ge0}v_g(k)=1$, not attained at finite $k$. Every massive KK mode is strictly subluminal.
2. **$0<\alpha<1$ (finite-speed regime with a sharp mass threshold).** $v_g(0^+)=v_g(\infty)=0$ and $v_g$ has a unique global maximum at
   $$
   k_*(\alpha)=\frac{m}{\sqrt{1-\alpha}},
   \qquad
   v_{\max}(\alpha,m)
   :=\max_{k\ge0}v_g(k)
   =\alpha\left(\frac{m}{\kappa_*}\right)^{\alpha-1}C(\alpha).
   \tag{0.13}
   $$
   Since $0<\alpha C(\alpha)<\alpha<1$, one has $0<x_c(\alpha)<1$ and $0<m_c(\alpha)<\kappa_*$, and
   $$
   v_{\max}(\alpha,m)\lessgtr 1
   \quad\Longleftrightarrow\quad
   m\gtrless m_c(\alpha).
   \tag{0.14}
   $$
   More precisely:
   - if $m>m_c(\alpha)$, then $v_g(k)<1$ for all $k>0$ (globally subluminal);
   - if $m=m_c(\alpha)$, then $v_g(k)\le1$ with equality exactly at $k=k_*(\alpha)$;
   - if $0<m<m_c(\alpha)$, then there are unique $0<k_-<k_*<k_+<\infty$ with $v_g(k)=1$ at $k_\pm$, and $v_g(k)>1$ exactly on the open interval $(k_-,k_+)$.
3. **$\alpha>1$ (unbounded superluminal regime).** $v_g$ is strictly increasing from $0$ to $+\infty$; for every $m>0$ there is a unique $k_s>0$ with $v_g(k_s)=1$, and $v_g(k)>1$ for all $k>k_s$. In particular $\sup_{k\ge0}v_g(k)=+\infty$.

### Corollary 1 (KK circle: exact critical compactification radius)

Consider the ordinary KK masses $m_n=n/R$ ($n=1,2,\ldots$, circle circumference $2\pi R$) on which the dispersion (0.1) is imposed mode by mode.

- For $0<\alpha<1$ set $R_c(\alpha):=1/m_c(\alpha)=1/(\kappa_*x_c(\alpha))$. Then no massive KK mode has a superluminal velocity ($v_g\le1$ for all $k$ and all $n\ge1$) if and only if $R\le R_c(\alpha)$; all modes are strictly subluminal ($v_g<1$) if and only if $R<R_c(\alpha)$. If $R>R_c(\alpha)$, the lightest mode $n=1$ has a nonempty superluminal momentum window $(k_-,k_+)$. At $R=R_c(\alpha)$ the maximum speed of the lightest mode equals $1$ at $k=k_*(\alpha)$, while every $n\ge2$ is strictly subluminal.
- At $\alpha=1$ every mode is strictly subluminal for every $R$ (take $R_c=\infty$); for $\alpha>1$ every mode is superluminal at sufficiently large $k$ for every $R$ (take $R_c=0$).

Thus $(\alpha,R)\mapsto$ subluminality has a sharp boundary at $\alpha=1$ and at $R=R_c(\alpha)$.

### Corollary 2 (fractional emission threshold and comparison with the archived $\alpha=1$ bound)

For a mode of mass $m$ the emission threshold is (0.3). For the lightest KK mode $m=1/R$ and a process of centre-of-mass energy $Q>0$, the necessary on-shell condition $Q\ge E_{\rm th}(1/R,\alpha)$ is equivalent to

$$
R\ge R_{\min}(\alpha,Q):=\kappa_*^{\frac{1-\alpha}{\alpha}}Q^{-1/\alpha}.
\tag{0.15}
$$

At $\alpha=1$ this is the archived kinematic threshold $R\ge1/Q$ (in units $c=\hbar=1$: $R\ge c/(2\pi f)$ for $Q=2\pi f$). For $Q<\kappa_*$,

$$
\frac{R_{\min}(\alpha,Q)}{R_{\min}(1,Q)}
=\left(\frac{\kappa_*}{Q}\right)^{\frac{1-\alpha}{\alpha}}
\begin{cases}
>1,&0<\alpha<1,\\
=1,&\alpha=1,\\
<1,&\alpha>1.
\end{cases}
\tag{0.16}
$$

Hence a sub-Lorentzian spectral fractional mass-shell ($0<\alpha<1$) **strengthens** the kinematic no-go of the archived $\alpha=1$ analysis for all sub-scale energies $Q<\kappa_*$, while $\alpha>1$ weakens it.

---

## 1. Proof of Theorem 1

### 1.1 Threshold and monotonicity

Since $k\mapsto(k^2+m^2)^{\alpha/2}$ is strictly increasing for $k\ge0$ when $\alpha>0$ and $m>0$,

$$
E_m(0)=\kappa_*^{1-\alpha}m^\alpha=E_{\rm th}(m,\alpha),
\qquad
E_m(k)=E_{\rm th}\left(1+\frac{k^2}{m^2}\right)^{\alpha/2}\xrightarrow[k\to\infty]{}\infty ,
$$

and $E_m(k)>E_{\rm th}$ for $k>0$. This proves item 1.

### 1.2 Exact density and cumulative weight

Let $A:=\kappa_*^{1-\alpha}$. Differentiating (0.1),

$$
E_m'(k)=\alpha A k(k^2+m^2)^{\alpha/2-1}>0\qquad(k>0).
\tag{1.1}
$$

By spherical symmetry and the change of variables $E=E_m(k)$,

$$
\rho_m(E)
=\int_0^\infty\frac{4\pi k^2\,dk}{(2\pi)^3}\,2\pi\,\delta(E-E_m(k))
=\frac{k(E)^2}{\pi\,E_m'(k(E))}
\qquad(E>E_{\rm th}),
\tag{1.2}
$$

where $k(E)>0$ is the unique solution of $E_m(k)=E$. From (0.1),

$$
k(E)^2+m^2=(E/A)^{2/\alpha}
=E^{2/\alpha}\kappa_*^{-\frac{2(1-\alpha)}{\alpha}},
\qquad
k(E)=m\sqrt{\left(\frac{E}{E_{\rm th}}\right)^{2/\alpha}-1},
\tag{1.3}
$$

where the last identity uses $E_{\rm th}^{2/\alpha}=\kappa_*^{2(1-\alpha)/\alpha}m^2$. Substituting (1.1) and (1.3) into (1.2) gives the first equality in (0.4):

$$
\rho_m(E)
=\frac{m\,\kappa_*^{-\frac{2(1-\alpha)}{\alpha}}}{\pi\alpha}
E^{\frac{2}{\alpha}-1}
\sqrt{\left(\frac{E}{E_{\rm th}}\right)^{2/\alpha}-1}.
\tag{1.4}
$$

Using again $\kappa_*^{-2(1-\alpha)/\alpha}E_{\rm th}^{2/\alpha}=m^2$ gives the second (equivalent) form in (0.4). Since $k(E)^2/(\pi E_m')>0$ for $E>E_{\rm th}$ and no root exists for $E<E_{\rm th}$, the density vanishes below threshold.

For the cumulative weight, the ball $\{k:E_m(k)\le Q\}$ has radius $k_{\max}(Q)$ determined by (1.3), so

$$
\Phi_m(Q)=2\pi\cdot\frac{4\pi k_{\max}^3/3}{(2\pi)^3}
=\frac{k_{\max}^3}{3\pi}.
\tag{1.5}
$$

Independently, with $u=(E/E_{\rm th})^{2/\alpha}$ one has $E=E_{\rm th}u^{\alpha/2}$ and $dE=(\alpha/2)E_{\rm th}u^{\alpha/2-1}du$, hence

$$
\int_{E_{\rm th}}^Q\rho_m(E)\,dE
=\frac{m^3}{\pi\alpha E_{\rm th}}\int_1^U
u^{1-\alpha/2}\sqrt{u-1}\,
\frac{\alpha}{2}u^{\alpha/2-1}\,du
=\frac{m^3}{2\pi}\int_1^U\sqrt{u-1}\,du
=\frac{m^3}{3\pi}(U-1)^{3/2}.
\tag{1.6}
$$

Combined with $k_{\max}=m\sqrt{U-1}$, this proves (0.5).

### 1.3 Asymptotics and low-energy expansion

Near threshold, write $E=E_{\rm th}(1+\varepsilon)$ with $\varepsilon=\delta/E_{\rm th}\downarrow0$. Then
$(E/E_{\rm th})^{2/\alpha}-1=\frac{2}{\alpha}\varepsilon+O(\varepsilon^2)$ and
$(E/E_{\rm th})^{2/\alpha-1}=1+O(\varepsilon)$, so (0.4) gives (0.6).

For $E\to\infty$, the right side of (1.4) satisfies
$\sqrt{(E/E_{\rm th})^{2/\alpha}-1}=(E/E_{\rm th})^{1/\alpha}\bigl(1+O((E_{\rm th}/E)^{2/\alpha})\bigr)$;
collecting powers gives
$$
\frac{m\,\kappa_*^{-2(1-\alpha)/\alpha}}{\pi\alpha}E^{2/\alpha-1}\cdot\frac{E^{1/\alpha}}{E_{\rm th}^{1/\alpha}}
=\frac{\kappa_*^{-3(1-\alpha)/\alpha}}{\pi\alpha}E^{3/\alpha-1},
$$
because $m/E_{\rm th}^{1/\alpha}=\kappa_*^{(\alpha-1)/\alpha}$. This is (0.7). Equation (0.8) follows similarly from (0.5) and
$m^3/E_{\rm th}^{3/\alpha}=\kappa_*^{-3(1-\alpha)/\alpha}$.

Finally,
$(k^2+m^2)^{\alpha/2}=m^\alpha\bigl(1+\tfrac{\alpha}{2}k^2/m^2+O(k^4)\bigr)$,
which gives (0.9) after multiplication by $\kappa_*^{1-\alpha}$. This completes Theorem 1. $\square$

---

## 2. Proof of Theorem 2

Differentiating (0.1) gives (0.10). A second differentiation gives

$$
v_g'(k)
=\alpha\kappa_*^{1-\alpha}(k^2+m^2)^{\alpha/2-2}
\left[(k^2+m^2)+(\alpha-2)k^2\right]
=\alpha\kappa_*^{1-\alpha}(k^2+m^2)^{\alpha/2-2}
\left[m^2+(\alpha-1)k^2\right],
$$

which is (0.11). The three cases follow from the sign of the bracket.

### 2.1 Case $\alpha=1$

Here $v_g(k)=k/\sqrt{k^2+m^2}$ is strictly increasing (the bracket in (0.11) is $m^2>0$) and satisfies $v_g(k)<1$ for all finite $k$ and $v_g(k)\to1$ as $k\to\infty$. This proves item 1.

### 2.2 Case $0<\alpha<1$

The bracket in (0.11) is positive for $0<k<k_*:=m/\sqrt{1-\alpha}$, zero at $k_*$, and negative for $k>k_*$. Moreover
$v_g(0^+)=0$ and
$v_g(k)\sim\alpha\kappa_*^{1-\alpha}k^{\alpha-1}\to0$ as $k\to\infty$ because $\alpha-1<0$. Hence $k_*$ is the unique global maximum. Substituting $k_*^2=m^2/(1-\alpha)$ into (0.10) gives
$$
v_g(k_*)
=\alpha\kappa_*^{1-\alpha}\frac{m}{\sqrt{1-\alpha}}
\left(\frac{m^2(2-\alpha)}{1-\alpha}\right)^{\frac{\alpha}{2}-1}
=\alpha\left(\frac{m}{\kappa_*}\right)^{\alpha-1}
\frac{(1-\alpha)^{\frac{1-\alpha}{2}}}{(2-\alpha)^{\frac{2-\alpha}{2}}}
=\alpha\left(\frac{m}{\kappa_*}\right)^{\alpha-1}C(\alpha),
$$
which is (0.13).

Now \(C(\alpha)>0\) and, because $0<(1-\alpha)^{\frac{1-\alpha}{2}}<1$ and $(2-\alpha)^{\frac{2-\alpha}{2}}>1$, we have $0<C(\alpha)<1$; hence $0<\alpha C(\alpha)<\alpha<1$ and $0<x_c(\alpha)<1$. Since $\alpha-1<0$, the map $m\mapsto\alpha(m/\kappa_*)^{\alpha-1}C(\alpha)$ is strictly decreasing on $(0,\infty)$ and equals $1$ precisely when
$(m/\kappa_*)^{1-\alpha}=\alpha C(\alpha)$, i.e. $m=m_c(\alpha)=\kappa_*x_c(\alpha)$. This proves (0.14) and the three subcases:

- $m>m_c$: $v_g(k_*)=v_{\max}<1$, so $v_g(k)<1$ for all $k>0$ by (0.11) and the endpoint limits.
- $m=m_c$: $v_g(k_*)=1$ and $v_g(k)<1$ for $k\ne k_*$.
- $m<m_c$: $v_g(k_*)>1$, while $v_g(0^+)=0$ and $\lim_{k\to\infty}v_g=0$. Since $v_g$ is strictly increasing on $(0,k_*)$ and strictly decreasing on $(k_*,\infty)$, the intermediate value theorem gives exactly one root $k_-\in(0,k_*)$ and one root $k_+\in(k_*,\infty)$ of $v_g=1$, with $v_g>1$ precisely on $(k_-,k_+)$. This proves item 2.

### 2.3 Case $\alpha>1$

The bracket in (0.11) is $m^2+(\alpha-1)k^2>0$ for all $k>0$, so $v_g$ is strictly increasing. Since $v_g(0^+)=0$ and
$v_g(k)\sim\alpha\kappa_*^{1-\alpha}k^{\alpha-1}\to\infty$ as $k\to\infty$ (now $\alpha-1>0$), there is a unique $k_s>0$ with $v_g(k_s)=1$; then $v_g<1$ on $(0,k_s)$ and $v_g>1$ on $(k_s,\infty)$. This proves item 3 and Theorem 2. $\square$

---

## 3. Proof of the corollaries

### 3.1 Corollary 1

For the ordinary KK tower $m_n=n/R$ ($n=1,2,\dots$), for $0<\alpha<1$ the function $m\mapsto v_{\max}(\alpha,m)$ is strictly decreasing (it is a positive constant times $m^{\alpha-1}$). Therefore all modes are globally subluminal iff the lightest mass satisfies $m_1=1/R\ge m_c(\alpha)$, i.e. $R\le1/m_c(\alpha)=R_c(\alpha)$. If $R>R_c(\alpha)$ then $m_1<m_c(\alpha)$ and item 2 of Theorem 2 supplies the superluminal window for $n=1$. At $R=R_c(\alpha)$ the equality case $m_1=m_c(\alpha)$ gives $v_{\max}=1$ at $k=k_*(\alpha)$ for $n=1$, while every $m_n=n/R\ge2m_1>m_c(\alpha)$ is strictly subluminal. The statements at $\alpha=1$ and $\alpha>1$ follow immediately from items 1 and 3 of Theorem 2.

### 3.2 Corollary 2

For $m=1/R$, condition $Q\ge E_{\rm th}(m,\alpha)=\kappa_*^{1-\alpha}R^{-\alpha}$ is equivalent to $R^\alpha\ge\kappa_*^{1-\alpha}Q^{-1}$, hence to $R\ge\kappa_*^{(1-\alpha)/\alpha}Q^{-1/\alpha}=R_{\min}(\alpha,Q)$. At $\alpha=1$, $R_{\min}(1,Q)=1/Q$. The ratio (0.16) is elementary:
$R_{\min}(\alpha,Q)/R_{\min}(1,Q)=\kappa_*^{(1-\alpha)/\alpha}Q^{(1-1/\alpha)}
=(\kappa_*/Q)^{(1-\alpha)/\alpha}$.
For $Q<\kappa_*$ the factor $\kappa_*/Q>1$, giving the stated signs. $\square$

---

## 4. Verification summary

`verify.py` checks deterministically (80-digit `mpmath`, symbolic `sympy`, no network, no randomness):

1. Symbolically: $dE_m/dk$, the factorisation (0.11), the maximum value (0.13) at $k_*$, $\Phi_m'(Q)=\rho_m(Q)$, and the exact $\alpha=1$ and $\alpha=2$ reductions.
2. Numerically on a grid of $\alpha,m,\kappa_*$: the closed-form $\rho_m(E)$ against the direct coarea evaluation $k(E)^2/(\pi E_m'(k(E)))$ (max relative error $\sim10^{-80}$); $\Phi_m(Q)$ against an independent quadrature of $\rho_m$ (max relative error $\sim10^{-80}$); positivity and vanishing below threshold.
3. Asymptotics (0.6)–(0.8) and the low-energy expansion (0.9).
4. The group-velocity formula, its maximum (0.13), the exact critical-mass criterion (0.14), existence of the superluminal window when $m<m_c$, strict subluminality at $\alpha=1$, and the unique speed-one crossing and unboundedness for $\alpha>1$.
5. The exact value $x_c(1/2)=1/(2\cdot3^{3/2})$ (numerically verified to 70 digits), the KK critical radius $R_c(\alpha)$ of Corollary 1, and the emission bound ratio (0.16).

The saved output is `verify_output.txt`; it ends in `ALL CHECKS PASSED`.

---

## 5. Scope, limitations and what is not claimed

- **Model status.** Equation (0.1) is a specified phenomenological dispersion: the spectral fractional power of the KK mass-shell Hamiltonian. It is not derived from a covariant local higher-derivative action, a string compactification, or a consistent quantum-gravity EFT, and no claim is made that it admits a local stress tensor or a unitary Lorentz-covariant completion for $\alpha\ne1$. The archived Poincaré-rigidity result (see §6) is consistent with this: among sharp rotation-invariant single-particle mass shells only the relativistic one ($\alpha=1$ here) is Poincaré covariant.
- **Single-particle kinematics only.** Theorem 1 is the exact one-particle phase-space volume for the dispersion (0.1). It does not include spin-2 polarization sums, KK-graviton couplings, matrix elements, loop corrections, or a source model; those are process-dependent. Corollary 2 is a necessary kinematic on-shell condition, not a production rate.
- **Tower.** For Corollaries 1–2 the KK masses are taken to be the standard circle masses $m_n=n/R$; the internal-space operator itself is not changed. The theorem is mode-by-mode and does not assert spectral-zeta/Casimir identities for a fractional internal-space Laplacian (that is the separate direction d1).
- **Scale $\kappa_*$.** For $\alpha\ne1$ the dispersion requires a momentum scale $\kappa_*$; all formulas retain it explicitly. At $\alpha=1$ it drops out, recovering the standard relativistic dispersion. Numerical checks use dimensionless values of $m/\kappa_*$ and $Q/\kappa_*$.
- **Parameter range.** The theorem is proved for every real $\alpha>0$ and $m>0$. The physically distinguished cases are $0<\alpha<1$, $\alpha=1$ and $\alpha>1$; the $\alpha=2$ case is the quadratic ($E\propto k^2+m^2$) limit checked separately.
- **No literature-priority claim.** No claim is made about prior occurrence of (0.1) or of the phase-space formula in the literature.

---

## 6. Relation to archived work

1. **Archived fractional Klein–Gordon dispersion (distinct operator).**
   `results/fractional_quantum_mechanics_findings.tex`, Part IV, Theorems 3.1–3.2 studies the *space-fractional* Klein–Gordon equation with
   $\omega_\alpha(p)=c\sqrt{\kappa_*^{2-\alpha}|p|^\alpha+\mu^2}$.
   For $0<\alpha<2$ that dispersion is non-analytic at $p=0$ and its group velocity is unbounded as $p\downarrow0$ for $\alpha<1$, has the threshold $\eta_c(\alpha)$ for $1<\alpha<2$, and is uniformly subluminal only at $\alpha=2$. The present dispersion (0.1) is instead analytic in $k^2$ at $k=0$ for every $\alpha$ (Theorem 1(5)); its group speed vanishes at $k\downarrow0$ for massive modes and its critical order is $\alpha=1$, not $\alpha=2$, with the new critical mass $m_c(\alpha)$ of (0.12). Nothing in Theorems 1–2 re-proves an archived formula; the archived space-fractional group-velocity classification is used only as contrast.
2. **Archived Poincaré rigidity.**
   `results/fractional_qft_string_findings.tex`, Proposition 2 (Poincaré rigidity) proves that among sharp rotation-invariant positive-energy one-particle dispersions only $f(|p|)=c|p|$ or $\sqrt{c^2|p|^2+m^2}$ can be Poincaré covariant; among the archived space-fractional family only $s=1$. Our $\alpha=1$ member is exactly the massive relativistic case, and all $\alpha\ne1$ members are non-covariant; the proposition is quoted as context, not reproved.
3. **Archived KK graviton phenomenology and roadmap.**
   `results/kk_findings/d6_kk_graviton_bounds/report.md` §3, item [D3](e) and [O6] derives the $\alpha=1$ kinematic obstruction $m_{\rm KK}=1/R$, hence $R\ge1/\omega=c/(2\pi f)$ for on-shell massive KK-tower emission from binaries. `results/kk_roadmap.md` item F7 records the exact massive-KK-tower spectral power as open. Corollary 2 contains the archived $\alpha=1$ bound as the special case $\alpha=1$ and extends the threshold comparison to spectral fractional dispersion; it is not a claim to have computed the full spin-2 5D/4D spectral power or a binary source model.
4. **Distinctness from the other board directions.**
   The present report uses neither a fractional internal-space Laplacian (d1), nor p-adic operators (d2), nor a fractional transverse Poisson problem (d3), nor a fractional Gregory–Laflamme operator (d4), nor the Goldberger–Wise radion potential (d5), nor fractional FLRW dynamics (d6), nor Caputo time-fractional KK-mode evolution (d8). It settles the mode-level fractional KK graviton dispersion/emission-threshold question of direction d7.

---

## 7. Files

- `report.md` — this report (statement, proof, scope, relation to archived work).
- `sources.md` — separation of archived inputs from new material.
- `verify.py` — deterministic symbolic/numerical verification.
- `verify_output.txt` — saved output, ending in `ALL CHECKS PASSED`.
