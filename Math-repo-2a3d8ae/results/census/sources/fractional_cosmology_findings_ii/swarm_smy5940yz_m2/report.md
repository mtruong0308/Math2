# Fractional cosmological perturbations on the exact Caputo–FLRW dust background: exact growth equation, sharp Jeans thresholds, and asymptotic growth indices

**Member:** `m2` (swarm `smy5940yz`, direction `d1`)  
**Status:** one self-contained theorem package with complete proofs, explicit constants, and deterministic verification (`verify.py`, saved output `verify_output.txt`, 53 checks, `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result in one paragraph

We study linear scalar perturbations of the exact Caputo–FLRW dust background of the archived Theorem 6 (Part IV of Volume I, swarm `smy3iinmw`). For the spatially flat background metric $ds^2=-dt^2+a_*(t)^2\delta_{ij}dx^idx^j$ with $q_*(t)=a_*(t)^{3/2}=Q\Phi_\alpha(t/T)$, $H=\dot a_*/a_*=2\dot q_*/(3q_*)$ and dust density $\rho_m=\rho_{m0}/a_*^3$, we first derive the classical linearized Euler–Poisson growth equation with a spectral fractional Poisson operator of order $s\in(0,2]$,

$$
\ddot\delta_{\mathbf k}+2H\dot\delta_{\mathbf k}
=\left(4\pi G\rho_m k^{2-s}-\frac{c_s^2k^2}{a_*^2}\right)\delta_{\mathbf k},
$$

and then pass to the exact **friction-free growth clock** $\xi=\int_{t_0}^t du/a_*(u)^2$, in which the classical equation is $\delta_{\mathbf k,\xi\xi}=Q_{\mathbf k}(\xi)\delta_{\mathbf k}$ with $Q_{\mathbf k}(\xi)=4\pi G\rho_{m0}k^{2-s}a(\xi)-c_s^2k^2a(\xi)^2$. Because the Caputo derivative is clock dependent, this clock choice is part of the controlled model definition. We define the fractional model in this clock as the sequential Caputo equation

$$
{}^C D_{0+}^{\alpha}\!\big({}^C D_{0+}^{\alpha}\delta_{\mathbf k}\big)=Q_{\mathbf k}(\xi)\,\delta_{\mathbf k},
\qquad \delta_{\mathbf k}(0)=\delta^0,\qquad ({}^C D_{0+}^{\alpha}\delta_{\mathbf k})(0)=0,
$$

equivalent to the first-order fractional Euler–Poisson pair and to the Volterra equation
$\delta_{\mathbf k}=\delta^0+I_{0+}^{2\alpha}(Q_{\mathbf k}\delta_{\mathbf k})$. For this model we prove:

1. **Well-posedness and regularity** for $\alpha\in(1/2,1)$, with an explicit global a priori bound.
2. **Sharp frequency thresholds.** The effective squared Jeans frequency has an exact sign census:
   $Q_{\mathbf k}\ge0$ on the whole interval iff $k\le k_J^T$,
   $Q_{\mathbf k}\le0$ on the whole interval iff $k\ge k_J^{(0)}=k_J(t_0)$,
   and exactly one sign change otherwise. Here
   $$k_J(t)=\left(\frac{4\pi G\rho_{m0}}{c_s^2a_*(t)}\right)^{1/s},\qquad
   k_J^T=\left(\frac{4\pi G\rho_{m0}}{c_s^2Q^{2/3}}\right)^{1/s}$$
   is **independent of $\alpha$**, while $k_J^{(0)}$ depends on the initial background value $a_*(t_0)$.
   For $k\le k_J^T$ the mode is positive and strictly increasing on the whole interval, with explicit two-sided bounds involving $E_{2\alpha}$; for $k\ge k_J^{(0)}$ it is nonincreasing while positive with $\delta'_{\mathbf k}\le0$; $k_J^{(0)}$ is the sharp initial-slope threshold.
3. **Bang-time growth law and growth index ($\alpha<3/4$).** With initial data at the bang $t_0=0$ (allowed iff $\alpha<3/4$, where the growth clock is finite at both endpoints), for every fixed mode
   $$\delta_{\mathbf k}(\xi)=\delta^0\Big[1+A_{\mathbf k}\,a(\xi)^{4(1-\alpha)}\big(1+o(1)\big)\Big],\qquad
   A_{\mathbf k}=4\pi G\rho_{m0}k^{2-s}C_a^{4\alpha-3}\frac{\Gamma(\beta'+1)}{\Gamma(\beta'+2\alpha+1)},$$
   with explicit $C_a$ and $\beta'=2\alpha/(3-4\alpha)$. For the standard growth rate $f_{\mathbf k}:=d\ln\delta_{\mathbf k}/d\ln a$ and $\Omega_m:=8\pi G\rho_m/(3H^2)$ one has $f_{\mathbf k}\to0$, $\Omega_m\to0$, and the growth index
   $$\gamma_{\mathbf k}:=\frac{\ln f_{\mathbf k}}{\ln\Omega_m}\;\longrightarrow\;\frac{4\alpha}{3}
   \qquad(\xi\downarrow0\;\Longleftrightarrow\;t\downarrow0).$$
4. **Late-time growth law and growth index (all $\alpha\in(1/2,1)$).** For every nondegenerate mode ($\delta_{\mathbf k}(\xi_T)\delta'_{\mathbf k}(\xi_T)\ne0$; automatic for $k\le k_J^T$), with $\sigma:=\xi_T-\xi\downarrow0$,
   $$f_{\mathbf k}(\xi)=\frac{\delta'_{\mathbf k}(\xi_T)}{\delta_{\mathbf k}(\xi_T)C_*}\,
   \sigma^{2-2\alpha}\big(1+o(1)\big),\qquad
   \Omega_m(\xi)=\frac{8\pi G\rho_{m0}a_T}{3C_*^2}\,\sigma^{4-4\alpha}\big(1+o(1)\big),$$
   with explicit $C_*>0$, so that $\gamma_{\mathbf k}=\ln|f_{\mathbf k}|/\ln\Omega_m\to\frac12$.
5. **Exact reductions.** At $\alpha=1$ the model is exactly the classical linear growth equation on the archived background; at $a\equiv1$ (static background, $H=0$) it reduces identically to the sequential equation of archived report `smy57uud3/m3`, with $Q_{\mathbf k}=\lambda_{\mathbf k}=4\pi G\rho_0k^{2-s}-c_s^2k^2$, and its Mittag–Leffler threshold is recovered.

All constants are explicit; all proofs are self-contained except for the archived background formulas from Theorem 6 and the standard Caputo/fractional-integral calculus, which are stated in Section 1 and Section 3.

---

## 1. Setup and the fractional growth equation

### 1.1 Archived background input

Fix $\alpha\in(1/2,1)$, $T>0$, $Q>0$, $\rho_{m0}>0$, $c_s>0$, $G>0$, $s\in(0,2]$. The archived Theorem 6 (Volume I, Part IV; equations (2.28)–(2.38) there) gives the unique stationary profile

$$
q_*(t)=Q\,\Phi_\alpha\!\left(\frac tT\right),\qquad
\Phi_\alpha(x):=(2\alpha-1)\int_0^x(x-u)^{\alpha-1}(1-u)^{\alpha-1}du
=\frac{2\alpha-1}{\alpha}x^\alpha\,{}_2F_1(1,1-\alpha;\alpha+1;x),
$$

with $0<t<T$, and the scale factor $a_*(t):=q_*(t)^{2/3}$. We use only the following archived facts:

- $q_*(t)>0$, $q_*'(t)>0$ on $(0,T)$, $q_*(0)=0$, $q_*(T)=Q$, so $a_*(t)$ is strictly increasing from $0$ to $a_T:=Q^{2/3}$;
- as $t\downarrow0$,
  $$
  q_*(t)=q_0\,t^\alpha\big(1+O(t)\big),
  \qquad q_0:=\frac{Q(2\alpha-1)}{\alpha T^\alpha},
  \qquad
  H(t)=\frac{\dot a_*}{a_*}=\frac{2\dot q_*}{3q_*}=\frac{2\alpha}{3t}+O(1);
  \tag{1.1}
  $$
- writing $\varepsilon:=1-t/T$, as $t\uparrow T$,
  $$
  q_*(t)=Q\Big[1+O(\varepsilon)+K_\alpha\,\varepsilon^{2\alpha-1}\Big],
  \qquad
  \dot q_*(t)=\frac Q T\Big[-K_\alpha(2\alpha-1)\varepsilon^{2\alpha-2}+O(1)\Big],
  \tag{1.2}
  $$
  with
  $$
  K_\alpha:=\frac{(2\alpha-1)\Gamma(\alpha)\Gamma(1-2\alpha)}{\Gamma(1-\alpha)}<0,
  \qquad
  H(t)=h_T\,\varepsilon^{-(2-2\alpha)}\big(1+o(1)\big),\quad
  h_T:=\frac{2}{3TQ}(-K_\alpha)(2\alpha-1)>0 .
  \tag{1.3}
  $$
- the effective density is $\rho_m(t)=\rho_{m0}/a_*(t)^3=\rho_{m0}/q_*(t)^2$.

The background is fixed; we do not re-derive it or its singularities.

### 1.2 Classical linear perturbations and the friction-free clock

Work on the flat three-torus $\mathbb T^3$ with comoving coordinates $x^i$, Fourier convention as in `smy57uud3/m3`, and write $\delta_{\mathbf k}$ for the density contrast $\delta\rho/\rho_m$ of a barotropic fluid with constant sound speed $c_s$ and potential perturbation $\varphi$. Linearizing the classical Euler–Poisson system in comoving coordinates, with the spatial Poisson operator replaced by the spectral fractional Laplacian $(-\Delta_x)^{s/2}$ of Fourier multiplier $k^s$ (the same convention as `smy57uud3/m3`), gives for each mode $\mathbf k\in\mathbb Z^3\setminus\{0\}$, $k=|\mathbf k|$:

$$
\dot\delta_{\mathbf k}=-i\,\mathbf k\cdot\mathbf u_{\mathbf k},
\qquad
\dot{\mathbf u}_{\mathbf k}+2H\mathbf u_{\mathbf k}
=-i\mathbf k\,\frac{c_s^2}{a_*^2}\delta_{\mathbf k}-\frac{i\mathbf k}{a_*^2}\varphi_{\mathbf k},
\qquad
k^s\varphi_{\mathbf k}=-4\pi G\rho_m a_*^2\,\delta_{\mathbf k}.
\tag{1.4}
$$

(The $2H$ friction and the $a_*^{-2}$ factors are the standard comoving-frame linearization on a flat FLRW metric; the elimination of the first-order system to (1.5) and the subsequent change to the growth clock are verified symbolically in `verify.py`.) Eliminating the potential and projecting onto longitudinal velocity gives, with
$w_{\mathbf k}:=\mathbf k\cdot\mathbf u_{\mathbf k}/k$ and $C_{\mathbf k}(t):=c_s^2/a_*^2-4\pi G\rho_m/k^s$,
$$
\dot\delta_{\mathbf k}=-ik\,w_{\mathbf k},
\qquad
\dot w_{\mathbf k}+2H w_{\mathbf k}=-ik\,C_{\mathbf k}(t)\,\delta_{\mathbf k},
\qquad
\ddot\delta_{\mathbf k}+2H\dot\delta_{\mathbf k}
=\mu_{\mathbf k}(t)\,\delta_{\mathbf k},
\tag{1.5}
$$
where
$$
\mu_{\mathbf k}(t):=4\pi G\rho_{m0}k^{2-s}a_*(t)^{-3}-c_s^2k^2a_*(t)^{-2}.
\tag{1.6}
$$

Now define the growth clock
$$
\xi=\xi(t):=\int_{t_0}^{t}\frac{du}{a_*(u)^2},\qquad
\xi_T:=\lim_{t\uparrow T}\xi(t),
\qquad
a(\xi):=a_*(t(\xi)),
\tag{1.7}
$$
where the initial time $t_0$ satisfies

- either $t_0\in(0,T)$, in which case $\xi_T<\infty$ for every $\alpha\in(1/2,1)$;
- or $t_0=0$, which is admissible exactly when $\alpha<3/4$: near $t=0$, $a_*(t)^{-2}\asymp t^{-4\alpha/3}$ is integrable iff $4\alpha/3<1$; near $t=T$, $a_*(t)^{-2}\to a_T^{-2}<\infty$, so in that case $0<\xi_T<\infty$ as well.

We write $a_0:=a_*(t_0)$ (so $a_0=0$ when $t_0=0$) and $a_T=Q^{2/3}$. Since $a_*$ is strictly increasing, $a:[0,\xi_T]\to[a_0,a_T]$ is continuous and strictly increasing.

Changing variables in (1.5) with $\dot{}=a_*^{-2}d/d\xi$ gives the **exact classical friction-free equation**
$$
\ddot\delta_{\mathbf k}+2H\dot\delta_{\mathbf k}=a_*^{-4}\delta_{\mathbf k,\xi\xi},
\qquad\text{hence}\qquad
\delta_{\mathbf k,\xi\xi}=Q_{\mathbf k}(\xi)\,\delta_{\mathbf k},
\tag{1.8}
$$
where
$$
Q_{\mathbf k}(\xi):=4\pi G\rho_{m0}k^{2-s}a(\xi)-c_s^2k^2a(\xi)^2
=c_s^2k^2a(\xi)\big(a_J(k)-a(\xi)\big),
\qquad
a_J(k):=\frac{4\pi G\rho_{m0}}{c_s^2k^s}.
\tag{1.9}
$$
Indeed $a_*^4\mu_{\mathbf k}=4\pi G\rho_{m0}k^{2-s}a_*-c_s^2k^2a_*^2=Q_{\mathbf k}$.

Equivalently, in the clock $\xi$ the classical first-order system (1.5) reads
$$
\delta_{\mathbf k,\xi}=-ikW_{\mathbf k},\qquad
W_{\mathbf k,\xi}=\frac{i}{k}Q_{\mathbf k}(\xi)\delta_{\mathbf k},
\qquad W_{\mathbf k}:=a_*^2w_{\mathbf k}.
\tag{1.10}
$$

### 1.3 The fractional model

The left Caputo derivative $^C D_{0+}^{\alpha}$ is not invariant under nonlinear changes of the time variable (archived Part IV, Theorem 3). Any fractional extension of (1.5) or (1.8) therefore requires a clock choice, which is part of the model definition. We define the model in the friction-free clock $\xi$ of (1.7), where the classical equation has the normal form (1.8) and reduces exactly to the static equation of `smy57uud3/m3` when $a\equiv1$.

**Definition (fractional growth model).** For each mode $\mathbf k\ne0$, the fractional perturbation pair $(\delta_{\mathbf k},W_{\mathbf k})$ solves, on $0<\xi<\xi_T$,
$$
{}^C D_{0+}^{\alpha}\delta_{\mathbf k}=-ikW_{\mathbf k},
\qquad
{}^C D_{0+}^{\alpha}W_{\mathbf k}=\frac{i}{k}Q_{\mathbf k}(\xi)\delta_{\mathbf k},
\qquad
\delta_{\mathbf k}(0)=\delta^0,\quad W_{\mathbf k}(0)=0,
\tag{1.11}
$$
where $^C D_{0+}^{\alpha}$ is the left Caputo derivative anchored at $\xi=0$, and $I_{0+}^{\beta}$ denotes the Riemann–Liouville integral
$I_{0+}^{\beta}f(\xi)=\Gamma(\beta)^{-1}\int_0^\xi(\xi-u)^{\beta-1}f(u)\,du$.
Equivalently, setting $z_{\mathbf k}:={}^C D_{0+}^{\alpha}\delta_{\mathbf k}=-ikW_{\mathbf k}$,
$$
{}^C D_{0+}^{\alpha}\!\big({}^C D_{0+}^{\alpha}\delta_{\mathbf k}\big)=Q_{\mathbf k}(\xi)\delta_{\mathbf k},
\qquad
\delta_{\mathbf k}(0)=\delta^0,\quad ({}^C D_{0+}^{\alpha}\delta_{\mathbf k})(0)=0,
\tag{1.12}
$$
and (for continuous $Q_{\mathbf k}$) equivalently the Volterra equation
$$
\boxed{\;\delta_{\mathbf k}(\xi)=\delta^0+\frac{1}{\Gamma(2\alpha)}
\int_0^\xi(\xi-u)^{2\alpha-1}Q_{\mathbf k}(u)\delta_{\mathbf k}(u)\,du.\;}
\tag{1.13}
$$

**Remark 1.1 (clock choice and scope).** Equation (1.13)/(1.12) is the definition of the controlled model analysed here. The identity (1.8) and the reduction $Q_{\mathbf k}=a_*^4\mu_{\mathbf k}$ are exact classical statements; the step from (1.8) to (1.12) is the fractionalization assumption. A Caputo-in-cosmic-time model with the $2H$ friction term is a different model and is not analysed here. This is recorded again in Section 5.

---

## 2. Main theorem

Throughout, let $\alpha\in(1/2,1)$, $s\in(0,2]$, $G,\rho_{m0},c_s,Q,T>0$, $\mathbf k\in\mathbb Z^3\setminus\{0\}$, $k=|\mathbf k|$, and let $t_0$ be admissible as in Section 1.2. Define
$$
k_J(t):=\left(\frac{4\pi G\rho_{m0}}{c_s^2\,a_*(t)}\right)^{1/s},
\qquad
k_J^T:=k_J(T)
=\left(\frac{4\pi G\rho_{m0}}{c_s^2Q^{2/3}}\right)^{1/s},
\qquad
k_J^{(0)}:=k_J(t_0)
\tag{2.1}
$$
(with $k_J^{(0)}:=+\infty$ when $t_0=0$). Then $k_J(t)$ is strictly decreasing, $a(\xi)\le a_J(k)\iff k\le k_J(t(\xi))$, and $k_J^T$ depends only on $G,\rho_{m0},c_s,s,Q$, not on $\alpha$.

**Theorem 1 (equivalence, well-posedness, regularity).**
1. For every initial couple $\delta^0,z^0\in\mathbb C$ there is a unique continuous solution $\delta_{\mathbf k}\in C[0,\xi_T]$ of
   $$
   \delta_{\mathbf k}(\xi)=\delta^0+\frac{z^0}{\Gamma(\alpha+1)}\xi^\alpha
   +\frac{1}{\Gamma(2\alpha)}\int_0^\xi(\xi-u)^{2\alpha-1}Q_{\mathbf k}(u)\delta_{\mathbf k}(u)\,du,
   \tag{2.2}
   $$
   and $z_{\mathbf k}:=z^0+I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})\in C[0,\xi_T]$ solves the corresponding first-order fractional system with $W_{\mathbf k}=(i/k)z_{\mathbf k}$ (so $W_{\mathbf k}(0)=(i/k)z^0$). If $z^0=0$, then $\delta_{\mathbf k}\in C^1[0,\xi_T]$ with $\delta_{\mathbf k}(0)=\delta^0$, $\delta_{\mathbf k}'(0)=0$,
   $$
   \delta_{\mathbf k}'(\xi)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi),\qquad
   z_{\mathbf k}(\xi)=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})(\xi),
   \tag{2.3}
   $$
   and (1.12) holds pointwise with continuous Caputo derivatives ${}^C D_{0+}^{\alpha}\delta_{\mathbf k}=z_{\mathbf k}$ and ${}^C D_{0+}^{\alpha}z_{\mathbf k}=Q_{\mathbf k}\delta_{\mathbf k}$.
2. With $q_{\max}:=\max_{[0,\xi_T]}|Q_{\mathbf k}|$, every solution of (2.2) satisfies
   $$
   |\delta_{\mathbf k}(\xi)|\le
   \left(|\delta^0|+\frac{|z^0|}{\Gamma(\alpha+1)}\xi^\alpha\right)
   E_{2\alpha}\!\big(q_{\max}\xi^{2\alpha}\big),\qquad 0\le\xi\le\xi_T,
   \tag{2.4}
   $$
   where $E_{2\alpha}(x)=\sum_{n\ge0}x^n/\Gamma(2\alpha n+1)$.

**Theorem 2 (sharp frequency thresholds and monotone sectors).** Assume $\delta^0>0$ and $z^0=0$.
1. **Exact sign census of $Q_{\mathbf k}$:**
   $$
   Q_{\mathbf k}(\xi)\ge0\ \ \forall\xi\in[0,\xi_T]
   \iff k\le k_J^T;
   \qquad
   Q_{\mathbf k}(\xi)\le0\ \ \forall\xi\in[0,\xi_T]
   \iff k\ge k_J^{(0)}.
   $$
   If $k_J^T<k<k_J^{(0)}$ (for $t_0=0$: if $k>k_J^T$), there is a unique $\xi_J\in(0,\xi_T)$ such that
   $$
   Q_{\mathbf k}>0\ \text{on }[0,\xi_J),\qquad Q_{\mathbf k}(\xi_J)=0,\qquad Q_{\mathbf k}<0\ \text{on }(\xi_J,\xi_T].
   \tag{2.5}
   $$
   Moreover $Q_{\mathbf k}>0$ on $[0,\xi_T)$ whenever $k\le k_J^T$.
2. **Nonnegative-frequency sector ($k\le k_J^T$):** for all $\xi\in[0,\xi_T]$,
   $$
   \delta_{\mathbf k}(\xi)\ge\delta^0>0,\qquad
   z_{\mathbf k}(\xi)\ge0,\qquad
   \delta_{\mathbf k}'(\xi)>0\ \ (\xi>0),
   $$
   and $\delta_{\mathbf k}$ is strictly increasing on $[0,\xi_T]$; in particular $\delta_{\mathbf k}(\xi_T)>\delta^0$ and $\delta_{\mathbf k}$ never vanishes.
3. **Nonpositive-frequency sector ($k\ge k_J^{(0)}$, so $t_0>0$):** put
   $\xi_*:=\inf\{\xi\in[0,\xi_T]:\delta_{\mathbf k}(\xi)=0\}$ (with $\inf\varnothing=\xi_T$). Then on $[0,\xi_*)$,
   $$
   \delta_{\mathbf k}(\xi)\le\delta^0,\qquad
   \delta_{\mathbf k}'(\xi)\le0,\qquad
   z_{\mathbf k}(\xi)\le0,
   $$
   and $\delta_{\mathbf k}$ is nonincreasing on $[0,\xi_*]$. If $k>k_J^{(0)}$ (or if $k=k_J^{(0)}<\infty$), then all three inequalities are strict on the indicated open intervals and $\delta_{\mathbf k}$ is strictly decreasing on $[0,\xi_*]$.
4. **Middle sector ($k_J^T<k<k_J^{(0)}$, or $k>k_J^T$ for $t_0=0$):** on $[0,\xi_J]$,
   $$
   \delta_{\mathbf k}(\xi)\ge\delta^0,\qquad \delta_{\mathbf k}'(\xi)>0\ \ (\xi>0),
   $$
   so $\delta_{\mathbf k}$ is strictly increasing on $[0,\xi_J]$ and $\delta_{\mathbf k}(\xi_J)>\delta^0$. On $(\xi_J,\xi_T]$ we assert no unconditional monotonicity of $\delta_{\mathbf k}$; the exact criterion is $\delta_{\mathbf k}'(\xi)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi)$, in which the positive memory from $[0,\xi_J]$ competes with the negative integrand from $(\xi_J,\xi]$.
5. **Sharp initial-slope threshold ($t_0>0$):**
   $$
   \delta_{\mathbf k}'(\xi)>0\ \text{for all sufficiently small }\xi>0
   \iff k<k_J^{(0)},
   $$
   $$
   \delta_{\mathbf k}'(\xi)<0\ \text{for all sufficiently small }\xi>0
   \iff k\ge k_J^{(0)}.
   $$
   If $t_0=0$, then $\delta_{\mathbf k}'(\xi)>0$ for all sufficiently small $\xi>0$ for every fixed $k$.

**Theorem 3 (explicit two-sided bounds in the nonnegative-frequency sector).** Let $k\le k_J^T$, $\delta^0>0$, $z^0=0$. Put
$$
q_{\min}:=\min_{[0,\xi_T]}Q_{\mathbf k}\ge0,\qquad
q_{\max}:=\max_{[0,\xi_T]}Q_{\mathbf k}\ge0.
$$
Then for every $\xi\in[0,\xi_T]$,
$$
\delta^0\left(1+\frac{q_{\min}}{\Gamma(2\alpha+1)}\xi^{2\alpha}\right)
\le \delta_{\mathbf k}(\xi)\le \delta^0 E_{2\alpha}\!\big(q_{\max}\xi^{2\alpha}\big),
\tag{2.6}
$$
and
$$
z_{\mathbf k}(\xi)\ge \frac{\delta^0q_{\min}}{\Gamma(\alpha+1)}\xi^\alpha,
\qquad
\delta_{\mathbf k}'(\xi)\ge\frac{\delta^0q_{\min}}{\Gamma(2\alpha)}\xi^{2\alpha-1}.
\tag{2.7}
$$
If $k<k_J^T$ then $q_{\min}>0$; at $k=k_J^T$ one has $q_{\min}=0$ and $q_{\max}>0$.

**Theorem 4 (bang-time growth law and growth index for $\alpha<3/4$).** Assume $1/2<\alpha<3/4$, $t_0=0$ (so $\xi(0)=0$ and $\xi_T<\infty$), $\delta^0>0$, $z^0=0$, and fix any $\mathbf k\ne0$. Put
$$
d_0:=1-\frac{4\alpha}{3}>0,\qquad
\beta':=\frac{2\alpha}{3d_0}=\frac{2\alpha}{3-4\alpha},\qquad
q_0:=\frac{Q(2\alpha-1)}{\alpha T^\alpha},
\tag{2.8}
$$
$$
C_a:=q_0^{2/3}\big(d_0q_0^{4/3}\big)^{\beta'},\qquad
M_{\mathbf k}:=4\pi G\rho_{m0}k^{2-s},
\tag{2.9}
$$
$$
C_{\mathbf k}:=M_{\mathbf k}C_a\frac{\Gamma(\beta'+1)}{\Gamma(\beta'+2\alpha+1)},\qquad
A_{\mathbf k}:=M_{\mathbf k}C_a^{4\alpha-3}\frac{\Gamma(\beta'+1)}{\Gamma(\beta'+2\alpha+1)}
=C_{\mathbf k}C_a^{-4(1-\alpha)},
\tag{2.10}
$$
$$
C_\Omega:=\frac{6\pi G\rho_{m0}}{\alpha^2}\,q_0^{-2/\alpha}
=\frac{8\pi G\rho_{m0}C_a}{3\beta'^2}\,C_a^{-3(1-\alpha)/\alpha}.
\tag{2.11}
$$
Then, as $\xi\downarrow0$ (equivalently $t\downarrow0$),
1. (growth law)
   $$
   \delta_{\mathbf k}(\xi)=\delta^0\Big[1+C_{\mathbf k}\xi^{\beta'+2\alpha}\big(1+o(1)\big)\Big]
   =\delta^0\Big[1+A_{\mathbf k}\,a(\xi)^{4(1-\alpha)}\big(1+o(1)\big)\Big];
   \tag{2.12}
   $$
2. (derivative and fractional velocity)
   $$
   \delta_{\mathbf k}'(\xi)=\delta^0C_{\mathbf k}(\beta'+2\alpha)\xi^{\beta'+2\alpha-1}\big(1+o(1)\big),
   \tag{2.13}
   $$
   $$
   z_{\mathbf k}(\xi)=\delta^0Z_{\mathbf k}\xi^{\beta'+\alpha}\big(1+o(1)\big),\qquad
   Z_{\mathbf k}:=M_{\mathbf k}C_a\frac{\Gamma(\beta'+1)}{\Gamma(\beta'+\alpha+1)};
   \tag{2.14}
   $$
3. (growth rate and index) with $f_{\mathbf k}:=d\ln\delta_{\mathbf k}/d\ln a$ and $\Omega_m:=8\pi G\rho_m/(3H^2)=8\pi G\rho_{m0}a/(3(d\ln a/d\xi)^2)$,
   $$
   f_{\mathbf k}(\xi)=4(1-\alpha)A_{\mathbf k}\,a(\xi)^{4(1-\alpha)}\big(1+o(1)\big)\to0,
   \tag{2.15}
   $$
   $$
   \Omega_m(\xi)=C_\Omega\,a(\xi)^{3(1-\alpha)/\alpha}\big(1+o(1)\big)\to0,\qquad
   \gamma_{\mathbf k}:=\frac{\ln f_{\mathbf k}}{\ln\Omega_m}\longrightarrow\frac{4\alpha}{3}.
   \tag{2.16}
   $$
   In addition, $d\ln f_{\mathbf k}/d\ln a\to4(1-\alpha)$ and $d\ln\Omega_m/d\ln a\to3(1-\alpha)/\alpha$.

**Theorem 5 (late-time growth law and growth index for all $\alpha\in(1/2,1)$).** Let $\alpha\in(1/2,1)$ and let $t_0$ be admissible (for $\alpha\ge3/4$ necessarily $t_0>0$). Assume $\delta^0>0$, $z^0=0$, and fix a mode $\mathbf k\ne0$ satisfying the nondegeneracy condition
$$
\delta_{\mathbf k}(\xi_T)\,\delta_{\mathbf k}'(\xi_T)\ne0
\tag{2.17}
$$
(the values are finite by Theorem 1). Put
$$
\sigma:=\xi_T-\xi,\qquad a_T:=Q^{2/3},\qquad
C_*:=h_T\,T^{2-2\alpha}a_T^{4\alpha-2}
=\frac{2(-K_\alpha)(2\alpha-1)}{3TQ}\,T^{2-2\alpha}Q^{\frac23(4\alpha-2)}>0.
\tag{2.18}
$$
Then, as $\sigma\downarrow0$ (equivalently $t\uparrow T$),
1. $$
   \frac{d\ln a}{d\xi}=C_*\,\sigma^{-(2-2\alpha)}\big(1+o(1)\big);
   \tag{2.19}
   $$
2. $$
   \Omega_m(\xi)=\frac{8\pi G\rho_{m0}a_T}{3C_*^2}\,\sigma^{4-4\alpha}\big(1+o(1)\big)\longrightarrow0;
   \tag{2.20}
   $$
3. $$
   f_{\mathbf k}(\xi)=\frac{\delta_{\mathbf k}'(\xi_T)}{\delta_{\mathbf k}(\xi_T)\,C_*}\,
   \sigma^{2-2\alpha}\big(1+o(1)\big)\longrightarrow0;
   \tag{2.21}
   $$
4. $$
   \gamma_{\mathbf k}:=\frac{\ln|f_{\mathbf k}|}{\ln\Omega_m}\longrightarrow\frac12,
   \qquad
   \frac{d\ln|f_{\mathbf k}|}{d\ln\sigma}\to2-2\alpha,\quad
   \frac{d\ln\Omega_m}{d\ln\sigma}\to4-4\alpha.
   \tag{2.22}
   $$
Moreover, if $k\le k_J^T$ then $\delta_{\mathbf k}(\xi_T)>\delta^0>0$ and
$\delta_{\mathbf k}'(\xi_T)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi_T)>0$, so (2.17) is automatic for all $k\le k_J^T$.

**Corollary 6 (classical and static limits).**
1. At $\alpha=1$, (1.12) is $\delta_{\mathbf k,\xi\xi}=Q_{\mathbf k}(\xi)\delta_{\mathbf k}$, which is equivalent on the original time interval to the classical growth equation (1.5), $\ddot\delta_{\mathbf k}+2H\dot\delta_{\mathbf k}=\mu_{\mathbf k}(t)\delta_{\mathbf k}$ with the fractional Poisson order $s$; for $s=2$ this is the standard Newtonian dust growth equation.
2. On a static background $a\equiv1$ ($H=0$, $\rho_m=\rho_0$), one has $\xi=t-t_0$, $Q_{\mathbf k}=\lambda_{\mathbf k}:=4\pi G\rho_0k^{2-s}-c_s^2k^2$, and the solution of (1.13) with $\delta^0,z^0=0$ is
   $$
   \delta_{\mathbf k}(\xi)=\delta^0E_{2\alpha}\!\big(\lambda_{\mathbf k}\xi^{2\alpha}\big),
   \tag{2.23}
   $$
   which is exactly the density mode of archived `smy57uud3/m3` Theorem 1 (with $\rho_0\leftrightarrow\rho_{m0}$), including its threshold $k_*(s)=(4\pi G\rho_0/c_s^2)^{1/s}$ and its $\alpha$-independence.

---

## 3. Proofs

### 3.1 Fractional integral facts

We use the Riemann–Liouville integral $I_{0+}^{\beta}$ and the left Caputo derivative $^C D_{0+}^{\alpha}=I_{0+}^{1-\alpha}\partial_\xi$ on absolutely continuous functions. For $\beta,\gamma>0$, $I_{0+}^{\beta}I_{0+}^{\gamma}=I_{0+}^{\beta+\gamma}$ on $L^1(0,\xi_T)$; if $g\in C[0,\xi_T]$ and $\beta>0$, then $I_{0+}^{\beta}g\in C[0,\xi_T]$; if $\beta>1$ and $g\in C[0,\xi_T]$, then
$$
\frac{d}{d\xi}I_{0+}^{\beta}g(\xi)=I_{0+}^{\beta-1}g(\xi),\qquad 0<\xi<\xi_T,
\tag{3.1}
$$
with the right side continuous on $[0,\xi_T]$ (and equal to $0$ at $\xi=0$ if $\beta>1$). These are standard; (3.1) follows by differentiating under the integral after the substitution $u\mapsto \xi-u$, since $\beta-2>-1$.

**Lemma 3.1 (monotonicity of $I_{0+}^{\beta}$ for $\beta>1$).** Let $\beta>1$ and $g\in C[0,\xi_T]$, $g\ge0$. Then for $0\le\xi_1<\xi_2\le\xi_T$,
$$
I_{0+}^{\beta}g(\xi_2)-I_{0+}^{\beta}g(\xi_1)
=\frac{1}{\Gamma(\beta)}
\left[
\int_0^{\xi_1}\Big((\xi_2-u)^{\beta-1}-(\xi_1-u)^{\beta-1}\Big)g(u)\,du
+\int_{\xi_1}^{\xi_2}(\xi_2-u)^{\beta-1}g(u)\,du
\right]\ge0.
\tag{3.2}
$$
If $g\not\equiv0$ on $[0,\xi_2]$ and $g\ge0$, the difference is $>0$; if $g\le0$, the difference is $\le0$, strictly $<0$ if $g\not\equiv0$.

**Proof.** Immediate from $\beta-1>0$, which makes $(\xi-u)^{\beta-1}$ increasing in $\xi$ for $\xi>u$. $\square$

**Lemma 3.2 (Abelian estimate).** Let $p,\gamma>0$ and let $g$ be continuous near $0$ with $g(0)=0$. Then
$$
I_{0+}^{\gamma}\!\big(\xi^{p}g(\xi)\big)(\xi)=o\!\big(\xi^{p+\gamma}\big)\qquad(\xi\downarrow0).
\tag{3.3}
$$
**Proof.** Given $\varepsilon>0$, choose $\delta>0$ such that $|g|\le\varepsilon$ on $[0,\delta]$. For $0<\xi<\delta$,
$$
\left|I_{0+}^{\gamma}(\xi^p g)(\xi)\right|
\le\frac{\varepsilon}{\Gamma(\gamma)}\int_0^\xi(\xi-u)^{\gamma-1}u^p\,du
=\varepsilon\frac{\Gamma(p+1)}{\Gamma(p+\gamma+1)}\xi^{p+\gamma}.
$$
Hence the limsup of the ratio to $\xi^{p+\gamma}$ is $\le\varepsilon\Gamma(p+1)/\Gamma(p+\gamma+1)$; letting $\varepsilon\downarrow0$ proves (3.3). $\square$

**Lemma 3.3 (fractional Gronwall).** Let $\beta>0$, $q\ge0$, $f\ge0$ continuous and nondecreasing (or bounded) on $[0,\xi_T]$, and $w\in C[0,\xi_T]$ satisfy
$$
0\le w(\xi)\le f(\xi)+\frac{q}{\Gamma(\beta)}\int_0^\xi(\xi-u)^{\beta-1}w(u)\,du.
$$
Then $w(\xi)\le f(\xi)+q\sum_{n\ge1}q^{n-1}I_{0+}^{n\beta}f(\xi)$. In particular, if $f\equiv c$ is constant, $w(\xi)\le c\,E_\beta(q\xi^\beta)$.

**Proof.** Iterating the inequality in the form $w\le f+qI^\beta w$ and using that $I^\beta$ is order-preserving gives
$$
w\le \sum_{k=0}^{n-1}q^k I^{k\beta}f+q^n I^{n\beta}w\le \sum_{k=0}^{n-1}q^k I^{k\beta}f+q^n\frac{\xi^{n\beta}}{\Gamma(n\beta+1)}\|w\|_\infty .
$$
The last term tends to $0$ as $n\to\infty$ because $\Gamma(n\beta+1)$ grows faster than any exponential; hence the claim. (For constant $f=c$, $I^{k\beta}c=c\xi^{k\beta}/\Gamma(k\beta+1)$.) $\square$

### 3.2 Proof of Theorem 1

Since $a$ is continuous and strictly increasing on $[0,\xi_T]$, $Q_{\mathbf k}\in C[0,\xi_T]$. For $z^0=0$, write (2.2) as
$$
\delta=\delta^0+K\delta,\qquad
(Kf)(\xi):=\frac{1}{\Gamma(2\alpha)}\int_0^\xi(\xi-u)^{2\alpha-1}Q_{\mathbf k}(u)f(u)\,du.
\tag{3.4}
$$
For $2\alpha>1$ the kernel $(\xi-u)^{2\alpha-1}$ is continuous and bounded on the triangle $0\le u\le\xi\le\xi_T$, so $K$ is a compact Volterra operator on $C[0,\xi_T]$. Explicitly, for every $n\ge1$ and $f\in C[0,\xi_T]$,
$$
|(K^nf)(\xi)|\le q_{\max}^n\,\|f\|_\infty\,\frac{\xi^{2\alpha n}}{\Gamma(2\alpha n+1)},
\tag{3.5}
$$
proved by induction using the Beta integral
$$
\int_0^\xi\frac{(\xi-u)^{2\alpha-1}u^{2\alpha(n-1)}}{\Gamma(2\alpha)\Gamma(2\alpha(n-1)+1)}\,du
=\frac{\xi^{2\alpha n}}{\Gamma(2\alpha n+1)}.
$$
Hence $\sum_{n\ge0}\|K^n\|_{C\to C}<\infty$, and the Picard/Neumann series
$$
\delta_{\mathbf k}(\xi)=\sum_{n=0}^{\infty}\big(K^n\delta^0\big)(\xi),
\qquad K^0\delta^0:=\delta^0,
\tag{3.6}
$$
converges uniformly; in particular (3.4), with $z^0=0$, has a unique continuous solution. For general $z^0$, apply the same argument to $\delta=\delta_{\mathrm{free}}+K\delta$ with $\delta_{\mathrm{free}}(\xi)=\delta^0+z^0\xi^\alpha/\Gamma(\alpha+1)$ and subtract two solutions: the difference satisfies a homogeneous Volterra equation $(I-K)w=0$, hence $w=0$ by the same Neumann bound. This proves existence and uniqueness in (2.2), and the same fixed point gives $z_{\mathbf k}=z^0+I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})\in C[0,\xi_T]$; the first-order pair (1.11) is recovered via $W_{\mathbf k}=(i/k)z_{\mathbf k}$.

If $z^0=0$, then by (3.1) with $\beta=2\alpha>1$ and $g=Q_{\mathbf k}\delta_{\mathbf k}\in C[0,\xi_T]$,
$$
\delta_{\mathbf k}'(\xi)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi),
$$
which is continuous on $[0,\xi_T]$ and vanishes at $0$; so $\delta_{\mathbf k}\in C^1[0,\xi_T]$. With $z_{\mathbf k}:=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})\in C[0,\xi_T]$, $z_{\mathbf k}(0)=0$, and the semigroup property gives
$$
{}^C D_{0+}^{\alpha}\delta_{\mathbf k}
=I_{0+}^{1-\alpha}\delta_{\mathbf k}'
=I_{0+}^{1-\alpha}I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})
=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})=z_{\mathbf k},
$$
and, since $z_{\mathbf k}-z_{\mathbf k}(0)=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})$,
$$
{}^C D_{0+}^{\alpha}z_{\mathbf k}
=\frac{d}{d\xi}I_{0+}^{1-\alpha}I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})
=\frac{d}{d\xi}I_{0+}^{1}(Q_{\mathbf k}\delta_{\mathbf k})
=Q_{\mathbf k}\delta_{\mathbf k}.
$$
This proves the regularity and (2.3).

Finally, with $w=|\delta_{\mathbf k}|$, $f=|\delta^0|+|z^0|\xi^\alpha/\Gamma(\alpha+1)$ and $q=q_{\max}$, (2.2) gives
$w\le f+qI_{0+}^{2\alpha}w$. Lemma 3.3 yields
$w(\xi)\le f(\xi)+q\sum_{n\ge1}q^{n-1}I_{0+}^{2\alpha n}f(\xi)$.
Since $f$ is bounded on $[0,\xi_T]$ by $M(\xi):=|\delta^0|+|z^0|\xi^\alpha/\Gamma(\alpha+1)$, we have
$I_{0+}^{2\alpha n}f(\xi)\le M(\xi)\xi^{2\alpha n}/\Gamma(2\alpha n+1)$, so $w(\xi)\le M(\xi)E_{2\alpha}(q_{\max}\xi^{2\alpha})$,
which is (2.4). $\square$

### 3.3 Proof of Theorems 2 and 3

**Sign census.** By (1.9), $Q_{\mathbf k}(\xi)=c_s^2k^2a(\xi)(a_J(k)-a(\xi))$. Since $a:[0,\xi_T]\to[a_0,a_T]$ is strictly increasing onto $[a_0,a_T]$ (with $a_0=0$ if $t_0=0$):
- $Q_{\mathbf k}\ge0$ for all $\xi$ iff $a_T\le a_J(k)$ iff $k^s\le4\pi G\rho_{m0}/(c_s^2a_T)$ iff $k\le k_J^T$; in that case $a(\xi)<a_T\le a_J(k)$ for $\xi<\xi_T$, so $Q_{\mathbf k}>0$ on $[0,\xi_T)$ (at $k=k_J^T$ one has $Q_{\mathbf k}(\xi_T)=0$).
- $Q_{\mathbf k}\le0$ for all $\xi$ iff $a_0\ge a_J(k)$ iff $k\ge k_J^{(0)}$ (if $a_0=0$ this is impossible for finite $k$, i.e. $k_J^{(0)}=+\infty$).
- If $a_0<a_J(k)<a_T$ then by continuity and strict monotonicity there is a unique $\xi_J\in(0,\xi_T)$ with $a(\xi_J)=a_J(k)$, and the sign of $Q_{\mathbf k}$ is positive before and negative after.
This proves Theorem 2(1) (the sharpness of the sign thresholds).

**Proof of Theorem 2(2).** Assume $k\le k_J^T$ and $z^0=0$. Define the Picard iterates $\delta^{(0)}\equiv\delta^0$ and
$\delta^{(n+1)}=\delta^0+I_{0+}^{2\alpha}(Q_{\mathbf k}\delta^{(n)})$. By induction, $Q_{\mathbf k}\ge0$ and $\delta^{(n)}\ge\delta^0$ on $[0,\xi_T]$ imply $\delta^{(n+1)}\ge\delta^0$, and the iterates converge uniformly to $\delta_{\mathbf k}$ by (3.5). Hence $\delta_{\mathbf k}\ge\delta^0>0$. Therefore $Q_{\mathbf k}\delta_{\mathbf k}\ge0$, and
$$
\delta_{\mathbf k}'(\xi)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi)\ge0
$$
by (3.1); if $\xi>0$, then $Q_{\mathbf k}\delta_{\mathbf k}>0$ on some subset of $(0,\xi)$ of positive measure (indeed $Q_{\mathbf k}>0$ on $(0,\xi)$ and $\delta_{\mathbf k}\ge\delta^0>0$), so the integral is strictly positive. Thus $\delta_{\mathbf k}'>0$ on $(0,\xi_T]$ and $\delta_{\mathbf k}$ is strictly increasing; also $z_{\mathbf k}=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})\ge0$ because the kernel is positive. This proves (2).

**Proof of Theorem 2(3).** Assume $k\ge k_J^{(0)}$. Then $Q_{\mathbf k}\le0$, with strict negativity on $(0,\xi_T]$ when $k=k_J^{(0)}<\infty$ or $k>k_J^{(0)}$. By definition of $\xi_*$, $\delta_{\mathbf k}>0$ on $[0,\xi_*)$ (recall $\delta_{\mathbf k}(0)=\delta^0>0$). On $[0,\xi_*)$ we have $Q_{\mathbf k}\delta_{\mathbf k}\le0$; the representation
$$
\delta_{\mathbf k}=\delta^0+I_{0+}^{2\alpha}(Q_{\mathbf k}\delta_{\mathbf k})
\tag{3.7}
$$
(which is (2.2) with $z^0=0$) and Lemma 3.1 with $g=Q_{\mathbf k}\delta_{\mathbf k}\le0$ give immediately $\delta_{\mathbf k}(\xi)\le\delta^0$ and $\delta_{\mathbf k}$ nonincreasing on $[0,\xi_*]$; moreover
$\delta_{\mathbf k}'=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})\le0$ and
$z_{\mathbf k}=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})\le0$ on $[0,\xi_*]$. If $Q_{\mathbf k}\delta_{\mathbf k}<0$ on $(0,\xi_*)$, Lemma 3.1 gives strict decrease of $\delta_{\mathbf k}$ and strict inequality in the derivative/velocity signs (for the derivative, positivity of the kernel with strict negativity; for $z_{\mathbf k}$, positivity of the kernel). This proves (3).

**Proof of Theorem 2(4).** In the middle sector, $Q_{\mathbf k}\ge0$ on $[0,\xi_J]$ (indeed $>0$ on $[0,\xi_J)$) and $Q_{\mathbf k}<0$ on $(\xi_J,\xi_T]$. The same Picard argument as in (2), applied on the interval $[0,\xi_J]$, gives $\delta_{\mathbf k}\ge\delta^0$ there; then $Q_{\mathbf k}\delta_{\mathbf k}\ge0$ on $[0,\xi_J]$ and strictly positive on $(0,\xi_J)$, so $\delta_{\mathbf k}'=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})>0$ on $(0,\xi_J]$, hence strict increase and $\delta_{\mathbf k}(\xi_J)>\delta^0$. For $\xi>\xi_J$ we do not assert a sign of $\delta_{\mathbf k}'$: formula (2.3) shows its value is the positively weighted integral of $Q_{\mathbf k}\delta_{\mathbf k}$ over the whole history $[0,\xi]$, whose sign can be either. This proves (4).

**Proof of Theorem 2(5).** Suppose $t_0>0$. If $k<k_J^{(0)}$, then $Q_{\mathbf k}(0)>0$; by continuity there is $\varepsilon>0$ with $Q_{\mathbf k}\ge q_1>0$ on $[0,\varepsilon]$. The local Picard iteration gives $\delta_{\mathbf k}\ge\delta^0$ and $\delta_{\mathbf k}\to\delta^0>0$ on $[0,\varepsilon]$, so $Q_{\mathbf k}\delta_{\mathbf k}\ge q_1\delta^0>0$ there; hence for $0<\xi\le\varepsilon$,
$\delta_{\mathbf k}'(\xi)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi)>0$. Conversely, if $k\ge k_J^{(0)}$, then $Q_{\mathbf k}<0$ on $(0,\varepsilon]$ for some $\varepsilon$ (including the boundary case $k=k_J^{(0)}$, where $Q_{\mathbf k}(0)=0$ and $Q_{\mathbf k}<0$ on $(0,\xi_T]$); since $\delta_{\mathbf k}\to\delta^0>0$, we have $Q_{\mathbf k}\delta_{\mathbf k}<0$ on $(0,\varepsilon]$, so
$\delta_{\mathbf k}'(\xi)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi)<0$ for $0<\xi\le\varepsilon$. If $t_0=0$, then $a(0)=0$, $Q_{\mathbf k}(\xi)=M_{\mathbf k}C_a\xi^{\beta'}(1+o(1))>0$ for small $\xi$ (see Lemma 3.4 below), so the same argument gives $\delta_{\mathbf k}'>0$ near $0$ for every fixed $k$. This proves (5). $\square$

**Proof of Theorem 3.** Assume $k\le k_J^T$, $\delta^0>0$, $z^0=0$. We already know $\delta_{\mathbf k}\ge\delta^0$. Since $Q_{\mathbf k}\ge q_{\min}$,
$$
\delta_{\mathbf k}
=\delta^0+I_{0+}^{2\alpha}(Q_{\mathbf k}\delta_{\mathbf k})
\ge\delta^0+q_{\min}I_{0+}^{2\alpha}\delta_{\mathbf k}
\ge\delta^0+\delta^0q_{\min}I_{0+}^{2\alpha}1
=\delta^0\left(1+\frac{q_{\min}}{\Gamma(2\alpha+1)}\xi^{2\alpha}\right),
$$
which is the lower bound (2.6); the lower bounds (2.7) follow similarly from $z_{\mathbf k}=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})\ge q_{\min}\delta^0 I_{0+}^{\alpha}1$ and $\delta_{\mathbf k}'=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})\ge q_{\min}\delta^0I_{0+}^{2\alpha-1}1$. For the upper bound, $Q_{\mathbf k}\le q_{\max}$ and $\delta_{\mathbf k}\ge0$ give
$\delta_{\mathbf k}\le\delta^0+q_{\max}I_{0+}^{2\alpha}\delta_{\mathbf k}$; Lemma 3.3 with $f\equiv\delta^0$, $\beta=2\alpha$, $q=q_{\max}$ yields $\delta_{\mathbf k}\le\delta^0E_{2\alpha}(q_{\max}\xi^{2\alpha})$. Finally, $k<k_J^T$ gives $Q_{\mathbf k}>0$ on the compact interval $[0,\xi_T]$, hence $q_{\min}>0$; at $k=k_J^T$, $Q_{\mathbf k}(\xi_T)=0$ and $Q_{\mathbf k}>0$ on $[0,\xi_T)$, so $q_{\min}=0$ and $q_{\max}>0$. $\square$

### 3.4 Background asymptotics in the growth clock

We record the two expansions used in Theorems 4 and 5.

**Lemma 3.4 (bang asymptotics; $t_0=0$, $\alpha<3/4$).** With $d_0,\beta',q_0,C_a$ as in (2.8)–(2.9), as $\xi\downarrow0$,
$$
\xi(t)=\frac{q_0^{-4/3}}{d_0}\,t^{d_0}\big(1+O(t)\big),\qquad
t=\big(d_0q_0^{4/3}\xi\big)^{1/d_0}\big(1+O(\xi^{1/d_0})\big),
\tag{3.8}
$$
$$
a(\xi)=C_a\xi^{\beta'}\big(1+O(\xi^{1/d_0})\big),\qquad
\frac{d\ln a}{d\xi}=\frac{\beta'}{\xi}\big(1+O(\xi^{\beta'})\big),
\tag{3.9}
$$
and for every fixed $\mathbf k$,
$$
Q_{\mathbf k}(\xi)=M_{\mathbf k}C_a\,\xi^{\beta'}\big(1+O(\xi^{\beta'})\big).
\tag{3.10}
$$
**Proof.** By (1.1), $a_*(t)^{-2}=q_*(t)^{-4/3}=q_0^{-4/3}t^{-4\alpha/3}(1+O(t))$. Since $4\alpha/3=1-d_0$ and $d_0>0$,
$$
\xi(t)=q_0^{-4/3}\int_0^t u^{-4\alpha/3}(1+O(u))\,du
=\frac{q_0^{-4/3}}{d_0}t^{d_0}\big(1+O(t)\big).
$$
Putting $y=d_0q_0^{4/3}\xi$, we have $y=t^{d_0}(1+O(t))$, so $t=y^{1/d_0}(1+O(y^{1/d_0}))$ and (3.8) follows. Then
$$
a(\xi)=q_*(t)^{2/3}=q_0^{2/3}t^{2\alpha/3}(1+O(t))
=q_0^{2/3}\big(d_0q_0^{4/3}\xi\big)^{\frac{2\alpha}{3d_0}}\big(1+O(\xi^{1/d_0})\big)
=C_a\xi^{\beta'}\big(1+O(\xi^{1/d_0})\big).
$$
Since $1/d_0=3/(3-4\alpha)$ and $\beta'=2\alpha/(3-4\alpha)$, and $2\alpha<3$, we have $1/d_0>\beta'>1$ (the last inequality is $2\alpha>3-4\alpha\iff \alpha>1/2$). Differentiating the expansion of $a$ (or $a_*$ in $t$ and using $d\xi/dt=a_*^{-2}$) gives (3.9). Finally (3.10) follows from (1.9): $Q_{\mathbf k}=M_{\mathbf k}a-c_s^2k^2a^2=M_{\mathbf k}C_a\xi^{\beta'}(1+O(\xi^{\beta'}))$, because the relative error in $a$ is $O(\xi^{1/d_0})=o(\xi^{\beta'})$ and $a^2/a=O(\xi^{\beta'})$. $\square$

**Lemma 3.5 (late-time asymptotics; any admissible $t_0$).** With $\varepsilon=1-t/T$, $\sigma=\xi_T-\xi(t)$, $a_T=Q^{2/3}$ and $C_*$ as in (2.18), as $\varepsilon\downarrow0$:
$$
\sigma=\int_t^T\frac{du}{a_*(u)^2}=a_T^{-2}T\varepsilon\big(1+o(1)\big),
\qquad
H(t)=h_T\varepsilon^{-(2-2\alpha)}\big(1+o(1)\big),
\tag{3.11}
$$
$$
\frac{d\ln a}{d\xi}=C_*\sigma^{-(2-2\alpha)}\big(1+o(1)\big).
\tag{3.12}
$$
**Proof.** Since $a_*(u)\to a_T>0$ as $u\uparrow T$ and $a_*$ is continuous on $[t,T]$, the mean value theorem gives $\sigma/(T-t)\to a_T^{-2}$, which is (3.11) since $T-t=T\varepsilon$. The $H$ asymptotic is (1.3). Next, by definition of $\xi$,
$$
\frac{d\ln a}{d\xi}=\frac{d\ln a_*}{dt}\frac{dt}{d\xi}=H(t)\,a_*(t)^2.
$$
As $t\uparrow T$, $a_*(t)^2\to a_T^2$ and $H(t)\sim h_T\varepsilon^{-(2-2\alpha)}$. Using $\varepsilon\sim\sigma a_T^2/T$ from (3.11),
$$
\frac{d\ln a}{d\xi}\sim a_T^2h_T\left(\frac{\sigma a_T^2}{T}\right)^{-(2-2\alpha)}
=h_TT^{2-2\alpha}a_T^{4\alpha-2}\sigma^{-(2-2\alpha)}=C_*\sigma^{-(2-2\alpha)}.
\qquad\square
$$

### 3.5 Proof of Theorem 4

Assume $t_0=0$, $\alpha<3/4$, $\delta^0>0$, $z^0=0$. By (2.2),
$$
\delta_{\mathbf k}(\xi)=\delta^0+I_{0+}^{2\alpha}(Q_{\mathbf k}\delta_{\mathbf k})(\xi).
\tag{3.13}
$$
By Lemma 3.4, $Q_{\mathbf k}(\xi)=M_{\mathbf k}C_a\xi^{\beta'}(1+O(\xi^{\beta'}))$ and $r(\xi):=\delta_{\mathbf k}(\xi)/\delta^0-1\to0$ as $\xi\to0$ (continuity of $\delta_{\mathbf k}$ at $0$). Rewriting (3.13) as $r=I_{0+}^{2\alpha}(Q_{\mathbf k}(1+r))$ and using
$Q_{\mathbf k}(1+r)=M_{\mathbf k}C_a\xi^{\beta'}(1+o(1))$,
Lemma 3.2 (with $g(\xi)=O(\xi^{\beta'})+r(\xi)\to0$) and the exact Beta identity
$$
I_{0+}^{2\alpha}(\xi^{\beta'})(\xi)=\frac{\Gamma(\beta'+1)}{\Gamma(\beta'+2\alpha+1)}\xi^{\beta'+2\alpha}
$$
give
$$
r(\xi)=M_{\mathbf k}C_a\frac{\Gamma(\beta'+1)}{\Gamma(\beta'+2\alpha+1)}\xi^{\beta'+2\alpha}\big(1+o(1)\big).
$$
This is the first equality in (2.12) with $C_{\mathbf k}$ from (2.10). Since $a=C_a\xi^{\beta'}(1+o(1))$ and $\beta'+2\alpha=4(1-\alpha)\beta'$ (indeed $(\beta'+2\alpha)/\beta'=4(1-\alpha)$ by direct algebra), we have
$\xi^{\beta'+2\alpha}=(a/C_a)^{4(1-\alpha)}(1+o(1))$, so the second equality in (2.12) with $A_{\mathbf k}=C_{\mathbf k}C_a^{-4(1-\alpha)}$ follows. This also gives (2.13) by differentiating $\delta_{\mathbf k}=\delta^0+I_{0+}^{2\alpha}(Q_{\mathbf k}\delta_{\mathbf k})$ and using (3.1), (3.10), and (2.3): more precisely,
$\delta_{\mathbf k}'=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})=\delta^0M_{\mathbf k}C_a\Gamma(\beta'+1)\Gamma(\beta'+2\alpha)^{-1}\xi^{\beta'+2\alpha-1}(1+o(1))$, and
$\Gamma(\beta'+2\alpha+1)=(\beta'+2\alpha)\Gamma(\beta'+2\alpha)$ gives the stated coefficient. Similarly (2.14) follows from $z_{\mathbf k}=I_{0+}^{\alpha}(Q_{\mathbf k}\delta_{\mathbf k})$.

For (2.15)–(2.16), we have from (3.9), (3.13) and $a'/a=\beta'\xi^{-1}(1+o(1))$,
$$
f_{\mathbf k}(\xi)=\frac{d\ln\delta_{\mathbf k}/d\xi}{d\ln a/d\xi}
=\frac{\delta_{\mathbf k}'/\delta_{\mathbf k}}{a'/a}
=\frac{\delta^0C_{\mathbf k}(\beta'+2\alpha)\xi^{\beta'+2\alpha-1}}{\delta^0}\frac{\xi}{\beta'}(1+o(1))
=\frac{\beta'+2\alpha}{\beta'}C_{\mathbf k}\xi^{\beta'+2\alpha}(1+o(1)).
$$
Since $(\beta'+2\alpha)/\beta'=4(1-\alpha)$, this is $f_{\mathbf k}=4(1-\alpha)C_{\mathbf k}\xi^{\beta'+2\alpha}(1+o(1))=4(1-\alpha)A_{\mathbf k}a^{4(1-\alpha)}(1+o(1))$, proving (2.15). For $\Omega_m$ we use
$\Omega_m=8\pi G\rho_m/(3H^2)=8\pi G\rho_{m0}a/(3(a'/a)^2)$ (since $H=(d\ln a/dt)=a_*(t)^{-2}d\ln a/d\xi$ and $\rho_m=\rho_{m0}a^{-3}$; equivalently $\rho_m/H^2=\rho_{m0}a/(d\ln a/d\xi)^2$). Substituting $a=C_a\xi^{\beta'}(1+o(1))$ and $a'/a=\beta'\xi^{-1}(1+o(1))$ yields
$$
\Omega_m=\frac{8\pi G\rho_{m0}C_a}{3\beta'^2}\xi^{\beta'+2}(1+o(1))
=\frac{8\pi G\rho_{m0}C_a}{3\beta'^2}\,C_a^{-(1+2/\beta')}\,a^{1+2/\beta'}(1+o(1)).
$$
Since $1+2/\beta'=3(1-\alpha)/\alpha$, and the constant equals $C_\Omega=6\pi G\rho_{m0}q_0^{-2/\alpha}/\alpha^2$ (checked in (2.11)), this is (2.16). Taking logarithms, $\ln f_{\mathbf k}=4(1-\alpha)\ln a+\ln(4(1-\alpha)A_{\mathbf k})+o(1)$ and $\ln\Omega_m=3(1-\alpha)/\alpha\ln a+\ln C_\Omega+o(1)$; both tend to $-\infty$ as $a\to0$ since $1-\alpha>0$, hence
$$
\gamma_{\mathbf k}=\frac{\ln f_{\mathbf k}}{\ln\Omega_m}\longrightarrow
\frac{4(1-\alpha)}{3(1-\alpha)/\alpha}=\frac{4\alpha}{3}.
$$
The last two limits in the theorem follow by differentiating the two asymptotic formulas with respect to $\ln a$. $\square$

### 3.6 Proof of Theorem 5

Let $\sigma=\xi_T-\xi\downarrow0$. From Lemma 3.5, (2.19) holds. By (2.18) and $\rho_m=\rho_{m0}a^{-3}$,
$$
\Omega_m=\frac{8\pi G\rho_{m0}a}{3(d\ln a/d\xi)^2}
=\frac{8\pi G\rho_{m0}a_T}{3C_*^2}\sigma^{4-4\alpha}\big(1+o(1)\big)\to0,
$$
which is (2.20). Since $\delta_{\mathbf k}\in C^1[0,\xi_T]$ by Theorem 1,
$$
f_{\mathbf k}=\frac{\delta_{\mathbf k}'(\xi)/\delta_{\mathbf k}(\xi)}{d\ln a/d\xi}
=\frac{\delta_{\mathbf k}'(\xi_T)/\delta_{\mathbf k}(\xi_T)}{C_*\sigma^{-(2-2\alpha)}}(1+o(1))
=\frac{\delta_{\mathbf k}'(\xi_T)}{\delta_{\mathbf k}(\xi_T)C_*}\sigma^{2-2\alpha}(1+o(1)),
$$
which is (2.21); here $\delta_{\mathbf k}(\xi)\to\delta_{\mathbf k}(\xi_T)$ and $\delta_{\mathbf k}'(\xi)\to\delta_{\mathbf k}'(\xi_T)$ by continuity and the nondegeneracy assumption is used to divide. Taking logarithms (for $\sigma$ small, $|f_{\mathbf k}|$ and $\Omega_m$ are positive),
$\ln|f_{\mathbf k}|=(2-2\alpha)\ln\sigma+O(1)$ and $\ln\Omega_m=(4-4\alpha)\ln\sigma+O(1)$; letting $\sigma\downarrow0$ gives (2.22) and the derivative limits. Finally, if $k\le k_J^T$, then Theorem 2(2) gives $\delta_{\mathbf k}(\xi_T)>\delta^0>0$, and
$\delta_{\mathbf k}'(\xi_T)=I_{0+}^{2\alpha-1}(Q_{\mathbf k}\delta_{\mathbf k})(\xi_T)>0$ because $2\alpha-1>0$, $Q_{\mathbf k}\delta_{\mathbf k}>0$ on $[0,\xi_T)$; hence (2.17) holds automatically. $\square$

### 3.7 Proof of Corollary 6

Part 1 is the identity (1.8) and (1.6). For part 2, when $a\equiv1$ and $H=0$, the definitions give $\xi=t-t_0$, $Q_{\mathbf k}=4\pi G\rho_0k^{2-s}-c_s^2k^2=\lambda_{\mathbf k}$; the Neumann series (3.6) for (3.4) reads
$\delta_{\mathbf k}(\xi)=\delta^0\sum_{n\ge0}\lambda_{\mathbf k}^n\xi^{2n\alpha}/\Gamma(2n\alpha+1)=\delta^0E_{2\alpha}(\lambda_{\mathbf k}\xi^{2\alpha})$, which is exactly the density mode of `smy57uud3/m3` Theorem 1. The threshold statement is the archived one and is included here only as a consistency check, not as a new result. $\square$

---

## 4. Verification record

The deterministic script `verify.py` (saved output `verify_output.txt`, 53 checks, ending `ALL CHECKS PASSED`) covers:

1. **Symbolic identities (SymPy, checks 1–14).** Exact transformation from cosmic time to the growth clock $\xi$; $a_*^4\mu_{\mathbf k}=Q_{\mathbf k}$; factorization of $Q_{\mathbf k}$ and equivalence of $a\le a_J(k)$ with $k\le k_J(t)$; the bang-time exponent identities $(\beta'+2\alpha)/\beta'=4(1-\alpha)$, $2\alpha/\beta'=3-4\alpha$, $1+2/\beta'=3(1-\alpha)/\alpha$; the equivalence of the two formulas for $C_\Omega$; the late-time exponent ratio $(2-2\alpha)/(4-4\alpha)=1/2$; Laplace reduction of (1.13) and its $\alpha=1$ limit; static reduction $Q_{\mathbf k}|_{a=1}=\lambda_{\mathbf k}$ and its threshold factorization; elimination of the first-order classical Euler–Poisson system to the cosmic-time growth equation.
2. **Background high-precision checks (mpmath/scipy, checks 15–22).** Hypergeometric/integral identity for $\Phi_\alpha$, $\Phi_\alpha(1)=1$, small-$t$ expansion, $K_\alpha<0$, $\xi(t)$ and $a(\xi)$ small-$\xi$ laws at $\alpha=0.55,0.6,0.65,0.7$, late-time $H$ and $C_*$ laws at $\alpha=0.6,0.8,0.95$, early $\Omega_m$ constant $C_\Omega$, and $\alpha$-independence of $k_J^T$.
3. **Volterra solver calibration (checks 23–26).** Product-integration solver in the $\xi$-clock reproduces $E_{2\alpha}(Q\xi^{2\alpha})$ for constant $Q>0$ and $Q<0$ (including sign change for $2\alpha\in(1,2)$), the static model, and the classical $\alpha=1$ cosmic-time ODE on the archived background (max relative difference $6.4\times10^{-6}$).
4. **Threshold and monotone-sector checks (checks 27–36).** Sign census of $Q_{\mathbf k}$ at $\alpha=0.6$, $t_0=0$ and $\alpha=0.8$, $t_0=0.1$; strict increase, $z_{\mathbf k}\ge0$, $\delta_{\mathbf k}'\ge0$ and $\delta_{\mathbf k}(\xi_T)>1$ for $k<k_J^T$; increase up to $\xi_J$ in the middle sector (with the maximum strictly after $\xi_J$ in the tested $k=5$ case); nonincreasing $\delta_{\mathbf k}$ and $\delta_{\mathbf k}'\le0$ until the first zero in the sub-Jeans sector; sharp initial-slope threshold at $k_J^{(0)}$; explicit two-sided bounds (2.6)–(2.7) against mpmath $E_{2\alpha}$.
5. **Bang-time growth law and index (checks 37–45).** For $\alpha=0.55,0.6,0.65,0.7$ with $s=2,c_s=1,k=1$, the ratio $(\delta_{\mathbf k}/\delta^0-1)/(A_{\mathbf k}a^{4(1-\alpha)})$ approaches $1$ at small $a$ (values $1.001$–$1.013$); $f_{\mathbf k}$ and $\Omega_m$ match (2.15)–(2.16) to $10^{-4}$–$10^{-8}$ relative precision; the growth index approaches $4\alpha/3$ from the expected side; and a general $(s,c_s,k)=(1.5,2,1.7)$ check confirms the $k^{2-s}$ dependence.
6. **Late-time asymptotics (checks 46–50).** $H$, $d\ln a/d\xi$, $\Omega_m$ laws at $\varepsilon=10^{-20}$; local log-slopes $(4-4\alpha,-(2-2\alpha))=(1.6,-0.8)$ to $10^{-3}$; finite endpoint values $\delta_{\mathbf k}(\xi_T),\delta_{\mathbf k}'(\xi_T)$ with $\delta_{\mathbf k}'(\xi_T)>0$ for $k<k_J^T$; decreasing $f_{\mathbf k}$ along the solver grid and consistency of the $C_f\sigma^{2-2\alpha}$ order.
7. **Classical/static checks (checks 51–53).** Friedmann dust growing mode $\delta=a$ at $\alpha=1,s=2,c_s=0$; static reduction matching $E_{2\alpha}(\lambda\xi^{2\alpha})$ for both signs of $\lambda$; static threshold $k_*(s)$.

The analytic proof is primary; the numerical checks are a deterministic consistency record.

---

## 5. Scope, limitations, and open points

- **Controlled linear model; clock choice.** The fractional growth equation (1.12)/(1.13) is defined in the friction-free growth clock $\xi=\int dt/a_*^2$. This is the unique classical clock eliminating the Hubble friction and makes the model reduce exactly to (i) the standard linear growth equation at $\alpha=1$ and (ii) the archived static fractional equation at $a\equiv1$. Because the Caputo derivative is not reparametrization-covariant (archived Part IV, Theorem 3), a Caputo-in-cosmic-time model with a $2H$ friction term is a *different* model; we do not analyse it and make no claim that the $\xi$-clock model is the unique fractionalization. The derivation (1.4)–(1.10) is classical and exact; the fractionalization step is an explicit model assumption (1.11)–(1.12).
- **Background fixed.** The background is the archived Theorem 6 dust profile; no backreaction of perturbations, no nonlinear perturbations, no mode coupling, no tensor modes, no relativistic Boltzmann–Einstein hierarchy.
- **Parameter range.** $\alpha\in(1/2,1)$, $s\in(0,2]$. The condition $\alpha>1/2$ is used to have $2\alpha>1$ (so $\delta_{\mathbf k}\in C^1$ and $I_{0+}^{2\alpha}$ has an increasing kernel, giving the monotone dichotomy) and is also the existence range of the archived background. Orders $\alpha\le1/2$ or $\alpha\ge1$ are outside the theorem. The root $k\in\mathbb Z^3\setminus\{0\}$ is discrete; the analysis is mode-by-mode.
- **Initial slice.** For $\alpha<3/4$ the bang $t_0=0$ is admissible because $\xi(0)=0$ is finite; for $\alpha\ge3/4$ the growth clock diverges at the bang ($\int_0 a_*^{-2}dt=\infty$), so initial data must be placed at a regular slice $t_0>0$. Consequently the bang-time Theorem 4 is restricted to $\alpha<3/4$; the late-time Theorem 5 holds for all $\alpha\in(1/2,1)$ for any admissible initial slice, but needs the nondegeneracy condition (2.17) for $k>k_J^T$ (automatic for $k\le k_J^T$).
- **Growth index diagnostic.** $\Omega_m:=8\pi G\rho_m/(3H^2)$ is defined by the standard formula, but the archived background does not satisfy the GR Friedmann constraint for $\alpha\ne1$, so $\Omega_m$ is not a normalized cosmological density parameter (it vanishes at both endpoints in the ranges considered). The growth index $\gamma_{\mathbf k}=\ln|f_{\mathbf k}|/\ln\Omega_m$ is a mathematical diagnostic for this model, not an observational prediction; the limits $\gamma_{\mathbf k}\to4\alpha/3$ (bang, $\alpha<3/4$) and $\gamma_{\mathbf k}\to1/2$ (late time, all $\alpha$) are asymptotic statements about this diagnostic.
- **What is not claimed.** We do not claim a covariant derivation of the fractional perturbation equations, a nonlinear instability theorem, a sign-change theorem in the middle sector $k_J^T<k<k_J^{(0)}$ (the turning point of $\delta_{\mathbf k}$ is not located in closed form; numerically it occurs strictly after $\xi_J$ in the tested cases), a unique physical fractionalization, or any literature priority. The late-time log-ratio limit is mathematically exact but converges slowly numerically because of the $O(1)$ constants in the logarithms; the verification therefore checks the two asymptotic laws separately and the algebraic ratio of their exponents.
- **Open points.** (i) Cosmic-time Caputo perturbations with the $2H$ friction term and their comparison with the $\xi$-clock model; (ii) nonlinear fractional Euler–Poisson perturbations on the Caputo–FLRW background; (iii) a sharp zero-crossing criterion for $k>k_J^T$ and the location of the turning point in the middle sector; (iv) fractional tensor perturbations and the relativistic Boltzmann–Einstein hierarchy; (v) general orders $\alpha>1$ and general initial fractional velocity $z^0\ne0$ in the sign classification.

---

## 6. Relation to archived work

- **Archived input used:** Volume I, Part IV, Theorem 6 (swarm `smy3iinmw`, member `m6`), equations (2.28)–(2.38): the exact Caputo–FLRW profile $q_*=Q\Phi_\alpha(t/T)$, its positivity/monotonicity, endpoint expansions, $a_*=q_*^{2/3}$, and the failure of the ordinary dust Friedmann constraint. We use these as background data and do not re-derive them. The only other archived input is the left-Caputo convention and the static model/Mittag–Leffler framework of `results/fractional_cosmology_findings/swarm_smy57uud3_m3` (swarm `smy57uud3`, member `m3`), used for comparison and for the static reduction in Corollary 6(2). The non-reparametrization-covariance of the Caputo derivative cited in Section 5 is archived in Volume I, Part IV, Theorem 3.
- **What is new here:** the classical linearized Euler–Poisson reduction on the exact background (1.4)–(1.10), the definition and well-posedness of the friction-free-clock fractional growth model (1.11)–(1.13), the sharp frequency-threshold and monotone-sector classification of Theorems 2–3 with explicit bounds, the bang-time growth law and growth index $4\alpha/3$ (Theorem 4), the late-time growth law and growth index $1/2$ (Theorem 5), and the deterministic verification script. The archived reports contain no linear cosmological perturbation growth theorem on an expanding fractional background; the present result addresses open point (i) of `smy57uud3/m3` in a controlled setting. No archived statement is re-proved as new.
