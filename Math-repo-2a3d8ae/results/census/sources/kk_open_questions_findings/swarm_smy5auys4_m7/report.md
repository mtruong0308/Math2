# Gauss–Bonnet second variation on product Kaluza–Klein vacua: failure of the maximally symmetric rescaling and exact KK-sector ratios

**Member m7, swarm `smy5auys4`, direction d1 (Cluster E, higher-derivative KK reductions).**

Tags: **[D]** = derived/computed here with a deterministic exact-rational script and saved output; **[L]** = statement/quote taken from the archived literature audit; **[O]** = open or not claimed.

All computations are exact (rational arithmetic in a truncated jet ring plus sympy symbolic algebra); no floating point is used. The verification script is `verify.py`; its saved output is `verify_output.txt` (155 checks, ending in `ALL CHECKS PASSED`). Helper modules are `epsring.py`, `diffgeo2.py`, `curv_tensors.py`.

---

## 0. Outcome in one page

Work in $D=4+n$ dimensions with the Einstein–Gauss–Bonnet (EGB) action

$$
S_D=\frac{1}{16\pi G_D}\int d^Dx\,\sqrt{-g}\,
\Big[\,R-2\Lambda+\lambda\,\mathcal G\,\Big],
\qquad
\mathcal G=R_{abcd}R^{abcd}-4R_{ab}R^{ab}+R^2 ,
\tag{0.1}
$$

and the product background $\bar g=g_{M_4(K_4)}\oplus g_{S^n(K_n)}$ of two constant-curvature Einstein factors ($n\ge2$; $K_n\ne0$). Riemann is normalised so that a sphere of curvature $K_n$ has $\bar R_{ijkl}=K_n(g_{ik}g_{jl}-g_{il}g_{jk})$, $\bar R_{ij}=(n-1)K_n g_{ij}$, $\bar R_n=n(n-1)K_n$.

* **[D] Product-vacuum equation.** $\bar g$ is a vacuum of (0.1) iff $(K_4,\Lambda)$ satisfy the single quadratic equation
  $$
  \boxed{\;12\lambda K_4^{2}
  +3\Big[1+2\lambda K_n(n-1)(n-4)\Big]K_4
  -K_n(n-1)\Big[1+2\lambda K_n(n-2)(n-3)\Big]=0\;}
  \tag{0.2}
  $$
  together with
  $$
  \Lambda=3K_4+\frac{n(n-1)K_n}{2}
  +\lambda\left(6K_4\,n(n-1)K_n+\frac{n(n-1)(n-2)(n-3)K_n^2}{2}\right).
  \tag{0.3}
  $$
  At $\lambda=0$ this reduces to the Einstein product vacuum $K_4=(n-1)K_n/3$, $\Lambda=(n-1)(n+2)K_n/2$. For $\lambda\ne0$ it is quadratic in $K_4$, so there are two real branches when the discriminant is positive; explicit exact vacua ($n=2$, $n=4$) are verified component-by-component in `verify.py`.

* **[D] Failure of a common Gauss–Bonnet rescaling on product vacua.** On three explicit invariant subspaces of perturbations of $\bar g$ one has
  $$
  \delta^2S_{\mathcal G}\big|_X=\rho_X\,\delta^2S_{\rm EH}\big|_X,
  \qquad
  \begin{aligned}
  \rho_4&=2n(n-1)K_n &&\text{(4D transverse-traceless graviton zero mode)},\\
  \rho_v&=2(n-1)(n+4)K_n-12K_4 &&\text{(KK vector from an internal Killing vector)},\\
  \rho_r&=12K_4+2(n-2)(n-3)K_n &&\text{(internal breathing mode)}.
  \end{aligned}
  \tag{0.4}
  $$
  They cannot all be equal: setting $\rho_4=\rho_v$ forces $K_4=2(n-1)K_n/3$, whereas
  $\rho_4=\rho_r$ forces $K_4=(2n-3)K_n/3$; the two values differ by $K_n/3\ne0$.
  Hence for every product background with $K_n\ne0$ (in particular every product vacuum) there is **no** constant $c$ such that
  $\delta^2S_{\mathcal G}=c\,\delta^2S_{\rm EH}$ on the full perturbation space. The
  Gauss–Bonnet term is not a rescaled copy of the Einstein term on a product vacuum, in sharp contrast with the maximally symmetric case below.

* **[D] Exact maximally symmetric 5D statement.** Around a 5D constant-curvature background of curvature $K$ (in particular $\mathrm{AdS}_5$, $K=-1/L^2$), for transverse-traceless perturbations satisfying the linearized Einstein equation
  $\delta G_{ab}+\Lambda h_{ab}=0$, the linearized Lovelock tensor obeys the exact on-shell identity
  $$
  \boxed{\;\delta H_{ab}=2K\,\delta G_{ab}\;}
  \tag{0.5}
  $$
  ($\delta H_{ab}$ is the linearization of the Gauss–Bonnet tensor of (0.1)). On the TT solution space of the linearized Einstein equation the GB contribution is therefore proportional to the Einstein one (only a rescaling), so no independent TT equation is added there: this is the precise geometric content of the 5D “quadratic action is a rescaled copy” statement. Off-shell the ratio $\delta H/\delta G$ is mode-dependent, so the qualification “on solutions of the linearized equations” is essential.

* **[D] Exact breathing-mode quadratic Lagrangian.** For the internal conformal mode $g_{ij}=e^{2\phi(x)}\bar g_{ij}$ (with the 4D metric held fixed), the quadratic action after integration by parts is
  $$
  S^{(2)}_{\rm rad}
  =\frac{1}{16\pi G_D}\int d^4x\sqrt{-g_4}\,
  \Big[\,Z\,(\partial\phi)^2+M\,\phi^2\,\Big],
  \tag{0.6}
  $$
  with
  $$
  \begin{aligned}
  Z&=n(n-1)\Big[1+\lambda\big(12K_4+2K_n(n-2)(n-3)\big)\Big],\\
  M&=\frac n2\Big[12K_4n+K_n(n-1)(n-2)^2\Big]\\
  &\quad+\lambda\,\frac n2\Big[24K_4^{2}n+24K_4K_n(n-1)(n-2)^2
  +K_n^{2}(n-1)(n-2)(n-3)(n-4)^2\Big].
  \end{aligned}
  \tag{0.7}
  $$
  In particular $Z_{\rm GB}/Z_{\rm EH}=\rho_r$ of (0.4); the would-be ratio $M/Z$ of the radion mass parameter is shifted by $\lambda$ differently from the graviton and vector kinetic normalisations.

---

## 1. Conventions, field equations, and the product vacuum

Capital Latin indices are $D$-dimensional; Greek indices $\mu,\nu,\dots=0,1,2,3$; internal indices $i,j,\dots=4,\dots,4+n-1$. Curvature conventions are
$$
R^{a}{}_{bcd}=\partial_c\Gamma^{a}{}_{db}-\partial_d\Gamma^{a}{}_{cb}+\Gamma^{a}{}_{ce}\Gamma^{e}{}_{db}-\Gamma^{a}{}_{de}\Gamma^{e}{}_{cb},
\qquad
R_{bd}=R^{a}{}_{bad},\qquad G_{ab}=R_{ab}-\tfrac12 Rg_{ab}.
$$
The metric signature is $(-,+,+,\dots,+)$. The Lovelock (Gauss–Bonnet) tensor is
$$
H_{ab}
=2\Big(RR_{ab}-2R_{ac}R^{c}{}_{b}-2R^{acbd}R_{cd}+R_a{}^{cde}R_{bcde}\Big)-\frac12 g_{ab}\mathcal G,
\tag{1.1}
$$
and the field equations of (0.1) are
$$
G_{ab}+\Lambda g_{ab}+\lambda H_{ab}=0.
\tag{1.2}
$$
(The sign $+\lambda H_{ab}$ is fixed by the reduced action and verified directly on the exact vacua in `verify.py`.)

For the product $\bar g$ of two constant-curvature factors, with
$$
R_n:=n(n-1)K_n,\qquad
\mathcal G_n:=n(n-1)(n-2)(n-3)K_n^2,\qquad
R_4=12K_4,
$$
the curvature components on mixed indices vanish, and contraction of (1.1) gives
$$
\begin{aligned}
G_{\mu\nu}\big/g_{\mu\nu}&=-3K_4-\frac12 R_n,\\
G_{ij}\big/g_{ij}&=-\frac{(n-1)(n-2)}2K_n-6K_4,\\
H_{\mu\nu}\big/g_{\mu\nu}&=-6K_4R_n-\frac12\mathcal G_n,\\
H_{ij}\big/g_{ij}
&=-12K_4^2+12K_4K_n(n-1)(2-n)
+\frac12 K_n^2(n-1)(n-2)(n-3)(4-n).
\end{aligned}
\tag{1.3}
$$
Substituting (1.3) into (1.2) and eliminating $\Lambda$ from the 4D and internal equations yields exactly (0.2), while (0.2) substituted back into the 4D component gives (0.3). This is checked symbolically in `verify.py` (`CHECK 4`), and (1.3) is checked component-by-component against the independent curvature-tensor engine at four exact rational vacua:
$(n,K_4,K_n,\lambda,\Lambda)=(4,1,1,\tfrac14,30)$, $(4,-2,1,\tfrac14,-33)$, $(2,\tfrac12,1,\tfrac16,\tfrac72)$, $(4,1,\tfrac23,-\tfrac3{20},-1)$.

At $\lambda=0$, (0.2) gives the standard Einstein product vacuum
$K_4=(n-1)K_n/3$, and (0.3) gives $\Lambda=(n-1)(n+2)K_n/2$.

---

## 2. The three second-variation sectors

Throughout this section $\bar g$ is a fixed product background (not necessarily on-shell unless stated). We write
$\delta^2S=\delta^2S_{\rm EH}+\lambda\,\delta^2S_{\mathcal G}$, where
$\delta^2S_{\mathcal G}$ is the quadratic part of $\int\sqrt{-g}\,\mathcal G$. On each subspace below we compute the two quadratic forms exactly.

### 2.1 4D transverse-traceless graviton zero mode: $\rho_4=2n(n-1)K_n$

Take $h_{\mu\nu}(x,y)=h_{\mu\nu}(x)$ independent of the sphere coordinates, with $h_{\mu\nu}$ transverse-traceless with respect to $g_4$, and $h_{\mu i}=h_{ij}=0$. For the product metric, the Gauss–Bonnet scalar decomposes algebraically as
$$
\mathcal G_D=\mathcal G_4+\mathcal G_n+2R_4R_n,
\tag{2.1}
$$
where $\mathcal G_4$ is the 4D Gauss–Bonnet density of $g_4$ and $\mathcal G_n,R_n$ are constants on $S^n$. Equation (2.1) is verified symbolically in `verify.py` (`CHECK 7`). In four dimensions $\int d^4x\sqrt{-g_4}\,\mathcal G_4$ is a topological invariant, so its metric variation vanishes identically. Hence on this sector
$$
\delta^2S_{\mathcal G}\big|_{\rm TT}=2R_n\,\delta^2S_{\rm EH}\big|_{\rm TT}
\quad\Longrightarrow\quad
\boxed{\rho_4=2R_n=2n(n-1)K_n.}
\tag{2.2}
$$
Equivalently, the 4D effective Einstein coefficient is $(1+2\lambda R_n)R_4$, so
$G_4^{\rm eff}=G_D/(1+2\lambda R_n)$. For a flat 4D factor ($K_4=0$), where a TT plane wave is an exact TT jet also at subleading order, the ratio (2.2) is independently reproduced by the jet engine for $n=2,3$ and several $K_n$ (`CHECK 7`).

### 2.2 KK vector from an internal Killing vector: $\rho_v=2(n-1)(n+4)K_n-12K_4$

Let $K_i$ be the Killing vector of the unit round $S^n$ generated by a rotation in a 2-plane; in the gnomonic coordinates used in the exact computation ($y^i$, $\gamma_{ij}=\delta_{ij}+K_n y_i y_j+O(y^4)$),
$$
K^1=\sqrt{1-K_n|y|^2}=1-\frac{K_n}{2}\sum_k y_k^2+O(y^4),\qquad K^i=0\ (i>1),
\tag{2.3}
$$
and its covariant components are
$K_1=1+\frac{K_n}{2}\big(y_1^2-\sum_{k>1}y_k^2\big)+O(y^4)$,
$K_i=K_n y_i y_1+O(y^4)$ for $i>1$. This is an exact Killing vector of the sphere metric ($\nabla_{(i}K_{j)}=0$, checked to the required order).

Consider the mixed metric perturbation
$$
h_{\mu i}(x,y)=A_\mu(x)\,K_i(y),\qquad h_{\mu\nu}=h_{ij}=0,\qquad
A_1(x^3)=a_0+a_1x^3+\frac{a_2}{2}(x^3)^2 ,
\tag{2.4}
$$
with all other components of $A_\mu$ zero. For $n=2,3,4$ and several exact rational $(K_4,K_n)$ the jet engine gives the quadratic action density at the origin as
$$
Q(a_0,a_1,a_2)=C_{00}a_0^2+C_{02}a_0a_2+C_{11}a_1^2
$$
(no $a_0a_1$, $a_1a_2$, $a_2^2$ terms occur) with
$$
\begin{aligned}
\text{EH:}&\qquad C_{11}=\frac32,\quad C_{02}=2
&&\Longrightarrow\quad C_{11}-C_{02}=-\frac12,\\
\text{GB:}&\qquad C_{11}-C_{02}=-\frac12\Big[2(n-1)(n+4)K_n-12K_4\Big].
\end{aligned}
\tag{2.5}
$$
Integrating $a_0a_2$ by parts in $x^3$ (at the level of the quadratic form, $\int a_0a_2=-\int a_1^2$), the coefficient of the transverse-vector kinetic term is $C_{11}-C_{02}$. Therefore
$$
\boxed{\rho_v=\frac{(C_{11}-C_{02})_{\mathcal G}}{(C_{11}-C_{02})_{\rm EH}}
=2(n-1)(n+4)K_n-12K_4.}
\tag{2.6}
$$
This is verified exactly for 15 triples covering $n=2,3,4$ and independent rational $K_4,K_n$ (`CHECK 3`). The kinetic coefficient of the GB quadratic action is linear in the background curvatures (as it must be, $\mathcal G$ being quadratic in curvature), so the exact rational evaluations determine the polynomial (2.6).

### 2.3 Internal breathing mode: exact coefficients and $\rho_r=12K_4+2(n-2)(n-3)K_n$

Set
$$
ds_D^2=g_{\mu\nu}(x)\,dx^\mu dx^\nu+e^{2\phi(x)}\gamma_{ij}(y)\,dy^idy^j ,
\tag{2.7}
$$
where $g_{\mu\nu}$ has constant curvature $K_4$ and $\gamma_{ij}$ has constant curvature $K_n$. Put
$p_\mu=\partial_\mu\phi$, $H_{\mu\nu}=\nabla_\mu\nabla_\nu\phi$, $X=g^{\mu\nu}p_\mu p_\nu$,
$\Box\phi=g^{\mu\nu}H_{\mu\nu}$ and
$S_{\mu\nu}=H_{\mu\nu}+p_\mu p_\nu$.
In an orthonormal frame (base indices $a,b$, internal indices $\alpha,\beta$) the curvature components are
$$
\begin{aligned}
R^{(D)}_{\alpha\beta\gamma\delta}
&=\big(K_n e^{-2\phi}-X\big)
  (\delta_{\alpha\gamma}\delta_{\beta\delta}-\delta_{\alpha\delta}\delta_{\beta\gamma}),\\
R^{(D)}_{a\alpha b\beta}&=-S_{ab}\,\delta_{\alpha\beta},\\
R^{(D)}_{abcd}&=R^{(4)}_{abcd},\qquad
R^{(D)}_{ab\alpha\beta}=R^{(D)}_{a\alpha\beta\gamma}=0,
\end{aligned}
\tag{2.8}
$$
which gives
$$
\begin{aligned}
R_D&=R_4+n(n-1)K_n e^{-2\phi}-2n\,\Box\phi-n(n+1)X,\\
R^{(D)}_{\mu\nu}&=R^{(4)}_{\mu\nu}-nS_{\mu\nu},\\
R^{(D)}_{\alpha\beta}&=\Big[(n-1)K_ne^{-2\phi}-\Box\phi-nX\Big]\delta_{\alpha\beta}.
\end{aligned}
\tag{2.9}
$$
Equations (2.8)–(2.9) are derived by the exact Cartan/coframe reduction and cross-checked against the direct jet curvature engine at quadratic order in $\phi$ for $n=2,3$ and random rational $(K_4,K_n,\phi,p,H)$ (`CHECK 2`).

Expanding $e^{n\phi}(R_D)$ and $e^{n\phi}(\mathcal G_D)$ to second order in $\phi$ and integrating by parts on the 4D constant-curvature background gives
$$
\begin{aligned}
\big[e^{n\phi}R_D\big]^{(2)}_{\rm red}
&=n(n-1)X
+\frac n2\Big[12K_4n+K_n(n-1)(n-2)^2\Big]\phi^2,\\
\big[e^{n\phi}\mathcal G_D\big]^{(2)}_{\rm red}
&=n(n-1)\rho_r\,X
+\frac n2\Big[24K_4^2n+24K_4K_n(n-1)(n-2)^2\\
&\hspace{28mm}+K_n^2(n-1)(n-2)(n-3)(n-4)^2\Big]\phi^2,
\end{aligned}
\tag{2.10}
$$
with
$$
\boxed{\rho_r=12K_4+2(n-2)(n-3)K_n.}
\tag{2.11}
$$
Here the four-derivative combination generated by the GB term is exactly
$4n(n-1)\big[(\Box\phi)^2-H_{ab}H^{ab}\big]$, which in four dimensions and on a
4D constant-curvature background reduces, using the Gauss–Bonnet identity
$$
\int d^4x\sqrt{-g_4}\Big[(\Box\phi)^2-(\nabla_a\nabla_b\phi)^2\Big]
=3K_4\int d^4x\sqrt{-g_4}\,(\partial\phi)^2
\tag{2.12}
$$
up to a total derivative, to $12n(n-1)K_4X$; this is where the $12K_4$ term in (2.11) originates. Equations (2.10)–(2.11) are verified symbolically in `verify.py` (`CHECK 2`). Multiplying by $\lambda$ and adding the EH part gives (0.6)–(0.7).

### 2.4 The non-rescaling theorem

**Theorem.** Let $n\ge2$, $K_n\ne0$, and let $\bar g=g_{M_4(K_4)}\oplus g_{S^n(K_n)}$ be any product background of (0.1) (in particular any product vacuum satisfying (0.2)–(0.3)). On the three subspaces (a) 4D TT graviton zero mode, (b) KK vector from an internal Killing vector, and (c) internal breathing mode, the GB/EH second-variation ratios are $\rho_4,\rho_v,\rho_r$ of (0.4). They cannot all be equal:
$$
\rho_4=\rho_v\ \Longrightarrow\ K_4=\frac{2(n-1)}3K_n,
\qquad
\rho_4=\rho_r\ \Longrightarrow\ K_4=\frac{2n-3}{3}K_n,
\tag{2.13}
$$
and the right-hand sides differ by $K_n/3\ne0$. Consequently there exists no constant $c$ such that $\delta^2S_{\mathcal G}=c\,\delta^2S_{\rm EH}$ on the sum of these subspaces; hence no such $c$ on the full space of metric perturbations around a product vacuum.

*Proof.* Insert (0.2) into the three explicit ratios (2.2), (2.6), (2.11). Solving $\rho_4=\rho_v$ gives $K_4=2(n-1)K_n/3$, while $\rho_4=\rho_r$ gives $K_4=(2n-3)K_n/3$; these are incompatible because their difference is $K_n/3$ and $K_n\ne0$. ∎

At the Einstein product vacuum ($\lambda=0$, $K_4=(n-1)K_n/3$) the three ratios are
$$
\rho_4=2n(n-1)K_n,\qquad
\rho_v=2(n-1)(n+2)K_n,\qquad
\rho_r=2(n^2-3n+4)K_n ,
\tag{2.14}
$$
so already the first-order-in-$\lambda$ correction is not a common rescaling. For $K_n=1$ and $n=2,3,4$ these are $(\rho_4,\rho_v,\rho_r)=(4,8,4),(12,20,8),(24,36,16)$ (`CHECK 5`).

**Connection to E1 (KK mass shifts).** The three ratios measure the GB correction to the kinetic normalisation of the 4D graviton, the KK vector and the breathing mode. Because $\rho_4\ne\rho_v$ and $\rho_4\ne\rho_r$ (generically; and the three can never all agree), the GB term cannot be absorbed by a common overall factor. After canonical normalisation, the relative normalisations and mass parameters in the KK vector and scalar sectors shift by
$\lambda(\rho_v-\rho_4)$ and $\lambda(\rho_r-\rho_4)$ at first order. Equations (0.6)–(0.7) and (2.6) supply the exact input needed for the E1 programme of computing KK mass shifts on $S^n$; the full diagonalisation including mixing with the 4D conformal mode is left to E1 (see §5).

---

## 3. Maximally symmetric 5D background: on-shell $\delta H_{ab}=2K\,\delta G_{ab}$

In $D=5$ let $\bar g$ have constant curvature $K$ (Euclidean sphere or Lorentzian $(\mathrm{A)dS}_5$; for $\mathrm{AdS}_5$ of radius $L$, $K=-L^{-2}$). For a transverse-traceless perturbation $h_{ab}$ satisfying the linearized Einstein equation with the background cosmological constant,
$$
\delta G_{ab}+\Lambda h_{ab}=0,
\tag{3.1}
$$
the linearized Lovelock tensor (1.1) satisfies
$$
\boxed{\;\delta H_{ab}=2K\,\delta G_{ab}\;}
\tag{3.2}
$$
identically at every point.

**Exact off-shell operator identity in $D=5$.** The jet computation actually gives, on the same TT jets and for the three curvatures checked,
$$
\delta H_{ab}=4K\,\delta G_{ab}+12K^2\,h_{ab},
\qquad\Longleftrightarrow\qquad
\delta H_{ab}-2K\,\delta G_{ab}=2K\big(\delta G_{ab}+6K\,h_{ab}\big).
\tag{3.2a}
$$
Thus (3.2) follows on the linearized Einstein solution space $\delta G_{ab}+6Kh_{ab}=0$. Moreover the background equations in $D=5$ give $\Lambda_{\rm EGB}=6K+12\lambda K^2$ (since $G_{ab}/g_{ab}=-6K$, $H_{ab}/g_{ab}=-12K^2$), so the full linearized EGB TT operator is
$$
\delta G_{ab}+\Lambda_{\rm EGB}h_{ab}+\lambda\delta H_{ab}
=(1+4\lambda K)\big(\delta G_{ab}+6K h_{ab}\big).
\tag{3.2b}
$$
It is exactly a rescaling of the Einstein TT operator: no new TT mode is introduced and the TT mass-shell relation is unchanged.

**Exact verification.** In Poincaré coordinates on $\mathrm{AdS}_5$ of radius $L$,
$$
ds^2=\frac{L^2}{z^2}\Big(dz^2+\eta_{\mu\nu}dx^\mu dx^\nu\Big),
\qquad \mu,\nu=0,\dots,3,
$$
take the TT ansatz
$$
h_{11}(x,z)=f(z)e^{k x^3},\qquad h_{22}=-f(z)e^{k x^3},
\qquad\text{all other }h_{ab}=0,
\tag{3.3}
$$
with $f(z)=f_0+f_1\zeta+\frac{f_2}{2}\zeta^2+O(\zeta^3)$, $\zeta=z-L$ (so the wave is transverse to $x^3$, traceless, and independent of the other base coordinates). The linearized Einstein equation reduces to one linear relation between $f_2,f_1,f_0,k^2$ (e.g. for $L=1$: $f_2+(k^2-4)f_0+f_1=0$). Solving this relation and evaluating all components of (3.1) at the origin gives zero for $L=1,2,\tfrac12$ and for $k^2=0,1,4$ and several $(f_0,f_1)$; at the same time the component ratios $\delta H_{ab}/\delta G_{ab}$ equal $2K=-2/L^2$ exactly (`CHECK 6`, exact rational arithmetic). If the on-shell relation is not imposed (fixed $f_2$), the ratio $\delta H_{11}/\delta G_{11}$ changes with $k^2$ (for $L=1$: $-5/2$ at $k=0$ versus $-12/5$ at $k=1$), showing explicitly that the identity (3.2) is an on-shell statement.

**Consequence.** By (3.2b) the linearized TT operator of 5D EGB around a maximally symmetric vacuum is $(1+4\lambda K)$ times the linearized Einstein TT operator $\delta G_{ab}+6Kh_{ab}$; in particular on the Einstein solution space $\delta H_{ab}=2K\delta G_{ab}$. The GB combination therefore only rescales the TT operator and adds no new TT mode or mass-shell deformation; this is the precise geometric content, at the pure-metric level, of the 5D rescaled-action statement quoted in the archived literature audit [L: arXiv:2611.15444, abstract: *“The Gauss-Bonnet combination adds no new modes: around its supersymmetric vacuum, the quadratic action is a rescaled copy of that of the two-derivative theory”*].

---

## 4. Computational method and reproducibility

All **[D]** identities are verified by `verify.py` using:

1. **Truncated jet engine over $\mathbb Q$** (`epsring.py`, `diffgeo2.py`). A multivariate Taylor polynomial in the $D$ coordinates, truncated to total degree $2$, with coefficients in the truncated ring of dual numbers $a_0+a_1\varepsilon+a_2\varepsilon^2$ (exact `fractions.Fraction`). Given a metric jet (background curvature in Riemann normal coordinates plus a perturbation), it computes Christoffel symbols, the full Riemann tensor, Ricci tensor, scalar curvature, $R_{abcd}R^{abcd}-4R_{ab}R^{ab}+R^2$ and the Lovelock tensor $H_{ab}$ at the origin, exact through $O(\varepsilon^2)$.
2. **Calibration** (`CHECK 1`): on a unit 4-sphere in both Lorentzian and Euclidean signatures the engine returns $R=12$, $\mathcal G=24$, and $H_{ab}=0$ identically, as required by the 4D topological identity; it reproduces the $\mathrm{AdS}_5$ background $R=-20$, $\mathcal G=120$.
3. **Symbolic cross-checks**: sympy is used independently for the Cartan warped-product reduction (2.8)–(2.12), for eliminating $\Lambda$ in the vacuum equations (1.3) $\to$ (0.2)–(0.3), and for the incompatibility algebra (2.13).
4. **Command.** Running `python3 verify.py` from this directory reproduces `verify_output.txt` in about 30 seconds (exact arithmetic; no network, no randomness, no floating point) and prints `155 checks passed.` followed by `ALL CHECKS PASSED`.

---

## 5. Scope, limitations, and what is not claimed

* The theorem concerns **second variations on explicit subspaces** of metric perturbations of product backgrounds. It does not identify the fully diagonalised physical KK mass spectrum (mixing of the breathing mode with the 4D conformal mode and with other scalar harmonics is part of E1); the ratios $\rho_X$ are exact ratios of second-variation functionals on those subspaces, and their incompatibility already excludes any common rescaling of the full quadratic action.
* We do not claim that the product vacua are stable or that they exist for all $(\lambda,K_n)$: (0.2) is quadratic in $K_4$ and may have complex roots or a degenerate branch for special couplings. We proved the general algebraic equations and verified four exact rational vacua component-by-component.
* The 5D maximally symmetric identity (3.2) is verified exactly over a spanning family of on-shell TT modes in Poincaré $\mathrm{AdS}_5$ at three curvatures; we did not classify all normalisable $\mathrm{AdS}_5$ TT modes, nor perform a supergravity auxiliary-field audit of arXiv:2611.15444. Only the geometric pure-metric GB statement is addressed.
* No literature-priority claim is made. No fractional/p-adic/adelic KK material (smy59k4c7 m1–m8) is used or duplicated.

---

## 6. Relation to archived work

* **Archived open items.** `results/kk_roadmap.md` lists **E6** (“Gauss–Bonnet around maximally symmetric vs product vacua (2611.15444): GB invisibility at quadratic order quoted; product-vacuum counterexample not fully checked”) and **E1** (“EGB reduction on $S^n$ and KK mass shifts”) as T1 open items. `results/kk_findings/d3_egb_reduction/report.md` §4.4 explicitly leaves the product-vacuum quadratic computation and the KK mass shifts open ([O]). This report settles the E6 product-vacuum quadratic counterexample with explicit constants and the exact maximally symmetric 5D on-shell identity, and supplies exact coefficients needed for E1.
* **Archived E2 material is disjoint.** `results/kk_findings/e2_*` and `e2_operator_basis` settled the 4D operator basis/IBP quotient for the $S^1$ reduction (direction E2). The present result is on the higher-dimensional product $M_4(K_4)\times S^n(K_n)$ with $n\ge2$, different observables (second-variation sector ratios, vacuum branch equation, 5D on-shell Lovelock identity), and does not repeat the $S^1$ 368-monomial computation.
* **Archived literature input.** `results/kk_findings/d3_egb_reduction/lit/quotes.md` contains the verbatim abstract of arXiv:2611.15444 used for the 5D rescaled-action comparison [L]; no new literature claim is made.
* **New material here.** Equations (0.2)–(0.7), (2.1)–(2.14), the on-shell identity (3.2) and all exact checks in `verify.py` are new to this report; helper scripts `epsring.py`, `diffgeo2.py`, `curv_tensors.py` were written for this run.
