# Relativistic fractional oscillators at finite amplitude: exact elliptic solutions, energy rebound, and definition/order obstructions

## 0. Summary of results

We study a one-dimensional relativistic particle of rest mass $m>0$ in an external harmonic potential
$V(x)=\tfrac12 m\omega^2 x^2$ whose centre is at rest in a fixed inertial frame. The model is deliberately not Lorentz invariant: the potential selects a rest frame, and we prove this as a no-go statement (Proposition 1.1). The coordinate time $t$ below is the time of that frame; proper time $\tau$ is Lorentz scalar. This is the natural setting in which a relativistic oscillator can be defined at all.

The report proves the following checkable results.

1. **Exact relativistic oscillator.** The undamped relativistic oscillator has energy $H=\sqrt{m^2c^4+p^2c^2}+\frac12m\omega^2x^2$, is periodic for every finite energy, and admits an exact proper-time solution in terms of the Jacobi elliptic function $\operatorname{cd}$,
   $$x(\tau)=A\,\operatorname{cd}\!\Big(\omega\sqrt{1+\tfrac{\varepsilon}{2}}\,\tau,k\Big),\qquad
   \varepsilon=\frac{H-mc^2}{mc^2},\quad A=\frac{\sqrt{2\varepsilon}\,c}{\omega},\quad k^2=\frac{\varepsilon}{2+\varepsilon}.$$
   Its laboratory period is given exactly both by a regular integral and by complete elliptic integrals,
   $$T(\varepsilon)=\frac{2\sqrt2}{\omega}\sqrt{\varepsilon}\int_0^1\frac{g(1+\varepsilon v)}{\sqrt{1-v}}\,dv
   =\frac{4\sqrt{2\varepsilon}}{\omega}\left(\frac{E(k)}{k}-\frac{kK(k)}{\varepsilon}\right),\qquad g(z)=\frac{z}{\sqrt{z^2-1}},$$
   is strictly increasing in $\varepsilon$, tends to $2\pi/\omega$ as $\varepsilon\downarrow0$, and grows as $4\sqrt{2\varepsilon}/\omega$ as $\varepsilon\to\infty$. In the ultrarelativistic limit the orbit converges uniformly, after rescaling time by $T$, to a triangular wave of speed $c$.

2. **Energy balance with memory.** For the fractional oscillator
   $$\frac{d}{dt}\Big(\frac{m\dot x}{\sqrt{1-\dot x^2/c^2}}\Big)+m\omega^2x+\lambda\,\mathcal D^\alpha x=0,$$
   with $\mathcal D^\alpha={}^{C}D_{0+}^{\alpha}$ (Caputo) or ${}^{RL}D_{0+}^{\alpha}$ (Riemann--Liouville), $0<\alpha<1$, the exact energy identity is
   $$\frac{dH}{dt}=-\lambda\,\dot x(t)\,\mathcal D^\alpha x(t).$$
   For the Caputo derivative, the cumulative work is always a positive semidefinite quadratic form in $v=\dot x$:
   $$\int_0^T v(t)\,{}^{C}D_{0+}^\alpha x(t)\,dt
   =\frac{1}{2\Gamma(1-\alpha)}\int_{\mathbb R^2}\frac{\tilde v(s)\tilde v(t)}{|s-t|^\alpha}\,ds\,dt\ge0,$$
   where $\tilde v=v\,\mathbf1_{(0,T)}$; hence $H(T)\le H(0)$ for every $T>0$. Nevertheless, the pointwise rate $-\lambda v\,{}^{C}D_{0+}^\alpha x$ changes sign: after a turning point of a small-damping relativistic oscillation it is strictly positive for a nonempty time interval (Theorem 3.4), so the Caputo oscillator is **cumulatively passive but not pointwise dissipative**.

3. **Riemann--Liouville initial-data defect.** For the Riemann--Liouville equation the same initial data $x(0)=x_0>0$, $\dot x(0)=0$ produce a singular force $-{\lambda x_0}{t^{-\alpha}}/\Gamma(1-\alpha)$ from the memory of the initial displacement. For every $\lambda>0$ the energy satisfies $\dot H(t)>0$ for all sufficiently small $t>0$ and $H(t)>H(0)$ on a nonempty interval (Theorem 3.6). Thus the RL oscillator is not passive even cumulatively at short times, unlike the Caputo one.

4. **Comparison with local damping.** With local relativistic drag $-\mu v$, $dH/dt=-\mu v^2\le0$ and $H$ strictly decreases on every nontrivial trajectory. The three laws therefore differ in their energy monotonicity, their short-time singularities and their long-time tails.

5. **Linearised stability and fractional tails.** The linearised fractional oscillator
   $\ddot x+a\,{}^{C}D_{0+}^\alpha x+\omega^2x=0$ ($a=\lambda/m$) has no characteristic roots in the closed right half-plane of the principal branch. Its solution decays algebraically, with exact leading tails
   $$x(t)=\frac{a x_0}{\omega^2}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}+O(t^{-2\alpha})\quad(x_0\ne0),$$
   $$x(t)=-\frac{a v_0}{\omega^4}\frac{t^{-\alpha-1}}{\Gamma(-\alpha)}+O(t^{-2\alpha-1})\quad(x_0=0,\ v_0\ne0),$$
   to be contrasted with exponential decay of the local damped oscillator.

6. **Limits and order dependence.** The small-amplitude limit converges to the nonrelativistic fractional oscillator with $O(\sigma^2)$ error for initial displacement and velocity of size $\sigma$. The fractional order cannot be removed without changing the model: as $\alpha\downarrow0$, ${}^{C}D^\alpha x\to x(t)-x(0)$ and ${}^{RL}D^\alpha x\to x(t)$; as $\alpha\uparrow1$, both tend to $\dot x$. In particular the Caputo term is a restoring shift rather than damping at $\alpha=0$.

All identities have symbolic and numerical verification; the scripts and saved outputs are listed in Appendix C.

---

## 1. Conventions, definitions and the preferred-frame obstruction

### 1.1 Minkowski kinematics

We use the $1+1$ Minkowski metric $\eta_{\mu\nu}=\mathrm{diag}(1,-1)$ on coordinates $x^\mu=(ct,x)$, so that $x_\mu x^\mu=c^2t^2-x^2$. For a future-directed timelike worldline $x^\mu(\tau)$ parametrised by proper time $\tau$,
$$u^\mu=\frac{dx^\mu}{d\tau}=(\gamma c,\gamma v),\qquad u_\mu u^\mu=c^2,\qquad \gamma=(1-v^2/c^2)^{-1/2},$$
where $v=dx/dt$. The four-momentum is $p^\mu=mu^\mu=(E_{\rm kin}/c,p)$ with $p=m\gamma v=m\gamma\dot x$; the mass-shell relation is $p_\mu p^\mu=m^2c^2$. For the oscillator in a fixed frame we use its total conserved energy
$$H(x,p)=\sqrt{m^2c^4+p^2c^2}+\frac12m\omega^2x^2.$$
The external potential is not a Lorentz scalar; it is an external field with a definite rest frame.

### 1.2 Fractional operators and function spaces

For $0<\alpha<1$ and $f\in L^1(0,T)$ define the Riemann--Liouville integral and derivatives
$$I_{0+}^{\beta}f(t)=\frac1{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}f(s)\,ds\quad(\beta>0),$$
$${}^{RL}D_{0+}^{\alpha}f(t)=\frac{d}{dt}I_{0+}^{1-\alpha}f(t),\qquad
{}^{C}D_{0+}^{\alpha}f(t)=I_{0+}^{1-\alpha}f'(t),$$
the latter for $f\in AC[0,T]$. For such $f$ one has the exact decomposition
$${}^{RL}D_{0+}^{\alpha}f(t)={}^{C}D_{0+}^{\alpha}f(t)+\frac{f(0)}{\Gamma(1-\alpha)}t^{-\alpha}. \tag{1.1}$$
In the Laplace domain, with $\Re s>0$ and the principal branch $|\arg s|<\pi$,
$$\mathcal L\{{}^{C}D_{0+}^{\alpha}f\}(s)=s^{\alpha}\widehat f(s)-s^{\alpha-1}f(0),\qquad
\mathcal L\{{}^{RL}D_{0+}^{\alpha}f\}(s)=s^{\alpha}\widehat f(s). \tag{1.2}$$
For Caputo solutions below we have $x\in C^2[0,T]$ and $v=\dot x\in C^1[0,T]$; for RL solutions at initial data with $x(0)\ne0$ we have $x\in C^1[0,T]$, $v\in C[0,T]$, $H\in C[0,T]$ and the equation holds for $t>0$ with $\dot H$ continuous for $t>0$. All integrals involving the weak singularity $t^{-\alpha}$ converge absolutely because $\alpha<1$.

### 1.3 The harmonic potential necessarily selects a frame (no-go)

**Proposition 1.1.** Let $V:\mathbb R\to\mathbb R$ be $C^1$ and consider the action
$$S[x]=-\int\Big(mc^2\sqrt{1-\dot x^2/c^2}+V(x)\Big)\,dt$$
in an inertial frame $(ct,x)$. Under a Lorentz boost of velocity $v_0\ne0$ to coordinates $(ct',x')$, with $x=\gamma_0(x'+v_0t')$, $t=\gamma_0(t'+v_0x'/c^2)$ and $\gamma_0=(1-v_0^2/c^2)^{-1/2}$, one has
$$S[x]=-\int\Big(mc^2\sqrt{1-\dot x'^2/c^2}
+V\!\big(\gamma_0(x'+v_0t')\big)\,\gamma_0\big(1+v_0\dot x'/c^2\big)\Big)\,dt'. \tag{1.3}$$
Consequently no nonconstant static potential is boost invariant. In particular, a centre at $x=0$ in the original frame moves with velocity $-v_0$ in the boosted frame, and the only nonconstant term in (1.3) is explicitly time dependent.

*Proof.* The proper-time term is invariant because $\sqrt{1-\dot x^2/c^2}\,dt=d\tau=\sqrt{1-\dot x'^2/c^2}\,dt'$. For the potential term, $d t=\gamma_0(1+v_0\dot x'/c^2)\,dt'$ and $x=\gamma_0(x'+v_0t')$; substituting gives (1.3). If $V$ is constant, the potential term is $V_0 t$, which is not invariant either but shifts the action by a total time translation in the original frame and has no equation-of-motion effect. More directly, a particle held at rest in the boosted frame ($\dot x'=0$) experiences the force $-\partial_{x'}V(\gamma_0(x'+v_0t'))=-\gamma_0 V'(\gamma_0(x'+v_0t'))$, which depends explicitly on $t'$ whenever $V'\not\equiv0$. Equivalently, the level set $x=0$ transforms to $x'=-v_0t'$. $\square$

Thus a “relativistic fractional oscillator” can be covariant at most under the little group of the potential frame (time translations and the reflection $x\mapsto-x$). We work in that frame; the proper-time formulas below retain the invariant Lorentz scalar $\tau$ and exhibit the frame dependence solely through the potential and the laboratory period.

---

## 2. The undamped relativistic oscillator: exact solutions and period

Consider the action in the potential rest frame
$$S[x]=-\int\Big(mc^2\sqrt{1-\dot x^2/c^2}+\frac12m\omega^2x^2\Big)\,dt .$$
The momentum and equations of motion are
$$p=\frac{m\dot x}{\sqrt{1-\dot x^2/c^2}},\qquad
\dot x=\frac{p\,c^2}{\sqrt{m^2c^4+p^2c^2}},\qquad \dot p=-m\omega^2x. \tag{2.1}$$
The Hamiltonian is $H(x,p)$ above; differentiating uses $\partial_p\sqrt{m^2c^4+p^2c^2}=p c^2/\sqrt{m^2c^4+p^2c^2}=v$.

**Proposition 2.1 (energy and periodicity).** Every solution of (2.1) with finite energy satisfies $H(x(t),p(t))=H(0)$. If $H(0)>mc^2$, the solution is periodic with nonzero amplitude; if $H(0)=mc^2$ it is the equilibrium $x=p=0$. For a non-equilibrium orbit put
$$\Delta=H(0)-mc^2>0,\qquad
\varepsilon=\frac{\Delta}{mc^2}>0,\qquad
A=\sqrt{\frac{2\Delta}{m\omega^2}}=\frac{\sqrt{2\varepsilon}\,c}{\omega}. \tag{2.2}$$
At the turning points $p=0$, $x=\pm A$; at $x=0$ the speed is maximal and strictly less than $c$.

*Proof.* $\dot H=v\dot p+m\omega^2xv=0$. The level set $H=E$ reads
$p^2c^2=(E-\frac12m\omega^2x^2)^2-m^2c^4$, whose right-hand side is nonnegative precisely for $|x|\le A$ (with equality at $p=0$). It is a smooth closed oval because $E>mc^2$ and $E-\frac12m\omega^2x^2\ge mc^2>0$ on it. Hence the orbit is a nonconstant compact trajectory with $|x|\le A$ and $|p|\le p_{\max}<\infty$, so $|v|<c$. $\square$

### 2.1 Exact proper-time solution

Use proper time $\tau$ and write $s=\omega\tau$, $u=x/A$. Since $dx/d\tau=p/m$ and $dp/d\tau=\gamma\dot p=-m\omega^2x\gamma$ with $\gamma=(H-\frac12m\omega^2x^2)/(mc^2)$, on the energy surface $H=mc^2(1+\varepsilon)$,
$$\gamma=\frac{H-\frac12m\omega^2x^2}{mc^2}=1+\varepsilon(1-u^2)=:Q(u). \tag{2.3}$$
Consequently $d^2x/d\tau^2=(1/m)dp/d\tau=-\omega^2x\gamma$, i.e.
$$u_{ss}+u\big(1+\varepsilon-\varepsilon u^2\big)=0,\qquad u(0)=1,\quad u_s(0)=0. \tag{2.4}$$

**Theorem 2.2 (Jacobi elliptic solution).** Let
$$k^2=\frac{\varepsilon}{2+\varepsilon},\qquad \operatorname{cd}(z,k)=\frac{\operatorname{cn}(z,k)}{\operatorname{dn}(z,k)}.$$
For every $\varepsilon>0$ the unique solution of (2.4) is
$$u(s)=\operatorname{cd}\!\big(\sqrt{1+\tfrac{\varepsilon}{2}}\,s,k\big)
=\operatorname{sn}\!\big(\sqrt{1+\tfrac{\varepsilon}{2}}\,s+K(k),k\big), \tag{2.5}$$
where $K(k)=\int_0^{\pi/2}(1-k^2\sin^2\theta)^{-1/2}d\theta$. In the original variables,
$$x(\tau)=A\,\operatorname{cd}\!\big(\omega\sqrt{1+\tfrac{\varepsilon}{2}}\,\tau,k\big). \tag{2.6}$$
The proper-time period is
$$T_\tau(\varepsilon)=\frac{4K(k)}{\omega\sqrt{1+\varepsilon/2}}. \tag{2.7}$$

*Proof.* Multiplying (2.4) by $u_s$ and using the turning condition gives the first integral
$$u_s^2=(1-u^2)\Big(1+\frac{\varepsilon}{2}(1-u^2)\Big)
=\Big(1+\frac{\varepsilon}{2}\Big)(1-u^2)(1-k^2u^2), \tag{2.8}$$
since $k^2=(\varepsilon/2)/(1+\varepsilon/2)=\varepsilon/(2+\varepsilon)$. The Jacobi function $y(z)=\operatorname{sn}(z,k)$ satisfies $(y')^2=(1-y^2)(1-k^2y^2)$, $y(0)=0$. Therefore $u(s)=\operatorname{sn}(\sqrt{1+\varepsilon/2}\,s+K,k)$ satisfies (2.8), starts at $u(0)=\operatorname{sn}(K,k)=1$ with $u_s(0)=0$, and is $C^2$; uniqueness for the regular second-order ODE (2.4) identifies it with the solution. The identity $\operatorname{sn}(z+K)=\operatorname{cn}(z)/\operatorname{dn}(z)$ gives (2.5). The function $\operatorname{cd}$ has period $4K$ in its argument, giving (2.7). $\square$

### 2.2 Exact laboratory period

**Theorem 2.3 (period formulas).** Let $\varepsilon>0$, $k=\sqrt{\varepsilon/(2+\varepsilon)}$, and let $K(k),E(k)$ be the complete elliptic integrals of the first and second kind. The laboratory period $T(\varepsilon)$ of the undamped relativistic oscillator of energy $H=mc^2(1+\varepsilon)$ is
$$\boxed{\;T(\varepsilon)=\frac{2\sqrt2}{\omega}\sqrt{\varepsilon}\int_0^1\frac{g(1+\varepsilon v)}{\sqrt{1-v}}\,dv,\qquad
g(z)=\frac{z}{\sqrt{z^2-1}},\;} \tag{2.9}$$
and equivalently
$$T(\varepsilon)=\frac{4K(k)}{\omega\sqrt{1+\varepsilon/2}}
\left[1+\varepsilon-\varepsilon\,\frac{K(k)-E(k)}{k^2K(k)}\right]
=\frac{4\sqrt{2\varepsilon}}{\omega}\left(\frac{E(k)}{k}-\frac{kK(k)}{\varepsilon}\right). \tag{2.10}$$

*Proof.* From $H=mc^2(1+\varepsilon)$ and $V=\Delta u^2=\varepsilon mc^2u^2$,
$H-V=mc^2\big(1+\varepsilon(1-u^2)\big)=mc^2Q(u)$ and
$p^2c^2=(H-V)^2-m^2c^4=m^2c^4(Q(u)^2-1)$. Hence
$|\dot x|=c\sqrt{Q^2-1}/Q$ and, using $x=Au$,
$$\frac{T}{4}=\int_0^A\frac{dx}{|\dot x|}
=\frac{A}{c}\int_0^1\frac{Q(u)}{\sqrt{Q(u)^2-1}}\,du
=\frac{A}{c}\int_0^1 g(1+\varepsilon(1-u^2))\,du. \tag{2.11}$$
Since $4A/c=4\sqrt{2\varepsilon}/\omega$, it remains to transform the $u$-integral. Put $s=\varepsilon(1-u^2)$; then $u=\sqrt{1-s/\varepsilon}$, $du=-ds/(2\varepsilon\sqrt{1-s/\varepsilon})$, and with $s=\varepsilon v$ one gets
$$\int_0^1 g(1+\varepsilon(1-u^2))\,du=\frac12\int_0^1\frac{g(1+\varepsilon v)}{\sqrt{1-v}}\,dv.$$
Multiplying by $4A/c=4\sqrt{2\varepsilon}/\omega$ gives the coefficient $2\sqrt{2\varepsilon}/\omega$ in (2.9).

For (2.10), $dt/d\tau=\gamma=Q(u(\tau))$. Integrating over one proper period $T_\tau=4K/(\omega\sqrt{1+\varepsilon/2})$ gives
$T=\int_0^{T_\tau}Q\,d\tau=T_\tau[1+\varepsilon-\varepsilon\langle u^2\rangle_\tau]$.
With $u(s)=\operatorname{sn}(\sqrt{1+\varepsilon/2}s+K,k)$ and $\int_0^K\operatorname{sn}^2(z,k)dz=(K-E)/k^2$, the average over a full $4K$ argument is $\langle u^2\rangle_\tau=(K-E)/(k^2K)$. This gives the first expression in (2.10). Substituting $k^2=\varepsilon/(2+\varepsilon)$ and $\sqrt{1+\varepsilon/2}=\sqrt{(2+\varepsilon)/2}$ simplifies it to the second; the algebra is verified symbolically in `scripts/verify_symbolic.py` and numerically to $10^{-38}$ in `scripts/verify_elliptic.py`. $\square$

**Proposition 2.4 (strict frequency redshift and limits).** The period $T(\varepsilon)$ is strictly increasing in $\varepsilon>0$, hence the frequency $\Omega(\varepsilon)=2\pi/T(\varepsilon)$ strictly decreases from $\omega$ to $0$ as the energy grows. Moreover
$$\lim_{\varepsilon\downarrow0}T(\varepsilon)=\frac{2\pi}{\omega},\qquad
T(\varepsilon)\sim\frac{4\sqrt{2\varepsilon}}{\omega}=\frac{4A}{c}\quad(\varepsilon\to\infty). \tag{2.12}$$

*Proof.* Insert $z=1+\varepsilon v$ in the integral (2.9). For fixed $v>0$,
$$\frac{d}{d\varepsilon}\big[\sqrt{\varepsilon}\,g(1+\varepsilon v)\big]
=\frac{1}{2\sqrt{\varepsilon}}\left[g(z)-\frac{2(z-1)}{(z^2-1)^{3/2}}\right]
=\frac{1}{2\sqrt{\varepsilon}}\frac{(z-1)^2(z+2)}{(z^2-1)^{3/2}}>0, \tag{2.13}$$
because $z>1$. The last expression is integrable near $v=0$ (it behaves like $C(\varepsilon v)^{1/2}$) and near $v=1$, so differentiation under the integral sign is justified by dominated convergence; hence $T'(\varepsilon)>0$. For the small-$\varepsilon$ limit, $g(1+\varepsilon v)\sim(2\varepsilon v)^{-1/2}$ gives
$$T(\varepsilon)\sim\frac{2\sqrt2}{\omega}\sqrt\varepsilon\int_0^1\frac{dv}{\sqrt{2\varepsilon v}\sqrt{1-v}}
=\frac{2}{\omega}B(\tfrac12,\tfrac12)=\frac{2\pi}{\omega}.$$
For $\varepsilon\to\infty$, $g(1+\varepsilon v)\to1$ for every $v\in(0,1)$ and a dominated bound holds, so $T(\varepsilon)\sim\frac{2\sqrt{2\varepsilon}}{\omega}\int_0^1(1-v)^{-1/2}dv=\frac{4\sqrt{2\varepsilon}}{\omega}$. $\square$

### 2.3 Ultrarelativistic triangular limit and proper-time shrinkage

**Proposition 2.5 (triangular wave limit).** For the undamped orbit starting at $x=A$, $p=0$, set $u_\varepsilon(t)=x_\varepsilon(t)/A_\varepsilon\in[-1,1]$ and rescale time by the period: $\widehat u_\varepsilon(\sigma)=u_\varepsilon(\sigma T(\varepsilon))$, $\sigma\in[0,1]$. Then, as $\varepsilon\to\infty$, $\widehat u_\varepsilon\to\Phi$ uniformly on $[0,1]$, where $\Phi$ is the triangular wave with $\Phi(0)=1$, $\Phi=0$ at $\sigma=1/4$, $\Phi=-1$ at $\sigma=1/2$, $\Phi=0$ at $\sigma=3/4$, and $\Phi(1)=1$.

*Proof.* The quarter time from $u=0$ to $u\in[0,1]$ is
$$\frac{\tau(u)}{T/4}=\frac{\int_0^u g(1+\varepsilon(1-w^2))\,dw}{\int_0^1 g(1+\varepsilon(1-w^2))\,dw}.$$
For every fixed $u<1$, $g(1+\varepsilon(1-w^2))\to1$ uniformly on $[0,u]$, while the denominator $\int_0^1 g(1+\varepsilon(1-w^2))dw$ tends to $1$; hence $\tau(u)/(T/4)\to u$ for $u\in[0,1)$, and the endpoint also follows by monotonicity and continuity. The inverse function $u\mapsto$ rescaled time is therefore uniformly close to the linear/constant-speed triangular profile; patching the four quarters gives uniform convergence. $\square$

The proper-time period (2.7) behaves oppositely: with $k\to1$, $K(k)\sim\log(4/\sqrt{1-k^2})$ and $\sqrt{1+\varepsilon/2}\sim\sqrt{\varepsilon/2}$, so
$$T_\tau(\varepsilon)\sim\frac{4\log(2\sqrt{2\varepsilon})}{\omega\sqrt{\varepsilon/2}}\longrightarrow0
\quad(\varepsilon\to\infty), \tag{2.14}$$
while the laboratory period grows like $\sqrt\varepsilon$. This is the exact finite-amplitude form of relativistic time dilation: a highly energetic oscillator executes short proper-time cycles but long laboratory-time cycles.

---
## 3. Fractional damping in the potential rest frame

### 3.1 The three models and their exact energy identity

Let $\lambda>0$ (dimension $M T^{\alpha-2}$) and $0<\alpha<1$. In the rest frame of the potential we consider:

$$(\mathrm M_C)\qquad \frac{d}{dt}\Big(\frac{m\dot x}{\sqrt{1-\dot x^2/c^2}}\Big)+m\omega^2x+\lambda\,{}^{C}D_{0+}^{\alpha}x=0,$$
$$(\mathrm M_{RL})\qquad \frac{d}{dt}\Big(\frac{m\dot x}{\sqrt{1-\dot x^2/c^2}}\Big)+m\omega^2x+\lambda\,{}^{RL}D_{0+}^{\alpha}x=0,$$
$$(\mathrm M_{loc})\qquad \frac{d}{dt}\Big(\frac{m\dot x}{\sqrt{1-\dot x^2/c^2}}\Big)+m\omega^2x+\mu\dot x=0,\qquad \mu\ge0.$$
Initial data are $x(0)=x_0$, $\dot x(0)=v_0$ with $|v_0|<c$.

**Proposition 3.1 (exact energy balance).** Let $p=m\dot x/\sqrt{1-\dot x^2/c^2}$ and $H=\sqrt{m^2c^4+p^2c^2}+\frac12m\omega^2x^2$.

(i) For every solution of $(\mathrm M_C)$ one has for all $t$ in its interval of existence
$$\frac{dH}{dt}=-\lambda\,\dot x(t)\,{}^{C}D_{0+}^{\alpha}x(t),\qquad
H(t)-H(0)=-\lambda\int_0^t\dot x(s)\,{}^{C}D_{0+}^{\alpha}x(s)\,ds. \tag{3.1}$$

(ii) For every solution of $(\mathrm M_{RL})$ one has for $t>0$
$$\frac{dH}{dt}=-\lambda\,\dot x(t)\,{}^{RL}D_{0+}^{\alpha}x(t), \tag{3.2}$$
and the same integrated identity holds on compact intervals of $t>0$.

(iii) For $(\mathrm M_{loc})$ one has $dH/dt=-\mu\dot x^2\le0$, and if $\mu>0$ then $H(t)=H(0)-\mu\int_0^t\dot x(s)^2ds$ is strictly decreasing on every nontrivial trajectory.

*Proof.* Since $\partial H/\partial x=m\omega^2x$ and $\partial H/\partial p=p c^2/\sqrt{m^2c^4+p^2c^2}=\dot x$, the chain rule gives
$$\frac{dH}{dt}=\dot x\,\dot p+m\omega^2x\,\dot x
=\dot x\big(\dot p+m\omega^2x\big).$$
Equations $(\mathrm M_C)$ and $(\mathrm M_{RL})$ give $\dot p+m\omega^2x=-\lambda\,{}^{C}D_{0+}^{\alpha}x$ or $-\lambda\,{}^{RL}D_{0+}^{\alpha}x$; inserting yields (3.1)--(3.2). For $(\mathrm M_{loc})$ insert $-\mu\dot x$. If $\dot x=0$ on an interval then $p=0$ there, so $x$ is constant and the equation of motion forces $x=0$; a nontrivial trajectory has $\dot x\not\equiv0$ and hence $\int\dot x^2>0$ on every interval of positive length. $\square$

---

### 3.2 Caputo damping is cumulatively passive

**Theorem 3.2 (positive-definite work form).** Fix $0<\alpha<1$, $T>0$ and $v\in L^2(0,T)$. Extend $v$ by zero to $\mathbb R$ and write $x(t)=x_0+\int_0^t v(s)ds$. Then
$$\mathcal W_T[v]:=\int_0^T v(t)\,{}^{C}D_{0+}^{\alpha}x(t)\,dt
=\frac{1}{2\Gamma(1-\alpha)}\int_{\mathbb R}\int_{\mathbb R}\frac{\tilde v(s)\tilde v(t)}{|s-t|^\alpha}\,ds\,dt\ge0, \tag{3.3}$$
where $\tilde v=v\,\mathbf1_{(0,T)}$. Equality holds if and only if $v=0$ a.e.

*Proof.* Since ${}^{C}D_{0+}^{\alpha}x=I_{0+}^{1-\alpha}v$,
$$\mathcal W_T[v]=\frac1{\Gamma(1-\alpha)}\int_0^T\!\!\int_0^t v(t)v(s)(t-s)^{-\alpha}\,ds\,dt.$$
The kernel $(t-s)^{-\alpha}$ is symmetric under $s\leftrightarrow t$; adding the two triangles gives
$$\mathcal W_T[v]=\frac{1}{2\Gamma(1-\alpha)}\int_0^T\!\!\int_0^T v(s)v(t)|t-s|^{-\alpha}\,ds\,dt
=\frac{1}{2\Gamma(1-\alpha)}\int_{\mathbb R^2}\frac{\tilde v(s)\tilde v(t)}{|s-t|^\alpha}\,ds\,dt.$$
The kernel $K_\alpha(x)=|x|^{-\alpha}$ is locally integrable and tempered for $0<\alpha<1$, and its distributional Fourier transform is
$$\widehat K_\alpha(\xi)=\int_{\mathbb R}e^{-i\xi x}|x|^{-\alpha}dx
=2\Gamma(1-\alpha)\sin\!\Big(\frac{\pi\alpha}{2}\Big)|\xi|^{\alpha-1}>0
\quad(\xi\ne0). \tag{3.4}$$
By Plancherel,
$$\int_{\mathbb R^2}\frac{\tilde v(s)\tilde v(t)}{|s-t|^\alpha}\,ds\,dt
=\frac1{2\pi}\int_{\mathbb R}|\widehat{\tilde v}(\xi)|^2\widehat K_\alpha(\xi)\,d\xi\ge0.$$
The density $\widehat K_\alpha$ is strictly positive a.e.; hence equality forces $\widehat v=0$ a.e., i.e. $v=0$ a.e. $\square$

**Corollary 3.3 (Caputo energy bound and global existence).** For every solution of $(\mathrm M_C)$ and every $T$ in its interval of existence,
$$H(T)=H(0)-\lambda\,\mathcal W_T[\dot x]\le H(0), \tag{3.5}$$
with strict inequality unless $\dot x=0$ a.e. on $(0,T)$. Moreover the solution exists for all $t\ge0$: from (3.5),
$$|x(t)|\le\sqrt{\frac{2H(0)}{m\omega^2}},\qquad
p(t)^2c^2\le H(0)^2-m^2c^4,\qquad
|\dot x(t)|\le c\sqrt{1-\frac{m^2c^4}{H(0)^2}}<c, \tag{3.6}$$
so the trajectory remains in a compact subset of the domain $|\dot x|<c$ on which the Volterra equation is locally well posed (Lemma A.1); the standard continuation argument gives a global solution.

*Proof.* The identity follows from (3.1) and (3.3). The bounds follow because both terms in $H$ are nonnegative. The local well-posedness and continuation statement is proved in Appendix A. $\square$

---

### 3.3 Pointwise failure after a turning point: transient energy rebound

Cumulative passivity (3.5) does not imply that $t\mapsto H(t)$ is nonincreasing. We now prove that for every Caputo order $0<\alpha<1$ a genuine rebounded segment appears after the first turning point.

**Theorem 3.4 (Caputo turning-point rebound).** Fix $0<\alpha<1$, $m,\omega,c,A>0$. Let $x_\lambda$ be the solution of $(\mathrm M_C)$ with
$$x_\lambda(0)=A,\qquad \dot x_\lambda(0)=0.$$
There exists $\lambda_0=\lambda_0(\alpha,m,\omega,c,A)>0$ such that for every $0<\lambda<\lambda_0$:

1. there is a first time $t_*(\lambda)>0$ with $\dot x_\lambda(t_*(\lambda))=0$, and $\dot x_\lambda(t)<0$ for $0<t<t_*(\lambda)$;
2. $\ddot x_\lambda(t_*(\lambda))>0$ (the turning point is a strict minimum of $x_\lambda$);
3. there exists $\delta_\lambda>0$ such that
   $$\frac{dH_\lambda}{dt}(t)=-\lambda\,\dot x_\lambda(t)\,{}^{C}D_{0+}^{\alpha}x_\lambda(t)>0
   \qquad\text{for all }t\in(t_*(\lambda),t_*(\lambda)+\delta_\lambda). \tag{3.7}$$

In particular $H_\lambda$ is **not** monotone decreasing, even though by (3.5) it never exceeds $H_\lambda(0)$.

*Proof.* At $\lambda=0$ the solution $x_0$ is the periodic orbit of Section 2 starting at $x_0(0)=A$, $p_0(0)=0$. Let $T_0$ be its period and $T_{1/2}=T_0/2$. By Proposition 2.1 and the symmetry of the orbit, $\dot x_0(t)<0$ on $(0,T_{1/2})$, $\dot x_0(T_{1/2})=0$, and at the turning point (where $\dot x_0=0$, hence $\gamma_0=1$) $\ddot x_0(T_{1/2})=-\omega^2 x_0(T_{1/2})=\omega^2A>0$ because $x_0(T_{1/2})=-A<0$.

Choose $\eta>0$ so small that $\dot x_0(T_{1/2}\pm\eta)$ have the signs $\mp$ and that $\ddot x_0>0$ in a neighbourhood of $T_{1/2}$. By the continuous-dependence lemma A.2, solutions depend continuously on $\lambda$ in $C^0$ on every compact time interval on which they remain in a compact subset of $\{|v|<c\}$; this applies on $[0,2T_{1/2}]$ for all sufficiently small $\lambda$. Also $\ddot x_\lambda(0)=-\omega^2A<0$, so $\dot x_\lambda<0$ just after $0$. On the compact middle interval $[\eta,T_{1/2}-\eta]$ where $-\dot x_0\ge c_1>0$, smallness of $\lambda$ gives $\dot x_\lambda\le-c_1/2<0$. At $T_{1/2}\pm\eta$ the signs persist; hence the first zero $t_*(\lambda)$ of $\dot x_\lambda$ lies in $(T_{1/2}-\eta,T_{1/2}+\eta)$ and $\dot x_\lambda<0$ on $(0,t_*(\lambda))$. At that zero $v=0$, so (using the first-order form (A.1) below) $\ddot x_\lambda(t_*)=(1-\dot x^2/c^2)^{3/2}\big[-\omega^2x_\lambda-\lambda {}^{C}D^\alpha x_\lambda/m\big]$. By continuous dependence, $x_\lambda(t_*)\to-A<0$ and ${}^{C}D^\alpha x_\lambda(t_*)$ stays bounded; for $\lambda$ small the bracket is $>0$. Hence $\ddot x_\lambda(t_*)>0$, proving 1 and 2.

For 3, note that
$${}^{C}D_{0+}^{\alpha}x_\lambda(t_*)
=\frac1{\Gamma(1-\alpha)}\int_0^{t_*}(t_*-s)^{-\alpha}\dot x_\lambda(s)\,ds<0, \tag{3.8}$$
because $\dot x_\lambda(s)<0$ on $(0,t_*)$ and the kernel is positive. Since $s\mapsto I_{0+}^{1-\alpha}\dot x_\lambda(s)$ is continuous at $t_*$ (indeed $\dot x_\lambda$ is continuous and the kernel is integrable), there is $\delta_1>0$ such that ${}^{C}D_{0+}^{\alpha}x_\lambda(t)<0$ for $|t-t_*|<\delta_1$. From $\ddot x_\lambda(t_*)>0$ and continuity there is $\delta_2>0$ with $\dot x_\lambda(t)>0$ for $t\in(t_*,t_*+\delta_2)$. Thus for $t\in(t_*+\!0,t_*+\min(\delta_1,\delta_2))$ the product $-\lambda\dot x_\lambda\,{}^{C}D^\alpha x_\lambda$ is strictly positive, which is (3.7). $\square$

**Remark 3.5.** At $t=0$ the Caputo derivative satisfies ${}^{C}D_{0+}^{\alpha}x(0)=0$ for $C^1$ data with bounded derivative, so the initial instantaneous power is zero; after $t=0$ the velocity is negative and so is the Caputo derivative (memory of negative velocity), hence the power is negative until the minimum of $H$. The rebound (3.7) occurs after the turning point, when velocity has become positive while the memory integral is still negative. This phenomenon is invisible to the integrated inequality (3.5).

An explicit numerical instance (Appendix C) is $m=c=\omega=1$, $A=1.2$ (maximal unperturbed speed $0.814c$), $\alpha=\tfrac12$, $\lambda=0.02$: the computed energy falls from $1.72$ to $1.67244$ at the turning point and then rises to $1.67698$ before decreasing again, always staying below $1.72$.

---

### 3.4 Riemann--Liouville damping: singular initial force and immediate anti-dissipation

**Theorem 3.6 (RL initial-data defect).** Fix $0<\alpha<1$, $m,\omega,c>0$, $\lambda>0$ and initial data
$$x(0)=x_0>0,\qquad \dot x(0)=0.$$
Then the solution of $(\mathrm M_{RL})$ exists on some interval $[0,T]$ and satisfies, as $t\downarrow0$,
$$\dot x(t)=-\frac{\lambda x_0}{m\Gamma(2-\alpha)}\,t^{1-\alpha}\big(1+o(1)\big), \tag{3.9}$$
$${}^{RL}D_{0+}^{\alpha}x(t)=\frac{x_0}{\Gamma(1-\alpha)}t^{-\alpha}\big(1+o(1)\big)>0. \tag{3.10}$$
Consequently
$$\frac{dH}{dt}(t)=-\lambda\dot x(t)\,{}^{RL}D_{0+}^{\alpha}x(t)
=\frac{\lambda^2x_0^2}{m\,\Gamma(1-\alpha)\Gamma(2-\alpha)}\,t^{1-2\alpha}\big(1+o(1)\big)>0, \tag{3.11}$$
for all sufficiently small $t>0$, and $H(t)>H(0)$ on a nonempty interval $(0,\delta)$.

*Proof.* By (1.1), $(\mathrm M_{RL})$ is the Caputo-type equation with the additional forcing
$-\lambda x_0 t^{-\alpha}/\Gamma(1-\alpha)$, which is integrable on $[0,T]$ because $\alpha<1$. Lemma A.1 gives a unique local solution with $x\in C^1$, $\dot x\in C$, and $x(t)=x_0+o(1)$.

Set $a=\lambda/m$. From the integral form (A.1) with $\dot x(0)=0$,
$$\dot x(t)=\int_0^t\Big(1-\frac{\dot x(s)^2}{c^2}\Big)^{3/2}
\Big[-\omega^2x(s)-a\,I_{0+}^{1-\alpha}\dot x(s)-a\,\frac{x_0s^{-\alpha}}{\Gamma(1-\alpha)}\Big]ds. \tag{3.12}$$
Since $\dot x$ is continuous and vanishes at $0$, $I_{0+}^{1-\alpha}\dot x(s)=o(s^{1-\alpha})$ and its integral over $[0,t]$ is $o(t^{2-\alpha})$. Also $\int_0^t\omega^2x(s)ds=O(t)$, whereas
$$\int_0^t\frac{s^{-\alpha}}{\Gamma(1-\alpha)}\,ds
=\frac{t^{1-\alpha}}{\Gamma(1-\alpha)(1-\alpha)}
=\frac{t^{1-\alpha}}{\Gamma(2-\alpha)}.$$
Since $1-\alpha<1<2-\alpha$, the $s^{-\alpha}$ term dominates both $O(t)$ and $o(t^{2-\alpha})$; this gives (3.9). Next, $\dot x(s)=O(s^{1-\alpha})$ implies
$${}^{C}D_{0+}^{\alpha}x(t)=I_{0+}^{1-\alpha}\dot x(t)
=O\!\Big(\int_0^t(t-s)^{-\alpha}s^{1-\alpha}ds\Big)
=O(t^{2-2\alpha})=o(t^{-\alpha}) \quad(t\downarrow0),$$
because $2-2\alpha+\alpha=2-\alpha>0$. Combining this with (1.1) gives (3.10). Substituting (3.9) and (3.10) into (3.2) gives (3.11). $\square$

**Remark 3.7.** The sign in (3.11) is crucial: $\dot x<0$ while ${}^{RL}D^\alpha x>0$, so the RL force does positive work on the particle. The effect is driven entirely by the boundary term $x_0t^{-\alpha}/\Gamma(1-\alpha)$ in (1.1), i.e. by the RL convention that a nonzero initial displacement has a pre-history $x(t)=x_0$, $t<0$. It disappears if $x_0=0$; in that case the leading term is the regular Caputo one. Numerically, for $m=c=\omega=1$, $x_0=1.2$, $\alpha=\tfrac12$, $\lambda/m=0.1$, one finds $H(0.01)-H(0)=1.25\times10^{-4}>0$ and a maximum increase $2.73\times10^{-2}$ over $[0,2]$ (Appendix C).

---

### 3.5 Local damping is strictly dissipative

**Proposition 3.8.** For $(\mathrm M_{loc})$ with $\mu>0$ and any nontrivial solution with $|v_0|<c$,
$$H(t)=H(0)-\mu\int_0^t\dot x(s)^2\,ds \tag{3.13}$$
is strictly decreasing; moreover $H$ is bounded below by $mc^2$, so $v\in L^2(0,\infty)$ and the total energy loss is $\mu\|\dot x\|_{L^2(0,\infty)}^2\le H(0)-mc^2$.

*Proof.* (3.13) is Proposition 3.1(iii). Strict decrease was proved there. The bound follows from $H\ge mc^2$. $\square$

Thus the three damping prescriptions have sharply different energy behaviour:

| model | pointwise $dH/dt$ | cumulative work | short-time behaviour |
|---|---|---|---|
| local $-\mu\dot x$ | $-\mu\dot x^2\le0$ | always $\le0$, strictly | regular |
| Caputo $-\lambda{}^{C}D^\alpha x$ | sign-indefinite; positive after turning points | always $\ge0$ (work form), $H(T)\le H(0)$ | ${}^{C}D^\alpha x(0)=0$; smooth |
| RL $-\lambda{}^{RL}D^\alpha x$ | $-\lambda\dot x\,{}^{RL}D^\alpha x$ | not sign-definite | singular $t^{-\alpha}$; $H(t)>H(0)$ for small $t$ if $x_0>0$ |

---
## 4. Linearised dynamics, stability and algebraic tails

Linearising (2.1) with Caputo damping about the equilibrium $x=p=0$ (small velocities, $p=m\dot x+O(\dot x^3/c^2)$) gives
$$(\mathrm L)\qquad \ddot x+a\,{}^{C}D_{0+}^{\alpha}x+\omega^2x=0,\qquad a=\frac{\lambda}{m}>0,\quad 0<\alpha<1. \tag{4.1}$$
This is the equation governing the small-amplitude limit; the rigorous $O(\sigma^2)$ convergence of the nonlinear relativistic Caputo oscillator to $(\mathrm L)$ is Proposition 5.1.

**Theorem 4.1 (stability and exact algebraic tails).** Let $x$ be the solution of $(\mathrm L)$ with $x(0)=x_0$, $\dot x(0)=v_0$.

(a) It is given for $\Re s>0$ by
$$\widehat x(s)=\frac{(s+a s^{\alpha-1})x_0+v_0}{s^2+a s^\alpha+\omega^2}. \tag{4.2}$$

(b) The function $D(s)=s^2+a s^\alpha+\omega^2$ has no zeros in the closed right half-plane $\Re s\ge0$ on the principal branch $|\arg s|<\pi$.

(c) $x\in C^2[0,\infty)$ and $\lim_{t\to\infty}x(t)=0$.

(d) As $t\to\infty$,
$$x(t)=\frac{a x_0}{\omega^2}\frac{t^{-\alpha}}{\Gamma(1-\alpha)}+O\!\big(t^{-2\alpha}\big)
\qquad(x_0\ne0), \tag{4.3}$$
and if $x_0=0$,
$$x(t)=-\frac{a v_0}{\omega^4}\frac{t^{-\alpha-1}}{\Gamma(-\alpha)}+O\!\big(t^{-2\alpha-1}\big)
\qquad(v_0\ne0). \tag{4.4}$$
In particular the decay is algebraic, never exponential (unless $x_0=v_0=0$).

*Proof.* (a) Existence and uniqueness of a global $C^2$ solution follow from the Volterra equation of Lemma A.1 after dividing by $m$, or directly from the linear Volterra system for $(x,\dot x)$; the Laplace transform is justified because $x,\dot x,\ddot x$ are bounded on compact intervals and the fractional integral is locally integrable. Applying (1.2) to $\ddot x+a\,{}^{C}D_{0+}^{\alpha}x+\omega^2x=0$ gives
$(s^2+a s^\alpha+\omega^2)\widehat x-sx_0-v_0-a s^{\alpha-1}x_0=0$, which is (4.2).

(b) Write $s=re^{i\theta}$ with $r>0$, $|\theta|\le\pi/2$. If $0<\theta\le\pi/2$, then $\sin 2\theta>0$ and $\sin(\alpha\theta)>0$ (for $\theta=\pi/2$, $\sin2\theta=0$ but $\sin(\pi\alpha/2)>0$), so
$$\Im D(s)=r^2\sin2\theta+a r^\alpha\sin(\alpha\theta)>0.$$
If $-\pi/2\le\theta<0$, the same two sines are negative and $\Im D(s)<0$. If $\theta=0$, $D(r)=r^2+ar^\alpha+\omega^2>0$. Finally $D(0)=\omega^2\ne0$. Hence $D(s)\ne0$.

(c) The inverse Laplace integral along $\Re s=\kappa>0$ with (b) and $D(s)\sim s^2$ as $|s|\to\infty$ gives a $C^2$ solution on $(0,\infty)$; the initial values follow from $\widehat x(s)\sim x_0/s+v_0/s^2$ as $|s|\to\infty$. Since $\widehat x$ is analytic in $\Re s\ge0$ apart from the branch point at $0$, and since $D$ has no zeros there, the Hankel-contour deformation used in (d) below gives an algebraic bound on $x(t)$ and hence $x(t)\to0$.

(d) Near $s=0$,
$$\frac{1}{D(s)}=\frac1{\omega^2}\left[1-\frac{a s^\alpha+s^2}{\omega^2}
+\Big(\frac{a s^\alpha+s^2}{\omega^2}\Big)^2-\cdots\right].$$
Thus
$$\widehat x(s)=\frac{a x_0}{\omega^2}s^{\alpha-1}
+\frac{v_0}{\omega^2}+\frac{x_0}{\omega^2}s
-\frac{a v_0}{\omega^4}s^\alpha
-\frac{a^2x_0}{\omega^4}s^{2\alpha-1}+\cdots, \tag{4.5}$$
where the omitted terms have noninteger exponents strictly larger than $2\alpha-1$ (the term $s^{2\alpha-1}$ is analytic when $\alpha=\tfrac12$, in which case the next nonanalytic exponent is $3\alpha-1=\tfrac12$). The Laplace asymptotic lemma B.1, applied to (4.2) after deforming the Bromwich contour to a Hankel contour around the negative axis, yields
$$\mathcal L^{-1}\{s^{\beta}\}(t)=\frac{t^{-\beta-1}}{\Gamma(-\beta)}\qquad(t>0,\ \beta\notin\mathbb Z_{\ge0}). \tag{4.6}$$
Nonnegative integer powers of $s$ correspond to distributions supported at $t=0$ and do not contribute to the large-$t$ power expansion; poles of the analytic continuation in $\Re s<0$ contribute exponentially decaying residues. Applying (4.6) to the leading noninteger term of (4.5) gives (4.3); when $x_0=0$ the leading term is $-a v_0 s^\alpha/\omega^4$ and gives (4.4). The stated error orders follow from the next noninteger exponents in the geometric expansion. $\square$

**Remark 4.2 (identifiability signature).** The tail exponents in (4.3)--(4.4) are $\alpha$ (from initial displacement) and $\alpha+1$ (from initial velocity). They are in principle measurable and distinguish Caputo memory from local damping, whose linearised solutions decay exponentially. This is a structural signature, not a claim of practical identifiability from finite noisy data; see Section 7.

---

### 4.1 Order limits

**Proposition 4.3 (order limits).** Let $T>0$ and $x\in C^1[0,T]$ with $v=\dot x$ continuous (for the Caputo limits one may also assume $x\in C^2$).

(i) As $\alpha\uparrow1$,
$${}^{C}D_{0+}^{\alpha}x(t)\longrightarrow v(t),\qquad {}^{RL}D_{0+}^{\alpha}x(t)\longrightarrow v(t)$$
for every $t\in(0,T]$.

(ii) As $\alpha\downarrow0$,
$${}^{C}D_{0+}^{\alpha}x(t)\longrightarrow x(t)-x(0),\qquad
{}^{RL}D_{0+}^{\alpha}x(t)\longrightarrow x(t)$$
for every $t\in(0,T]$.

*Proof.* Write $\beta=1-\alpha$. For (i), $\beta\downarrow0$ and
$$I_{0+}^{\beta}v(t)=\frac{1}{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}v(s)\,ds
=v(t)\frac{t^{\beta}}{\Gamma(\beta+1)}
+\frac{1}{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}\big(v(s)-v(t)\big)\,ds.$$
The first term tends to $v(t)$ since $t^\beta\to1$ and $\Gamma(\beta+1)\to1$. In the second, split at $t-\delta$: on $[t-\delta,t]$ the integrand is bounded by $\varepsilon(t-s)^{\beta-1}/\Gamma(\beta)$ whose integral is $\varepsilon\delta^\beta/\Gamma(\beta+1)\le C\varepsilon$ uniformly for small $\beta$; on $[0,t-\delta]$ the kernel integral tends to zero because $\int_0^{t-\delta}(t-s)^{\beta-1}ds/\Gamma(\beta)=[t^\beta-\delta^\beta]/\Gamma(\beta+1)\to0$. Hence the second term tends to $0$. Using (1.1), ${}^{RL}D^\alpha x={}^{C}D^\alpha x+x(0)t^{-\alpha}/\Gamma(1-\alpha)$; as $\alpha\uparrow1$, $\Gamma(1-\alpha)\to\infty$ so the boundary term tends to $0$. This proves (i).

For (ii), $\beta\uparrow1$; $I_{0+}^{\beta}v\to I_{0+}^{1}v=\int_0^t v=x(t)-x(0)$ by dominated convergence since $v\in C[0,T]$ (or standard $L^1$ approximation). Then (1.1) gives
${}^{RL}D^\alpha x\to x(t)-x(0)+x(0)t^0/\Gamma(1)=x(t)$. $\square$

**Remark 4.4.** At the endpoint $\alpha=1$ the Caputo and RL equations reduce to local damping and have exponentially decaying solutions, whereas for every $\alpha<1$ the linearised tail is algebraic (Theorem 4.1) and the nonlinear turning-point rebound of Theorem 3.4 persists for some (possibly $\alpha$-dependent) small $\lambda$. The limit $\alpha\uparrow1$ is therefore singular for pointwise monotonicity: in (3.8), ${}^{C}D_{0+}^{\alpha}x(t_*)\to\dot x(t_*)=0$ as $\alpha\uparrow1$, so the interval of positive power shrinks. At $\alpha=0$, the formal Caputo term becomes $\lambda(x-x_0)$, i.e. a conservative restoring shift; the energy of the original mechanical oscillator decreases because energy is transferred to the extra spring, not dissipated.

---

## 5. Small-amplitude (nonrelativistic) limit with fractional memory

Let $\sigma>0$ be a small amplitude parameter and impose initial data
$$x_\sigma(0)=\sigma X_0,\qquad \dot x_\sigma(0)=\sigma V_0$$
for fixed $(X_0,V_0)$ with $|V_0|<c$. Rescale $x_\sigma=\sigma X_\sigma$. Then the Caputo equation $(\mathrm M_C)$ becomes
$$\ddot X_\sigma\Big(1-\frac{\sigma^2\dot X_\sigma^2}{c^2}\Big)^{-3/2}+\omega^2X_\sigma+a\,{}^{C}D_{0+}^{\alpha}X_\sigma=0, \tag{5.1}$$
or equivalently
$$\ddot X_\sigma+\omega^2X_\sigma+a\,{}^{C}D_{0+}^{\alpha}X_\sigma=G_\sigma(t),\qquad
G_\sigma(t):=\ddot X_\sigma(t)\left[1-\Big(1-\frac{\sigma^2\dot X_\sigma(t)^2}{c^2}\Big)^{-3/2}\right]. \tag{5.2}$$

**Proposition 5.1 (rigorous nonrelativistic limit).** Fix $T>0$, $0<\alpha<1$, $m,\omega,a,c>0$ and initial data $(X_0,V_0)$. Let $X$ be the solution of the linear fractional oscillator $(\mathrm L)$ with $X(0)=X_0$, $\dot X(0)=V_0$. Then there exists $\sigma_0>0$ such that for all $0<\sigma<\sigma_0$, the solution $X_\sigma$ of (5.1) exists on $[0,T]$ and
$$\max_{t\in[0,T]}\big(|X_\sigma(t)-X(t)|+|\dot X_\sigma(t)-\dot X(t)|\big)\le C_T\,\sigma^2, \tag{5.3}$$
where $C_T$ depends only on $(T,\alpha,\omega,a,c,X_0,V_0)$ and is independent of $\sigma$. Thus the relativistic Caputo oscillator converges to the nonrelativistic fractional oscillator at rate $O(\sigma^2)$.

*Proof.* We give the estimate; the Volterra facts used are Lemma A.1 and the linear resolvent estimate Lemma A.3.

First, a bootstrap bound uniform in small $\sigma$. Let $M(T)=\max_{0\le t\le T}(|X_\sigma(t)|+|\dot X_\sigma(t)|)$. On any interval where $\sigma|\dot X_\sigma|\le c/2$, the factor in (5.1) is bounded above by $2^{3/2}$, so using $\ddot X_\sigma=(1-\sigma^2\dot X_\sigma^2/c^2)^{-3/2}[-\omega^2X_\sigma-a\,{}^{C}D^\alpha X_\sigma]$ and integrating twice, for $t\le T$ (with $T$ momentarily small)
$$M(t)\le |X_0|+|V_0|+C_1\int_0^t\left(|X_\sigma(s)|+\int_0^s(s-r)^{-\alpha}|\dot X_\sigma(r)|\,dr\right)ds.$$
The double integral is bounded by $M(t)t^{2-\alpha}/\Gamma(3-\alpha)$, and $\int_0^t|X_\sigma(s)|ds\le tM(t)$. Hence
$$M(t)\le |X_0|+|V_0|+C_1\big(T+T^{2-\alpha}\big)M(t).$$
For $T$ so small that $C_1(T+T^{2-\alpha})\le\tfrac12$ we get $M(t)\le 2(|X_0|+|V_0|)$. Thus for $\sigma$ small enough that $2\sigma(|X_0|+|V_0|)\le c/2$, the bootstrap assumption holds and the bound is uniform on $[0,T]$; patching finitely many subintervals gives a uniform bound on any fixed $[0,T]$.

Next, by (5.1), $|\ddot X_\sigma(t)|\le C$ uniformly on $[0,T]$ for $\sigma\le\sigma_0$. Since
$$\Big|1-\Big(1-\frac{\sigma^2\dot X_\sigma^2}{c^2}\Big)^{-3/2}\Big|
\le C'\sigma^2\dot X_\sigma^2\le C''\sigma^2$$
for $\sigma$ small, we have $\|G_\sigma\|_{C[0,T]}\le C_3\sigma^2$. Subtracting (5.2) for $X$ (with $G=0$) from (5.2) for $X_\sigma$ shows that the difference $X_\sigma-X$ solves the linear equation $(\mathrm L)$ with zero initial data and forcing $G_\sigma$; by Lemma A.3 its $C^1[0,T]$ norm is bounded by $C_T\|G_\sigma\|_{C[0,T]}\le C_T C_3\sigma^2$. This is (5.3). $\square$

**Remark 5.2.** In the opposite, ultrarelativistic limit, Proposition 2.5 shows that the undamped orbit becomes a triangular wave of constant speed $c$; the proper-time period shrinks as in (2.14). Adding Caputo damping, the turning-point theorem 3.4 persists at every finite energy, while the ultrarelativistic oscillation spends a vanishing fraction of the period near turning points in rescaled laboratory time; a uniform-in-energy analysis of the damped triangular limit is left open (Section 7).

---
## 6. What is differentiated, and which preferred structures appear

The results isolate three distinct sources of frame/coordinate dependence in a fractional relativistic oscillator.

1. **The potential selects a preferred inertial frame.** By Proposition 1.1, no nonconstant static harmonic potential is boost invariant. The laboratory time $t$ in $(\mathrm M_C)$--$(\mathrm M_{loc})$ is the time of the potential's rest frame, not a Lorentz scalar. Only the undamped proper-time formulation of Section 2 is manifestly expressed through the invariant scalar $\tau$; even there the potential is a function of the frame-dependent coordinate $x$.

2. **Caputo and RL derivatives select a time origin.** Both ${}^{C}D_{0+}^{\alpha}$ and ${}^{RL}D_{0+}^{\alpha}$ depend on $t=0$. They are not invariant under time translations; under $t\mapsto t-t_1$ the base point moves and the value of the derivative changes. This is why the Caputo energy balance is an identity with a memory work term rather than conservation, and why the RL convention introduces the singular initial boundary term (1.1). In a periodic steady state one would instead have to use a translation-invariant periodic (Weyl) derivative; that is a different initial-value problem and is not treated here.

3. **The choice of differentiated variable matters.** The main models differentiate displacement $x$, giving ${}^{C}D^\alpha x=I^{1-\alpha}\dot x$ and the positive work form (3.3). Differentiating velocity, ${}^{C}D^\alpha\dot x$, or choosing an order $\alpha>1$, produces different initial data, different signs of the instantaneous power, and different tails. At $\alpha\downarrow0$, ${}^{C}D^\alpha x\to x(t)-x(0)$ is a restoring shift, not damping (Proposition 4.3).

The exact proper-time solution (2.6) and laboratory period (2.9)--(2.10) show that genuinely relativistic finite-amplitude effects (frequency redshift, speed saturation and triangular limit) are cleanly separated from the fractional-memory effects analysed in Section 3--5.

---

## 7. Open problems

The following questions are left open by this report; none is used as a premise in the proofs above.

1. **Sharp Caputo rebound threshold and global dynamics.** Theorem 3.4 gives a small-$\lambda$ threshold $\lambda_0(\alpha,m,\omega,c,A)$ but not its sharp value or monotonicity in $\alpha$. For which $\lambda$ does the nonlinear Caputo oscillator converge to $(0,0)$ as $t\to\infty$? Does the cumulative work identity plus compactness imply $H(t)\to mc^2$ for all solutions, and what is the nonlinear decay rate (linear tail (4.3) plus relativistic corrections)?

2. **Global RL dynamics.** Theorem 3.6 only describes $t\downarrow0$. Does the RL oscillator exist globally for all $\lambda>0$, can its energy grow unboundedly before decaying, and does it have a finite-time singularity or a different long-time tail? The RL boundary term changes sign with $x_0$; the case $x_0=0, v_0\ne0$ has no singular term and reduces to Caputo initially.

3. **Orders $\alpha\in(1,2)$ and fractional inertia.** The present work treats $0<\alpha<1$ damping of displacement. Orders $1<\alpha<2$ require a second initial condition (or compatibility conditions), may produce inertial/ghost modes, and change the number of turning points and the sign of the instantaneous power. A complete classification for $0<\alpha<2$ is open.

4. **Proper-time fractional memory.** Replacing coordinate-time Caputo/RL operators by a proper-time Caputo operator in the oscillator equation gives a different model with a Lorentz-scalar clock but a frame-dependent potential. Its existence, energy identity (with the non-symmetric factor $\dot x=d x/dt$ versus $dx/d\tau$), and relation to the coordinate-time model are not established here.

5. **Nonharmonic and driven relativistic oscillators.** For a general potential $V(x)$, the classical period is no longer given by complete elliptic integrals; the turning-point rebound proof uses only the existence of a monotone first leg and should extend locally, but global stability, resonance, and fractional-order dependence for nonlinear/driven potentials are open.

6. **Ultrarelativistic damped limit.** Proposition 2.5 proves the triangular-wave limit without damping. A uniform-in-energy analysis of the damped Caputo/RL equations, including the interaction of the turning layers with memory, is open.

7. **Identifiability.** The algebraic tail exponents in (4.3)--(4.4) provide an exact structural signature of the fractional order. Whether $\alpha$ can be identified from a finite window of a noisy relativistic trajectory, and exact non-identifiability constructions against local relativistic damping or amplitude-dependent period shifts, remain to be worked out. The finite-amplitude relativistic period $T(\varepsilon)$ already depends on energy; fitting it simultaneously with a fractional damping law will create parameter degeneracies.

8. **General memory kernels.** The positive work form (3.3) uses the Riesz kernel $|t-s|^{-\alpha}$. For general positive Sonine kernels $k(t-s)$ the cumulative work is positive if and only if the Fourier transform of the symmetric kernel is nonnegative (Bochner); a sharp characterization in the relativistic oscillator class is open.

---

## Appendix A. Volterra well-posedness, dependence and resolvent estimates

### A.1 Local well-posedness

Write (3.12) and its Caputo counterpart uniformly. Let $a=\lambda/m\ge0$, $\Phi(v)=(1-v^2/c^2)^{3/2}$ for $|v|<c$, and let $h\in L^1(0,T_0)$ be continuous on $(0,T_0)$; $h=0$ for $(\mathrm M_C)$, $h(t)=x_0t^{-\alpha}/\Gamma(1-\alpha)$ for $(\mathrm M_{RL})$.

**Lemma A.1.** Let $|v_0|<c$. Then there exists $T_*>0$ such that the integral system
$$x(t)=x_0+\int_0^t v(s)\,ds,\qquad
v(t)=v_0+\int_0^t\Phi(v(s))\Big[-\omega^2x(s)-a\,(I_{0+}^{1-\alpha}v)(s)-a\,h(s)\Big]ds \tag{A.1}$$
has a unique solution $(x,v)$ with $x\in C^1[0,T_*]$, $v\in C[0,T_*]$, $|v(t)|<c$. If $h=0$, then $v\in C^1[0,T_*]$ and $x\in C^2[0,T_*]$. If $h(t)=x_0t^{-\alpha}/\Gamma(1-\alpha)$, then $v\in AC[0,T_*]$ and $v(t)=v_0+O(t^{1-\alpha})$ as $t\downarrow0$.

*Proof.* Choose $b$ with $|v_0|<b<c$ and let $\rho=(b-|v_0|)/2$. On
$B=\{v\in C[0,T]:\|v-v_0\|_\infty\le\rho\}$ define $\mathcal T$ by the right-hand side of (A.1) with $x(t)=x_0+\int_0^t v$. On $B$, $|v|\le b$ and $|\Phi(v)|\le1$; also $|\Phi(v)-\Phi(w)|\le L_b|v-w|$ for $v,w\in[-b,b]$. Let $M_b$ bound the bracket for $v\in B$ on $[0,T]$:
$|B_v(s)|\le \omega^2(|x_0|+Tb)+a b s^{1-\alpha}/\Gamma(2-\alpha)+a|h(s)|$. The bound is integrable because $h\in L^1$. For $v,w\in B$,
$$\|\mathcal T(v)-\mathcal T(w)\|_\infty\le
\Big[L_b\!\int_0^T\!|B_v(s)|ds+\omega^2\frac{T^2}{2}
+\frac{a\,T^{2-\alpha}}{\Gamma(3-\alpha)}\Big]\|v-w\|_\infty, \tag{A.2}$$
where we used $\int_0^t|I_{0+}^{1-\alpha}(v-w)(s)|ds\le\|v-w\|_\infty t^{2-\alpha}/\Gamma(3-\alpha)$ and $|x_v-x_w|(s)\le s\|v-w\|_\infty$. The bracket tends to $0$ as $T\downarrow0$, so $\mathcal T$ is a contraction on $B$ for small $T$. Also $|\mathcal T(v)(t)-v_0|\le \int_0^t(M_b+a|h(s)|)\,ds\le\rho/2$ for small $T$, so $\mathcal T(B)\subset B$. Banach's theorem gives a unique fixed point.

If $h=0$, the bracket is continuous in $s$ (with $I_{0+}^{1-\alpha}v(s)\to0$ at $s=0$), so $v\in C^1$ and $x\in C^2$. If $h(t)=x_0t^{-\alpha}/\Gamma(1-\alpha)$, then the bracket is in $L^1(0,T)$, so $v$ is an indefinite integral of an $L^1$ function, hence absolutely continuous; its leading term is $-a x_0 t^{1-\alpha}/\Gamma(2-\alpha)=O(t^{1-\alpha})$. $\square$

### A.2 Continuous dependence on parameters

**Lemma A.2.** Fix an interval $[0,T]$. Suppose a family of solutions $(x_\theta,v_\theta)$ of (A.1) corresponding to parameters $\theta=(a,x_0,v_0)$ and a family of forcings $h_\theta$ stays in a fixed compact set
$$|v_\theta(t)|\le b<c,\qquad |x_\theta(t)|\le K,\qquad \|h_\theta\|_{L^1(0,T)}\le H_0.$$
Then $\theta\mapsto(v_\theta,x_\theta)$ is continuous in $C[0,T]\times C[0,T]$. In particular the Caputo solution of $(\mathrm M_C)$ depends continuously on $\lambda$ on every interval on which it stays in such a compact set.

*Proof.* Let $w=v_1-v_2$, $X=x_1-x_2$, $\Omega(t)=\max_{0\le s\le t}|w(s)|$. The difference of the integral equations gives, with $B_1$ the bracket of solution 1 and $\Delta a=a_1-a_2$,
$$\Omega(t)\le\int_0^t\Big[C_b\Omega(s)+\omega^2|X(s)|+a_1(I_{0+}^{1-\alpha}|w|)(s)+|\Delta a|\,|B_2(s)|\Big]ds.$$
Here $C_b$ is a Lipschitz constant times a bound for $B_1$, $|X(s)|\le s\Omega(s)$, and $(I_{0+}^{1-\alpha}|w|)(s)\le\Omega(s)s^{1-\alpha}/\Gamma(2-\alpha)$. Therefore, for $0<t\le T$,
$$\Omega(t)\le\delta_0(t)+C_1\int_0^t\Omega(s)ds+\frac{a_1T^{2-\alpha}}{\Gamma(3-\alpha)}\Omega(t),$$
where $\delta_0(t)=|\Delta a|\int_0^t|B_2(s)|ds+$ (initial-data difference terms) vanishes as the parameter difference tends to $0$. On a fixed interval, the coefficient of $\Omega(t)$ may exceed $1$; divide the interval into finitely many subintervals of length $\tau$ with $a_1\tau^{2-\alpha}/\Gamma(3-\alpha)\le\tfrac12$ and use Gronwall successively on each subinterval, including the known history in $\delta_0$. Iterating finitely many times gives continuity on $[0,T]$. $\square$

### A.3 Linear resolvent bound

**Lemma A.3.** Let $G\in C[0,T]$, $a,\omega>0$, $0<\alpha<1$, and let $X\in C^2[0,T]$ solve
$$\ddot X+\omega^2X+a\,{}^{C}D_{0+}^{\alpha}X=G,\qquad X(0)=X_0,\quad \dot X(0)=V_0. \tag{A.3}$$
Then
$$\|X\|_{C[0,T]}+\|\dot X\|_{C[0,T]}\le C_T\big(|X_0|+|V_0|+\|G\|_{C[0,T]}\big), \tag{A.4}$$
where $C_T$ depends only on $T,\alpha,\omega,a$.

*Proof.* Integrating (A.3) once and using $I^1 I^{1-\alpha}=I^{2-\alpha}$ gives
$$\dot X(t)=V_0-\omega^2\int_0^tX(s)\,ds-\frac{a}{\Gamma(2-\alpha)}\int_0^t(t-s)^{1-\alpha}\dot X(s)\,ds+\int_0^tG(s)\,ds, \tag{A.5}$$
and $X(t)=X_0+\int_0^t\dot X$. Let $M(t)=\max_{0\le s\le t}(|X(s)|+|\dot X(s)|)$ and $M_0=|X_0|+|V_0|+\|G\|_{C[0,T]}$. From (A.5), for $0\le t\le\tau$,
$$M(t)\le M_0(1+\tau)+C_1\tau M(t)+C_2\tau^{2-\alpha}M(t)+C_3\int_0^tM(s)\,ds.$$
Choose $\tau>0$ small so $C_1\tau+C_2\tau^{2-\alpha}\le\tfrac12$; then
$M(t)\le2M_0(1+\tau)+2C_3\int_0^tM(s)ds$, and Gronwall gives $M(\tau)\le C(\tau)M_0$. Applying the same argument on successive subintervals of length $\tau$ (the right-hand sides now include known terms from the previous subinterval, bounded by $M$ there) and iterating finitely many times gives (A.4) with $C_T=(C(\tau))^{\lceil T/\tau\rceil}$ times a factor for the patching. $\square$

---

## Appendix B. Laplace asymptotic lemma

**Lemma B.1.** Let $F(s)$ be analytic in $\mathbb C\setminus(-\infty,0]$, continuous on $\Re s\ge0$ except for a possible branch point at $s=0$, satisfy $F(s)=O(|s|^{-1})$ uniformly as $|s|\to\infty$ in $\Re s\le0$ with finitely many poles in $\Re s<0$, and suppose that near $s=0$ it has an expansion in powers $s^{\beta_k}$ with $\beta_k>-1$ along the cut disk:
$$F(s)=\sum_{k=0}^{N} c_k s^{\beta_k}+O(|s|^{\beta_{N+1}}),\qquad \beta_0<\beta_1<\cdots.$$
If $f$ is the inverse Laplace transform of $F$ (with $f(t)=0$ for $t<0$), then as $t\to\infty$
$$f(t)=\sum_{k:\, \beta_k\notin\mathbb Z_{\ge0}} c_k\,\frac{t^{-\beta_k-1}}{\Gamma(-\beta_k)}
+O\big(t^{-\beta_{N+1}-1}\big)+O(e^{-ct}) \tag{B.1}$$
for some $c>0$, where terms with $\beta_k\in\mathbb Z_{\ge0}$ do not contribute to the long-time algebraic expansion.

*Proof.* Use the Bromwich formula and deform the contour to a Hankel contour $\mathcal H$ around the negative real axis together with small circles around the poles in $\Re s<0$. The poles contribute exponentially decaying residues. On the two sides of the cut write $s=-r\pm i0=r e^{\pm i\pi}$ ($r>0$). For a single term $s^\beta$, the discontinuity is $r^\beta(e^{i\pi\beta}-e^{-i\pi\beta})=2i\sin(\pi\beta)r^\beta$, and therefore (with the orientation of $\mathcal H$)
$$\mathcal L^{-1}\{s^\beta\}(t)
=\frac{1}{2\pi i}\int_{\mathcal H}e^{st}s^\beta ds
=-\frac{1}{2\pi i}\int_0^\infty e^{-rt}r^\beta\big(e^{i\pi\beta}-e^{-i\pi\beta}\big)dr
=\frac{\Gamma(\beta+1)\sin(\pi\beta)}{\pi}\,t^{-\beta-1}.$$
By the reflection formula $\Gamma(\beta+1)\Gamma(-\beta)=-\pi/\sin(\pi\beta)$ this equals $t^{-\beta-1}/\Gamma(-\beta)$, which is (4.6). For $\beta\in\mathbb Z_{\ge0}$, $\sin(\pi\beta)=0$ and the cut discontinuity vanishes (the term is entire/analytic at $0$). Summing the finite expansion and estimating the remainder by an integrable bound on $r^{\beta_{N+1}}e^{-rt}$ gives (B.1). $\square$

---

## Appendix C. Verification scripts and saved outputs

All scripts are in `.ultramath/smy3daw2a/m2/scripts/`; saved outputs are in the sibling `outputs/`. Run `bash scripts/run_all.sh` from the member directory to regenerate them. They use Python 3.12 with `sympy 1.14.0`, `mpmath 1.3.0`, `numpy 2.5.3`, `scipy 1.18.1`, `numba`.

1. **`scripts/verify_symbolic.py`** (output `outputs/verify_symbolic.txt`) checks symbolically:
   - the positive derivative identity (2.13),
   - the RL/Caputo decomposition (1.1) on a quadratic test function,
   - the canonical velocity identity $\partial_p\sqrt{m^2c^4+p^2c^2}=v$ at $p=m\gamma v$,
   - the proper-time first integral (2.8),
   - positivity of $\mathcal W_T[v]$ for the sign-changing test function $v(t)=t-\tfrac32t^2$, giving $\mathcal W_T=\alpha/[2(\alpha-6)(\alpha-4)\Gamma(3-\alpha)]>0$ for $0<\alpha<1$, and for $v=t(1-t)$.

2. **`scripts/verify_elliptic.py`** (output `outputs/verify_elliptic.txt`) checks with 40-digit arithmetic:
   - equality of the integral formula (2.9) and elliptic formula (2.10) for $\varepsilon=10^{-4},\dots,10^4$ (differences $\lesssim10^{-38}$),
   - strict positivity of $T'(\varepsilon)$ at sample points,
   - the limits $2\pi/\omega$ and $4\sqrt{2\varepsilon}/\omega$,
   - the proper-time Jacobi solution (2.6): the ODE residual is $\lesssim10^{-18}$, and the laboratory period obtained by integrating $dt/d\tau=Q(u)$ equals (2.9)--(2.10) to $10^{-15}$.

3. **`scripts/verify_energy.py`** (output `outputs/verify_energy.txt`) integrates the fractional equations with a product-integration implicit Euler scheme (`fractional_solver.py`):
   - Caputo, parameters $m=c=\omega=1$, $x_0=1.2$, $v_0=0$, $\alpha=0.5$, $a=0.02$ (so $H(0)=1.72$, $\varepsilon=0.72$, and the maximal speed on the unperturbed orbit is $\sqrt{Q(0)^2-1}/Q(0)=\sqrt{1.72^2-1}/1.72\approx0.814c$): $E(0)=1.72$, the first turning point occurs near $t=3.874$ with $E\approx1.67244$, the energy then rises to a local maximum $E\approx1.67698$ at $t\approx5.12$ (a rise of $4.53\times10^{-3}$), while the maximum of $E$ over the whole trajectory is $E(0)$ to numerical accuracy, consistent with (3.5). The integrand $-a v\,{}^{C}D^\alpha x$ is positive on $3110$ grid points after the turning point.
   - RL, $a=0.1$, $h=2\times10^{-4}$: $E(0.01)-E(0)=1.25\times10^{-4}>0$ and the maximum increase over $[0,2]$ is $2.73\times10^{-2}$ at $t\approx1.01$, confirming Theorem 3.6. At small $t$ the quantity $(-a v\,\mathcal D_{RL}^\alpha x)/t^{1-2\alpha}$ approaches the predicted coefficient $a^2x_0^2/[\Gamma(1-\alpha)\Gamma(2-\alpha)]=9.17\times10^{-3}$.
   - local damping $a=0.05$: $\max dH/dt=-0.0$ (to roundoff) and the monotone decrease is reproduced; the discrete work $\mu\int v^2$ agrees with $H(0)-H(T)$ to about $3\%$ at the chosen first-order step size.

4. **`scripts/verify_linear_stability.py`** (output `outputs/verify_linear_stability.txt`) checks:
   - winding number zero of $D(s)=s^2+0.3s^\alpha+1$ around a large right half-disk for $\alpha=0.2,0.5,0.8$ (consistent with Theorem 4.1(b)),
   - the ratios of the numerical inverse Laplace transforms at $t=10^3,10^4$ to the tail formulas (4.3)--(4.4) (ratios approach $1$),
   - the order limits of Proposition 4.3 on $x(t)=1+t+\tfrac12t^2$ at $t=1$.

The numerical fractional solver is a verification tool only; all theorems in the report are proved analytically.
