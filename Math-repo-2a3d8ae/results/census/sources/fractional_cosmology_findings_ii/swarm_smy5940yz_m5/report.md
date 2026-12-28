# Global causal horizons of the exact Caputo–FLRW dust model: unique event-horizon maximum, sharp particle–apparent threshold, and entropy-law obstructions

**Member:** m5 (swarm `smy5940yz`)  
**Direction:** d6, event/particle horizons and horizon thermodynamics of the exact fractional FLRW dust background.  
**Status:** complete, self-contained theorem with proof and deterministic symbolic/numerical verification in `verify.py`; saved output in `verify_output.txt`. No literature-priority claim is made.

---

## 0. Result at a glance

Work on the exact gauge-fixed Caputo–FLRW dust model of `results/fractional_general_relativity_findings.tex`, Theorem 6. Thus $\alpha\in(1/2,1)$, $Q>0$, and on $0<t<T$,
$$
q(t)=Q\,\Phi_\alpha(t/T),\qquad
a(t)=q(t)^{2/3}=Q^{2/3}\Phi_\alpha(t/T)^{2/3},\qquad
H(t)=\frac{\dot a}{a}=\frac{2\dot q}{3q},
\tag{0.1}
$$
where
$$
\Phi_\alpha(x)
=(2\alpha-1)\int_0^x (x-u)^{\alpha-1}(1-u)^{\alpha-1}\,du
=\frac{2\alpha-1}{\alpha}\,x^\alpha\,{}_2F_1(1,1-\alpha;\alpha+1;x).
\tag{0.2}
$$
The archived background has $q(0)=0$, $q(T)=Q$, $q>0$ and $\dot q>0$ on $(0,T)$, and $\dot q(t)\to+\infty$, $H(t)\to+\infty$ as $t\uparrow T$ while $a(T)=Q^{2/3}<\infty$.

Define the physical particle and future event horizon radii by
$$
R_P(t):=a(t)\int_0^t\frac{ds}{a(s)},\qquad
R_E(t):=a(t)\int_t^T\frac{ds}{a(s)},\qquad 0<t<T,
\tag{0.3}
$$
with comoving radii $r_P:=R_P/a$, $r_E:=R_E/a$, and let
$$
R_A(t):=\frac1{H(t)},\qquad
A(t):=\frac{q(t)\ddot q(t)}{\dot q(t)^2},\qquad
I_0(\alpha):=\int_0^1\Phi_\alpha(u)^{-2/3}\,du .
\tag{0.4}
$$

The new facts proved below are:

1. **Exact reduction and finiteness.** For every $\alpha\in(1/2,1)$, $I_0(\alpha)\in(1,\infty)$, $Q$ cancels from both horizon radii, and with $x=t/T$,
   $$
   \boxed{\;
   R_P(t)=T\,\Phi_\alpha(x)^{2/3}\int_0^x\Phi_\alpha(u)^{-2/3}\,du,\qquad
   R_E(t)=T\,\Phi_\alpha(x)^{2/3}\int_x^1\Phi_\alpha(u)^{-2/3}\,du.
   \;}
   \tag{0.5}
   $$
   Hence
   $$
   R_P(t)+R_E(t)=\Phi_\alpha(x)^{2/3}R_P(T),\qquad R_P(T)=T I_0(\alpha)\in(T,\infty),
   \tag{0.6}
   $$
   $$
   R_P(T)-R_P(t)=R_E(t)+R_P(T)\bigl(1-\Phi_\alpha(x)^{2/3}\bigr),
   \tag{0.7}
   $$
   and
   $$
   R_P(0+)=R_E(0+)=R_E(T-)=0,\qquad R_P(T-)=T I_0(\alpha).
   \tag{0.8}
   $$
   The derivative identities are
   $$
   \dot R_P=1+H R_P>0,\qquad \dot R_E=H R_E-1.
   \tag{0.9}
   $$
   Endpoint asymptotics are, with $c_\alpha:=(2\alpha-1)/\alpha$ and the archived $K_\alpha<0$,
   $$
   R_P(t)=\frac{t}{1-2\alpha/3}\bigl[1+O(t/T)\bigr]
   =\frac{3t}{3-2\alpha}\bigl[1+O(t/T)\bigr],
   \tag{0.10}
   $$
   $$
   R_E(t)=T I_0(\alpha)\,c_\alpha^{2/3}x^{2\alpha/3}
   \bigl[1+O\!\left(x^{1-2\alpha/3}\right)\bigr]
   \qquad(x\downarrow0),
   \tag{0.11}
   $$
   $$
   R_E(t)=T-t+O\!\left((T-t)^{2\alpha}\right)
   \qquad(t\uparrow T),
   \tag{0.12}
   $$
   $$
   R_P(T)-R_P(t)
   =\frac{2}{3}I_0(\alpha)(-K_\alpha)\,T\left(1-\frac tT\right)^{2\alpha-1}
   \bigl(1+o(1)\bigr)
   \qquad(t\uparrow T).
   \tag{0.13}
   $$

2. **Unique event-horizon maximum and unique event–apparent crossing.** Put $z(t):=H(t)R_E(t)$. Then $z\to+\infty$ as $t\downarrow0$ and $z\to0$ as $t\uparrow T$. Using the archived strict monotonicity of $A$, there is a unique $t_E\in(0,T)$ with $z(t_E)=1$; moreover $t_E<t_{\rm ph}$, where $t_{\rm ph}$ is the unique solution of $A(t_{\rm ph})=1$. Thus
   $$
   \boxed{\;
   \dot R_E>0\ \text{on }(0,t_E),\qquad
   \dot R_E=0\ \text{at }t_E,\qquad
   \dot R_E<0\ \text{on }(t_E,T).
   \;}
   \tag{0.14}
   $$
   Therefore $R_E$ has a unique global maximum, attained at $t_E$, and
   $$
   R_E(t_E)=R_A(t_E),\qquad R_E(t)\ne R_A(t)
   \quad(t\ne t_E).
   \tag{0.15}
   $$
   In particular, the event and apparent horizons cross exactly once.

3. **Unique event–particle horizon crossing.** There is exactly one $t_M\in(0,T)$ such that $R_E(t_M)=R_P(t_M)$. Moreover
   $$
   R_E>R_P\ \text{on }(0,t_M),\qquad R_E<R_P\ \text{on }(t_M,T),
   \tag{0.16}
   $$
   and every zero of $D:=R_E-R_P$ satisfies
   $$
   \dot D(t_M)=-2.
   \tag{0.17}
   $$

4. **Sharp particle–apparent horizon crossover at $\alpha=3/4$.** Let $s:=H R_P$. Then
   $$
   s(0+)=\frac{2\alpha}{3-2\alpha},\qquad s(T-)=+\infty,\qquad
   \dot s=y\left[\left(A-\frac13\right)s+\frac23\right],
   \quad y:=\frac{\dot q}{q}>0.
   \tag{0.18}
   $$
   At any crossing $R_P=R_A$ (i.e. $s=1$), one has $\dot s=y(A+1/3)$. Consequently:
   - if $\alpha>3/4$, then $R_P(t)>R_A(t)$ for every $t\in(0,T)$;
   - if $\alpha=3/4$, then $R_P(t)>R_A(t)$ for every $t\in(0,T)$ (the endpoint expansion is $s=1+\frac{16}{63}x+O(x^2)>1$);
   - if $1/2<\alpha<3/4$, then there is a unique $t_{PA}\in(0,T)$ with $R_P=R_A$; it satisfies $t_{PA}>t_*$, where $A(t_*)=-1/3$ is the unique root, and $R_P<R_A$ before $t_{PA}$, $R_P>R_A$ after.

5. **Area and generalized entropy laws.**
   With Bekenstein–Hawking area entropies $S_X^{(A)}:={\pi R_X^2}/{G}$ and comoving matter entropy $S_X^{(m)}:=\frac{4\pi}{3}\sigma_0 r_X^3$ inside the horizon ball ($\sigma_0\ge0$, entropy density $\sigma(t)=\sigma_0/a^3$):
   - for the particle horizon, $S_P^{(A)}$ is strictly increasing and $S_P^{(m)}$ is nondecreasing (strictly increasing when $\sigma_0>0$) on $(0,T)$;
   - for the event horizon, $S_E^{(A)}$ is strictly unimodal (increasing on $(0,t_E)$, decreasing on $(t_E,T)$), while $S_E^{(m)}$ is nonincreasing (strictly decreasing when $\sigma_0>0$). Hence on the entire interval $(t_E,T)$,
     $$
     \boxed{\;
     \frac{d}{dt}\bigl(S_E^{(A)}+S_E^{(m)}\bigr)<0
     \quad\text{on }(t_E,T)\ \text{for every }\sigma_0\ge0.
     \;}
     \tag{0.19}
     $$
     In particular no generalized second law $\dot S_E^{\rm tot}\ge0$ can hold on $(0,T)$, regardless of the dust entropy normalization.

---

## 1. Scope, conventions, and archived inputs

### 1.1 Scope

This report studies only the **global causal horizons** (particle and future event) of the fixed exact Caputo–FLRW dust profile of Theorem 6, plus their Bekenstein–Hawking area entropies and the entropy of comoving dust inside them. It does **not**:

- re-derive the archived profile, its endpoint singularity, the apparent-horizon first-law defect, or the monotonicity of $A$;
- modify the gravitational action or propose a physically viable cosmology;
- define a local Hawking temperature or local first law for the event horizon: in this finite-lifetime, nonstationary FRW geometry the event horizon is teleological and is not a Killing horizon, so no Killing-normalized surface gravity is available. All thermodynamic statements below concern the invariant horizon radii and the stated entropy functionals;
- treat scalar/tensor perturbations, lensing, inflation, PBHs, or Wheeler–DeWitt extensions.

### 1.2 Archived inputs

We use exactly the following archived facts, and do not re-prove them.

1. **Theorem 6 of `results/fractional_general_relativity_findings.tex`**, equations (2.28)–(2.38):
   - the unique profile (0.1)–(0.2), $\Phi_\alpha\in C^\infty(0,1)$, $\Phi_\alpha(0+)=0$, $\Phi_\alpha(1)=1$, $\Phi_\alpha$ strictly increasing;
   - the small-$x$ expansion
     $$
     \Phi_\alpha(x)=c_\alpha x^\alpha(1+O(x)),\qquad c_\alpha=\frac{2\alpha-1}{\alpha};
     \tag{1.1}
     $$
   - the endpoint expansion, with $\varepsilon:=1-x$ and $p:=2\alpha-1\in(0,1)$,
     $$
     \Phi_\alpha(x)=1+K_\alpha\,\varepsilon^{p}+O(\varepsilon),
     \qquad
     K_\alpha=\frac{(2\alpha-1)\Gamma(\alpha)\Gamma(1-2\alpha)}{\Gamma(1-\alpha)}<0;
     \tag{1.2}
     $$
   - $H(t)=(2\dot q)/(3q)\to+\infty$ as $t\uparrow T$, while $a(T)=Q^{2/3}<\infty$.

2. **Archived apparent-horizon report `results/fractional_cosmology_findings/swarm_smy57uud3_m5/report.md`**:
   - Lemma 3.1 and Theorem 3.3: for $\alpha\in(1/2,1)$,
     $$
     A(t)=\frac{q\ddot q}{\dot q^{2}}\ \text{is strictly increasing on }(0,T),
     \tag{1.3}
     $$
     with
     $$
     \lim_{t\downarrow0}A(t)=\frac{\alpha-1}{\alpha},\qquad
     \lim_{t\uparrow T}A(t)=+\infty.
     \tag{1.4}
     $$
     Hence $A=1$ has a unique solution $t_{\rm ph}\in(0,T)$; when $\alpha<3/4$, $A=-1/3$ has a unique solution $t_*\in(0,T)$;
   - the apparent-horizon definition $R_A=1/H$ and its limitation statement that event and particle horizons were not treated there.

3. Standard flat-FLRW definitions (0.3) of physical particle/event horizon radii and the Bekenstein–Hawking area expression $\pi R^2/G$. These are definitions of the quantities studied, not new dynamical laws.

Everything in Section 2 and Theorem 1 beyond these inputs is proved here.

---

## 2. Proof of the main theorem

### 2.1 Finiteness, exact reduction, and asymptotics

Write $x=t/T\in(0,1)$.

**Integrability of $\Phi_\alpha^{-2/3}$.** By (1.1),
$$
\Phi_\alpha(x)^{-2/3}\sim c_\alpha^{-2/3}x^{-2\alpha/3}\qquad(x\downarrow0).
\tag{2.1}
$$
Since $0<\alpha<1$, we have $2\alpha/3<1$, so this is integrable at $0$. At $x=1$, $\Phi_\alpha\to1$, so the integrand is bounded. Therefore $I_0(\alpha)\in(0,\infty)$. On the other hand $\Phi_\alpha$ is strictly increasing with $\Phi_\alpha(0)=0$ and $\Phi_\alpha(1)=1$, so $0<\Phi_\alpha(x)<1$ on $(0,1)$, hence $\Phi_\alpha^{-2/3}>1$ there and
$$
I_0(\alpha)=\int_0^1\Phi_\alpha^{-2/3}\,du>1.
\tag{2.2}
$$
In particular $R_P(T)=TI_0>T>0$.

**Cancellation of $Q$ and formulas (0.5).** Since
$$
a(t)=Q^{2/3}\Phi_\alpha(x)^{2/3},\qquad \frac{dt}{a(t)}
=\frac{T}{Q^{2/3}}\frac{dx}{\Phi_\alpha(x)^{2/3}},
\tag{2.3}
$$
the factor $Q^{2/3}$ cancels in the product $a(t)\int ds/a(s)$, giving
$$
R_P(t)=T\Phi_\alpha(x)^{2/3}\int_0^x\Phi_\alpha(u)^{-2/3}\,du,
\tag{2.4}
$$
and similarly $R_E(t)=T\Phi_\alpha(x)^{2/3}\int_x^1\Phi_\alpha(u)^{-2/3}\,du$. Their sum gives (0.6), and subtracting $R_P(T)$ gives (0.7).

The endpoint limits (0.8) follow directly: as $x\downarrow0$, $\Phi^{2/3}\to0$ while the integrals are bounded (the first integral tends to $0$ and the second to $I_0$); as $x\uparrow1$, the first integral tends to $I_0$ and $\Phi^{2/3}\to1$, while the second tends to $0$ and $\Phi^{2/3}\to1$ because $\Phi^{-2/3}$ is integrable at $1$.

**Derivative identities.** Differentiating (0.3) gives the Leibniz identities
$$
\dot R_P=\dot a\int_0^t\frac{ds}{a(s)}+a(t)\frac1{a(t)}
=H R_P+1,
\tag{2.5}
$$
and
$$
\dot R_E=\dot a\int_t^T\frac{ds}{a(s)}-a(t)\frac1{a(t)}
=H R_E-1.
\tag{2.6}
$$
Because $H>0$ and $R_P>0$, the first implies $\dot R_P>1>0$, so $R_P$ is strictly increasing.

**Small-time asymptotics (0.10)–(0.11).** From (1.1), writing $\Phi=c_\alpha x^\alpha(1+d_1x+O(x^2))$ with $d_1=(1-\alpha)/(\alpha+1)$,
$$
\int_0^x\Phi^{-2/3}\,du
=c_\alpha^{-2/3}\frac{x^{1-2\alpha/3}}{1-2\alpha/3}\bigl(1+O(x)\bigr).
\tag{2.7}
$$
Multiplying by $\Phi^{2/3}=c_\alpha^{2/3}x^{2\alpha/3}(1+O(x))$ gives (0.10). For $R_E$,
$$
\int_x^1\Phi^{-2/3}\,du=I_0(\alpha)-\int_0^x\Phi^{-2/3}\,du
=I_0(\alpha)\bigl[1+O(x^{1-2\alpha/3})\bigr],
\tag{2.8}
$$
because $1-2\alpha/3>0$. Multiplication by $\Phi^{2/3}=c_\alpha^{2/3}x^{2\alpha/3}(1+O(x))$ gives (0.11) (the error $O(x)$ is absorbed into $O(x^{1-2\alpha/3})$ since $1-2\alpha/3<1$).

**Endpoint asymptotics at $T$.** Put $\varepsilon=1-x$. From (1.2), with $K_\alpha<0$ and $p=2\alpha-1$,
$$
\Phi_\alpha(x)^{-2/3}=1+\frac23(-K_\alpha)\varepsilon^p+O(\varepsilon).
\tag{2.9}
$$
Integrating from $x$ to $1$ (i.e. in $v=1-u$ from $0$ to $\varepsilon$),
$$
\int_x^1\Phi_\alpha^{-2/3}\,du
=\varepsilon+\frac23(-K_\alpha)\frac{\varepsilon^{p+1}}{p+1}+O(\varepsilon^2).
\tag{2.10}
$$
Also
$$
\Phi_\alpha(x)^{2/3}=1+\frac23K_\alpha\varepsilon^p+O(\varepsilon).
\tag{2.11}
$$
Multiplying (2.10) and (2.11), the leading terms are
$$
R_E(t)/T
=\varepsilon-\frac23(-K_\alpha)\frac{p}{p+1}\varepsilon^{p+1}+O(\varepsilon^2).
\tag{2.12}
$$
Since $p+1=2\alpha\in(1,2)$ and hence $\varepsilon^{2\alpha}$ dominates $\varepsilon^2$, this is (0.12). For the particle horizon, use (0.7):
$$
R_P(T)-R_P(t)
=R_P(T)\bigl(1-\Phi_\alpha^{2/3}\bigr)+R_E(t).
\tag{2.13}
$$
The first term is $\frac23T I_0(\alpha)(-K_\alpha)\varepsilon^p(1+o(1))$ with $p=2\alpha-1<1$, while $R_E(t)=O(\varepsilon)$ is smaller because $\varepsilon=o(\varepsilon^p)$; this yields (0.13). $\square$

---

### 2.2 The unique event-horizon maximum and event–apparent crossing

Set
$$
y(t):=\frac{\dot q}{q}>0,\qquad H=\frac23y,\qquad
z(t):=H(t)R_E(t).
\tag{2.14}
$$
Since $R_E>0$ and $H>0$ on $(0,T)$, $z>0$. From (2.6),
$$
\dot R_E=z-1.
\tag{2.15}
$$
We need the ODE for $z$. First, from $A=q\tilde q/\dot q^2$ (where $\tilde q=\ddot q$),
$$
\dot y=\frac{\tilde q}{q}-\left(\frac{\dot q}{q}\right)^2
=\frac{A\dot q^2}{q^2}-y^2=(A-1)y^2.
\tag{2.16}
$$
Therefore $\dot H=\frac23\dot y=\frac23(A-1)y^2$, and
$$
\dot z=\dot H\,R_E+H\dot R_E
=\frac{\dot H}{H}z+H(z-1)
=y\left[\left(A-\frac13\right)z-\frac23\right].
\tag{2.17}
$$
In particular, whenever $z=1$,
$$
\dot z\big|_{z=1}=y(A-1).
\tag{2.18}
$$

**Endpoint limits of $z$.**
As $t\downarrow0$, (0.11) and $\Phi'\sim c_\alpha\alpha x^{\alpha-1}$ give
$$
z=\frac23\Phi'\Phi^{-1/3}\int_x^1\Phi^{-2/3}\,du
\sim \frac23 c_\alpha^{2/3}\alpha I_0(\alpha)\,
x^{2\alpha/3-1}\longrightarrow+\infty,
\tag{2.19}
$$
because $2\alpha/3-1<0$.

As $t\uparrow T$, the archived derivative estimate (2.37) gives
$\Phi'(x)=-K_\alpha p\,\varepsilon^{p-1}+O(1)$ with $-K_\alpha p>0$. Moreover,
for $u\in[x,1]$ monotonicity yields $\Phi(u)\ge\Phi(x)$, so
$$
\int_x^1\Phi(u)^{-2/3}\,du
\le \varepsilon\,\Phi(x)^{-2/3}=O(\varepsilon).
\tag{2.20}
$$
Since $\Phi^{-1/3}=O(1)$ near $1$,
$$
0<z(t)=O(\varepsilon^{p-1}\varepsilon)=O(\varepsilon^p)\longrightarrow0.
\tag{2.21}
$$

**Uniqueness of $z=1$.** By (1.3)–(1.4), $A$ is strictly increasing from $(\alpha-1)/\alpha$ to $+\infty$; let $t_{\rm ph}$ be the unique point with $A(t_{\rm ph})=1$.

First, $z(t_{\rm ph})<1$. Indeed, if $z(t_{\rm ph})\ge1$, then on the set where $t\ge t_{\rm ph}$ and $z\ge1$ we have $A\ge1$ and
$$
\left(A-\frac13\right)z-\frac23
\ge \left(A-\frac13\right)-\frac23=A-1\ge0,
\tag{2.22}
$$
so by (2.17), $z$ cannot decrease through the barrier $z=1$. More precisely, if it ever returned to $1$ at some $t>t_{\rm ph}$, then there $A>1$ and $\dot z=y(A-1)>0$, so it would cross upward and thereafter remain $\ge1$; this contradicts (2.21). Hence $z(t_{\rm ph})<1$.

Since $z\to+\infty$ at $0$ and $z(t_{\rm ph})<1$, there is a crossing of $z=1$ in $(0,t_{\rm ph})$. Let $t_E$ be the first such crossing. At any crossing with $t<t_{\rm ph}$ we have $A(t)<1$, hence by (2.18) $\dot z(t)<0$, so the crossing is strictly downward. It cannot cross upward again before $t_{\rm ph}$, because at any zero in $(0,t_{\rm ph})$ the derivative is negative. Thus $z<1$ on $(t_E,t_{\rm ph}]$. After $t_{\rm ph}$, if $z$ ever reached $1$ from below, at the first such contact $A>1$, so (2.18) would give $\dot z>0$; then the barrier argument above (2.22) would force $z\ge1$ forever, contradicting (2.21). Therefore
$$
z>1\ \text{on }(0,t_E),\qquad z=1\ \text{at }t_E,\qquad
z<1\ \text{on }(t_E,T).
\tag{2.23}
$$
Together with (2.15), this proves (0.14).

Because $R_E>0$, $R_E(0+)=R_E(T-)=0$, and $R_E$ increases strictly before $t_E$ and decreases strictly after $t_E$, its unique global maximum is at $t_E$. At that point $z=H R_E=1$, i.e.
$$
R_E(t_E)=\frac1{H(t_E)}=R_A(t_E),
\tag{2.24}
$$
and (2.23) says this equality occurs nowhere else. $\square$

---

### 2.3 Unique event–particle horizon crossing

Define $D(t):=R_E(t)-R_P(t)$ on $(0,T)$. From (2.5)–(2.6),
$$
\dot D=(H R_E-1)-(H R_P+1)=H D-2.
\tag{2.25}
$$
In particular, at any zero $D(t_0)=0$,
$$
\dot D(t_0)=-2.
\tag{2.26}
$$

Near $t=0$, by (0.10)–(0.11),
$$
\frac{R_E(t)}{R_P(t)}
\sim
\frac{I_0(\alpha)c_\alpha^{2/3}x^{2\alpha/3}}
{x/(1-2\alpha/3)}
\longrightarrow+\infty
\qquad(x\downarrow0),
\tag{2.27}
$$
because $2\alpha/3-1<0$. Hence $D>0$ for all sufficiently small $t>0$. As $t\uparrow T$,
$$
D(t)\longrightarrow 0-R_P(T)=-TI_0(\alpha)<0,
\tag{2.28}
$$
so at least one zero exists.

Suppose there were more than one. Starting from $D>0$ near $0$, a first zero $t_1$ has $\dot D(t_1)=-2$, so $D$ becomes negative just after $t_1$. At the first later zero $t_2$, $D$ would approach $0$ from below, which requires $\dot D(t_2)\ge0$, contradicting (2.26). Therefore there is exactly one zero $t_M$, and $D>0$ before it and $D<0$ after it. This proves (0.16)–(0.17). $\square$

---

### 2.4 Sharp particle–apparent crossover at $\alpha=3/4$

Let
$$
s(t):=H(t)R_P(t).
\tag{2.29}
$$
Using $\dot R_P=1+H R_P=1+s$ and (2.16),
$$
\dot s=\dot H R_P+H\dot R_P
=\frac23(A-1)y^2 R_P+\frac23y(1+s).
\tag{2.30}
$$
Since $s=\frac23yR_P$, we have $y^2R_P=\frac32 y s$, and therefore
$$
\dot s=y\left[\left(A-\frac13\right)s+\frac23\right].
\tag{2.31}
$$
At a crossing $R_P=R_A=1/H$ one has $s=1$, and hence
$$
\dot s\big|_{s=1}=y\left(A+\frac13\right).
\tag{2.32}
$$

The endpoint limits are
$$
s(0+)=\lim_{t\downarrow0}\frac{2\alpha}{3t}\cdot
\frac{3t}{3-2\alpha}
=\frac{2\alpha}{3-2\alpha},
\tag{2.33}
$$
using $H(t)=2\alpha/(3t)+O(1/T)$ from the archive and (0.10), while as $t\uparrow T$, $H\to+\infty$ and $R_P\to T I_0>0$, so $s\to+\infty$.

Now split according to $\alpha$ relative to $3/4$.

- **Case $\alpha>3/4$.** Then $s(0+)=2\alpha/(3-2\alpha)>1$, and by (1.4),
  $$
  A(t)>A(0+)=\frac{\alpha-1}{\alpha}>-\frac13\quad\text{on }(0,T).
  $$
  Thus at any hypothetical crossing $s=1$, (2.32) gives $\dot s>0$. A first return to $s=1$ from above would require $\dot s\le0$, impossible. Hence $s>1$ on $(0,T)$, i.e. $H R_P>1$ and $R_P>R_A$.

- **Case $\alpha=3/4$.** Here $s(0+)=1$ and $A(t)>-1/3$ for $t>0$ (since $A$ is strictly increasing from $-1/3$). To determine the side from which $s$ approaches $1$ at $0$, use the hypergeometric series
  $$
  \Phi_\alpha(x)=c_\alpha x^\alpha\bigl(1+d_1x+O(x^2)\bigr),
  \qquad d_1=\frac{1-\alpha}{\alpha+1}.
  \tag{2.34}
  $$
  Expanding $s=\frac23\Phi'\Phi^{-1/3}\int_0^x\Phi^{-2/3}\,du$, using
  $$
  \Phi'=c_\alpha x^{\alpha-1}\!\left[\alpha+d_1(\alpha+1)x+O(x^2)\right],
  \quad
  \Phi^{-1/3}=c_\alpha^{-1/3}x^{-\alpha/3}\!\left[1-\frac{d_1}{3}x+O(x^2)\right],
  $$
  and
  $$
  \int_0^x\Phi^{-2/3}\,du
  =c_\alpha^{-2/3}x^{1-2\alpha/3}
  \left[\frac{1}{1-2\alpha/3}
  -\frac{(2/3)d_1}{2-2\alpha/3}x+O(x^2)\right],
  $$
  gives
  $$
  s(t)=\frac{2\alpha}{3-2\alpha}\bigl[1+C(\alpha)x+O(x^2)\bigr],
  \qquad
  C(\alpha)=\frac{3(1-\alpha)}{\alpha(\alpha+1)(3-\alpha)}.
  \tag{2.35}
  $$
  At $\alpha=3/4$, $2\alpha/(3-2\alpha)=1$ and
  $C(3/4)=16/63>0$, so
  $$
  s(t)=1+\frac{16}{63}x+O(x^2)>1
  \tag{2.36}
  $$
  for all sufficiently small $x>0$. Since at every interior zero $s=1$ one has $\dot s=y(A+1/3)>0$, $s$ cannot cross downward through $1$; together with (2.36) this yields $s>1$ throughout $(0,T)$, hence $R_P>R_A$.

- **Case $1/2<\alpha<3/4$.** Now $s(0+)=2\alpha/(3-2\alpha)<1$ and $s(T-)=+\infty$, so at least one crossing $s=1$ exists. Let $t_{PA}$ be the first crossing from below. At such a crossing, continuity gives $\dot s(t_{PA})\ge0$, so (2.32) implies $A(t_{PA})+1/3\ge0$. Since $A$ is strictly increasing and $A(0+)< -1/3<+\infty$, there is a unique $t_*$ with $A(t_*)=-1/3$, and the inequality implies $t_{PA}\ge t_*$. Equality is impossible: if $A(t_{PA})=-1/3$ and $s(t_{PA})=1$, then $\dot s(t_{PA})=0$, and differentiating (2.31) gives
$$
\ddot s=\dot y\left[\left(A-\frac13\right)s+\frac23\right]
+y\left[\dot A s+\left(A-\frac13\right)\dot s\right]
=y(t_{PA})\dot A(t_{PA})>0,
\tag{2.32a}
$$
because $y>0$ and $\dot A>0$. Thus $s$ would have a strict local minimum equal to $1$ at $t_{PA}$, contradicting $s(t)<1$ immediately before the first crossing. Hence $t_{PA}>t_*$. For every $t>t_{PA}$, strict increase of $A$ gives $A(t)>-1/3$; hence at any later hypothetical crossing $s=1$ one has $\dot s>0$, ruling out a downward crossing. Thus $s<1$ before $t_{PA}$ and $s>1$ after it, so $R_P<R_A$ before and $R_P>R_A$ after. $\square$

This proves (0.18) and all cases stated in part 4 of the theorem.

---

### 2.5 Horizon entropy laws

Recall $r_P=R_P/a$ and $r_E=R_E/a$. From (0.3),
$$
\dot r_P=\frac1a>0,\qquad \dot r_E=-\frac1a<0
\qquad\text{on }(0,T).
\tag{2.37}
$$

Assume a comoving dust entropy density $\sigma(t)=\sigma_0/a(t)^3$ with constant $\sigma_0\ge0$. The physical volume of the ball of comoving radius $r$ is $\frac{4\pi}{3}(a r)^3$, so the dust entropy inside a horizon ball is
$$
S_X^{(m)}(t)=\sigma(t)\,\frac{4\pi}{3}(a r_X)^3
=\frac{4\pi}{3}\sigma_0 r_X^3.
\tag{2.38}
$$
Also define the area entropy
$$
S_X^{(A)}(t)=\frac{\pi R_X(t)^2}{G}.
\tag{2.39}
$$

**Particle horizon.** Since $\dot R_P=1+H R_P>0$, $R_P>0$, and $\dot r_P>0$,
$$
\frac{d}{dt}S_P^{(A)}
=\frac{2\pi}{G}R_P\dot R_P>0,\qquad
\frac{d}{dt}S_P^{(m)}
=4\pi\sigma_0 r_P^2\dot r_P\ge0,
\tag{2.40}
$$
strict for $\sigma_0>0$. Thus the particle-horizon area entropy strictly increases and the dust entropy is nondecreasing on all of $(0,T)$.

**Event horizon.** From (0.14), $R_E>0$ and $\dot R_E<0$ on $(t_E,T)$, so
$$
\frac{d}{dt}S_E^{(A)}
=\frac{2\pi}{G}R_E\dot R_E<0
\qquad(t_E<t<T).
\tag{2.41}
$$
Furthermore $\dot r_E=-1/a<0$, so
$$
\frac{d}{dt}S_E^{(m)}
=4\pi\sigma_0 r_E^2\dot r_E\le0
\qquad(t_E<t<T),
\tag{2.42}
$$
strict when $\sigma_0>0$. Therefore
$$
\frac{d}{dt}\left(S_E^{(A)}+S_E^{(m)}\right)
=\frac{2\pi}{G}R_E\dot R_E
+4\pi\sigma_0 r_E^2\dot r_E<0
\qquad(t_E<t<T)
\tag{2.43}
$$
for every $\sigma_0\ge0$ (the first term is strictly negative regardless of $\sigma_0$). Thus the generalized second law cannot hold. This proves (0.19). $\square$

---

## 3. Verification and deterministic checks

`verify.py` performs symbolic and numerical checks:

- SymPy checks the identities $\dot z|_{z=1}=y(A-1)$, $\dot s|_{s=1}=y(A+1/3)$, the threshold equation $2\alpha/(3-2\alpha)=1\iff\alpha=3/4$, and the coefficient $C(3/4)=16/63$.
- SciPy evaluates $\Phi_\alpha$ via its hypergeometric representation and computes $I_0(\alpha)$ after the singularity-removing substitution $u=xs^3$.
- Over eight orders $\alpha\in\{0.55,0.60,0.70,0.74,0.75,0.76,0.85,0.93\}$, the script verifies: positivity and monotonicity of $\Phi$; $I_0>1$; cancellation of $Q$; the partition identity (0.6); derivative identities (0.9); endpoint asymptotics and signs; uniqueness of the scans for $z=1$ and $D=0$; $t_E<t_{\rm ph}$ and $A(t_E)<1$; $\dot D(t_M)=-2$; the particle–apparent threshold behavior; and the entropy-derivative signs (0.40)–(0.43), including $\sigma_0\in\{0,0.1,1,5\}$.

The saved run is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 4. Relation to archived work, limitations, and open points

### 4.1 What is new relative to the archived reports

The archived apparent-horizon report (`smy57uud3/m5`) studied $R_A=1/H$, its surface gravity, unified first law, and apparent-horizon generalized entropy. It explicitly stated that event and particle horizons were not treated. The present report supplies:

- the exact event/particle horizon reduction (0.5) and the global partition identities;
- the full endpoint asymptotics of both causal horizons;
- the proof that the event horizon has a unique maximum exactly where it meets the apparent horizon, and that event and particle horizons cross exactly once;
- a sharp $\alpha=3/4$ threshold for the particle–apparent comparison;
- monotonicity/obstruction results for causal-horizon area and dust entropies.

### 4.2 Limitations

- **No event-horizon temperature or local first law.** The Caputo–FLRW spacetime is nonstationary and ends at finite $T$; the future event horizon is null and teleological, not a Killing horizon. No Killing-normalized surface gravity or local Hawking temperature exists. This report deliberately makes no temperature or local first-law claim for $R_E$. The entropy statements use the standard area functional and explicit comoving dust entropy. A formal first law with a prescribed effective temperature would require an additional non-canonical definition and is outside the scope.
- **No claim of physical viability.** The background itself fails the ordinary Friedmann constraint for $\alpha\ne1$ (archived). The theorems are exact geometric consequences of the archived profile.
- **Numerics are verification, not proof.** The proof is in Sections 2–3; the script checks identities and sign patterns at finite precision over a representative grid.

### 4.3 Explicit open directions not settled here

- A covariant dynamical-horizon/quasi-local surface-gravity prescription for teleological horizons in fractional FLRW and a corresponding first law (if one exists) remain outside this result.
- Whether any modified entropy functional (e.g. non-area or apparent-horizon-modified) restores a generalized second law for this exact profile is not addressed; the theorem only rules out the standard Bekenstein–Hawking area plus comoving dust entropy.
- Extension to nonzero spatial curvature or nonzero $\Lambda$ is not treated.
