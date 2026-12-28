# Apparent-horizon thermodynamics of the exact fractional Caputo–FLRW dust model: exact effective equation of state, monotone surface-gravity threshold, and first-law no-go

**Member:** m5 (swarm `smy57uud3`)  
**Direction:** d3, cosmic thermodynamics of fractional FLRW cosmology.  
**Status:** complete, self-contained theorem with full proof and deterministic symbolic/numerical verification in `verify.py`; saved output in `verify_output.txt`. No literature-priority claim is made, and no claim is made that fractional calculus replaces general relativity.

---

## 0. Result at a glance

Work in the exact gauge-fixed Caputo–FLRW dust model of the archived report `results/fractional_general_relativity_findings.tex`, Part IV, Theorem 6 (swarm `smy3iinmw`, member m6). For fractional order $\alpha\in(1/2,1)$ its scale factor is
$$
a_*(t)=q_*(t)^{2/3},\qquad q_*(t)=Q\,\Phi_\alpha(t/T),\qquad 0<t<T,
$$
with
$$
\Phi_\alpha(x)=(2\alpha-1)\int_0^x (x-u)^{\alpha-1}(1-u)^{\alpha-1}\,du
=\frac{2\alpha-1}{\alpha}\,x^\alpha\,{}_2F_1(1,1-\alpha;\alpha+1;x).
\tag{0.1}
$$
The archived report proves positivity, monotonicity, endpoint behaviour and the failure of the ordinary dust Friedmann constraint for $\alpha\ne1$; none of that is re-proved here.

For this metric define the apparent horizon and its geometric thermodynamics in the standard flat-FLRW way:
$$
R_A(t)=\frac1{H(t)},\qquad H=\frac{\dot a}{a}=\frac{2\dot q}{3q}>0,
\qquad
\kappa=-\frac1{R_A}\left(1-\frac{\dot R_A}{2}\right),
\tag{0.2}
$$
$$
T_{\rm AH}:=\frac{\kappa}{2\pi}\quad\text{(signed Hawking temperature)},\qquad
S_{\rm AH}:=\frac{A_{\rm AH}}{4G}=\frac{\pi R_A^2}{G},\qquad
V_{\rm AH}:=\frac{4\pi R_A^3}{3}.
\tag{0.3}
$$
The physical temperature is $|T_{\rm AH}|=| \kappa|/(2\pi)$. The signed convention is the one used in the unified first law of Akbar–Cai; it makes the general-relativistic identity exact. Define also
$$
A(t):=\frac{q\,\ddot q}{\dot q^{\,2}},\qquad
w_{\rm eff}(t):=-A(t).
\tag{0.4}
$$

The main new facts proved below are:

1. **Exact thermodynamics of the effective fluid and surface gravity.** On $(0,T)$,
   $$
   \rho_{\rm eff}=\frac{3H^2}{8\pi G}=\frac{\dot q^{\,2}}{6\pi G q^2},
   \qquad p_{\rm eff}=w_{\rm eff}\rho_{\rm eff},
   \tag{0.5}
   $$
   and
   $$
   \boxed{\ \kappa(t)=-\frac{\dot q}{6q}\bigl(3A(t)+1\bigr)
   =\frac{\dot q}{6q}\bigl(3w_{\rm eff}(t)-1\bigr).\ }
   \tag{0.6}
   $$
   The effective fluid satisfies the exact unified first law
   $$
   \frac{d}{dt}\bigl(\rho_{\rm eff}V_{\rm AH}\bigr)
   =T_{\rm AH}\frac{dS_{\rm AH}}{dt}
   +\frac{\rho_{\rm eff}-p_{\rm eff}}{2}\frac{dV_{\rm AH}}{dt}
   \tag{0.7}
   $$
   identically. The effective energy $\rho_{\rm eff}V_{\rm AH}$ equals the Misner–Sharp energy $R_A/(2G)$.

2. **Monotonicity and a sharp surface-gravity threshold at $\alpha=3/4$.** $A(t)$ is strictly increasing from
   $$
   \lim_{t\downarrow0}A(t)=\frac{\alpha-1}{\alpha}<0
   \qquad\text{to}\qquad
   \lim_{t\uparrow T}A(t)=+\infty.
   \tag{0.8}
   $$
   Hence $w_{\rm eff}=-A$ is strictly decreasing from $(1-\alpha)/\alpha\in(0,1)$ to $-\infty$. Consequently:
   - for $1/2<\alpha<3/4$, $\kappa$ has exactly one zero $t_\gamma\in(0,T)$; $\kappa>0$ on $(0,t_\gamma)$ and $\kappa<0$ on $(t_\gamma,T)$;
   - for $3/4\le\alpha<1$, $\kappa<0$ on all of $(0,T)$ (at $\alpha=3/4$, $\lim_{t\downarrow0}\kappa=-4/(21T)$);
   - $w_{\rm eff}$ crosses $w=1/3$ exactly at $t_\gamma$ when $\alpha<3/4$ and never when $\alpha\ge3/4$; it crosses $w=0$ and the phantom divide $w=-1$ exactly once for every $\alpha\in(1/2,1)$.
   The endpoint asymptotics are
   $$
   \kappa(t)=-\frac{4\alpha-3}{6t}+O(1)\quad(t\downarrow0),
   \qquad
   \kappa(t)=-\frac{1-\alpha}{T(1-t/T)}+o\!\left(\frac1{1-t/T}\right)\quad(t\uparrow T).
   \tag{0.9}
   $$

3. **First-law no-go for physical dust.** Let $\rho_m(t)=\rho_{m0}/a^3=\rho_{m0}/q^2$ with pressure $p_m=0$, and set
   $$
   E_m:=\rho_m V_{\rm AH},\qquad W_m:=\frac{\rho_m}{2}.
   \tag{0.10}
   $$
   Then the apparent-horizon first-law defect factorizes exactly:
   $$
   \boxed{\ 
   \dot E_m-T_{\rm AH}\dot S_{\rm AH}-W_m\dot V_{\rm AH}
   =\frac{3\bigl(3A+1\bigr)}{8G\,\dot q^{\,2}}
   \left[\dot q^{\,2}(1-A)-6\pi G\rho_{m0}\right].
   \ }
   \tag{0.11}
   $$
   Equivalently, with the required comoving density
   $$
   \rho_{m0}^{\rm req}(t):=\frac{(1-A(t))\,\dot q(t)^2}{6\pi G},
   \tag{0.12}
   $$
   one has
   $$
   \dot E_m-T_{\rm AH}\dot S_{\rm AH}-W_m\dot V_{\rm AH}
   =\frac{9\pi(3A+1)}{4\dot q^{\,2}}
   \bigl(\rho_{m0}^{\rm req}(t)-\rho_{m0}\bigr).
   \tag{0.13}
   $$
   The function $\rho_{m0}^{\rm req}$ is positive before the unique phantom crossing $t_{\rm ph}$ ($A(t_{\rm ph})=1$), vanishes at $t_{\rm ph}$, and is negative for $t>t_{\rm ph}$. Thus for every $\rho_{m0}>0$ and every $\alpha\in(1/2,1)$ the first law fails with strictly negative defect on $(t_{\rm ph},T)$; no positive dust normalization and Bekenstein–Hawking area entropy can satisfy it on the whole interval. At $\alpha=1$ one has $A\equiv0$ and the formula reduces exactly to the archived Friedmann constraint:
   $$
   \rho_{m0}^{\rm req}\equiv \frac{Q^2}{6\pi G T^2},
   \tag{0.14}
   $$
   and the defect vanishes identically iff $\rho_{m0}=Q^2/(6\pi GT^2)$.
   A separate Misner–Sharp version also fails for every constant $\rho_{m0}>0$; see Theorem 4.2(3).

4. **Generalized second law fails near the terminal singularity.** For any isentropic comoving dust with entropy density $\sigma(t)=\sigma_0/a^3=\sigma_0/q^2$, $\sigma_0\ge0$, the total entropy inside the apparent horizon,
   $$
   S_{\rm tot}(t)=S_{\rm AH}(t)+\sigma_0\frac{V_{\rm AH}(t)}{q(t)^2},
   \tag{0.15}
   $$
   is positive on $(0,T)$ and tends to $0$ at both $t\downarrow0$ and $t\uparrow T$. Therefore $\dot S_{\rm tot}\ge0$ cannot hold on $(0,T)$: for every $t_0\in(0,T)$ there exists $t\in(t_0,T)$ with $\dot S_{\rm tot}(t)<0$.

---

## 1. Scope, conventions, and relation to archived work

### 1.1 Scope

This report is restricted to the exact spatially flat Caputo–FLRW dust solution of the archived Theorem 6. It asks only a cosmic-thermodynamics question for that fixed background: what are the apparent-horizon surface gravity, effective equation of state, first law, and generalized second law of that exact geometry? It does **not**:

- re-derive the archived solution, its endpoint singularity, or its Friedmann-constraint mismatch;
- propose a new gravitational action or a physical replacement for Einstein gravity;
- treat black-hole horizon thermodynamics (already archived in the same volume, Part V);
- treat perturbation growth, tensor modes, lensing, inflation, diffusion-wave cosmology, or singularity/bounce theorems;
- claim priority in the literature for any formula or for the general form of horizon thermodynamics.

The classical inputs are: the flat-FLRW apparent-horizon radius $R_A=1/H$ and the unified first law of Akbar–Cai (Phys. Rev. D 75, 084003 (2007), arXiv:hep-th/0609128); the Misner–Sharp energy; standard hypergeometric identities. What is new relative to the archives is the exact thermodynamic evaluation of the archived Caputo profile, in particular the monotonicity lemma, the surface-gravity threshold $\alpha=3/4$, the factorized first-law defect and the resulting no-go.

### 1.2 Conventions and archived input

Set $c=1$, keep $G$ explicit in thermodynamic identities, and use signature $(-,+,+,+)$. For a spatially flat FLRW metric on $\mathbb T^3$ with lapse $N=1$,
$$
ds^2=-dt^2+a(t)^2\delta_{ij}\,dx^i dx^j,\qquad q:=a^{3/2}>0,\qquad H:=\frac{\dot a}{a}=\frac{2\dot q}{3q}.
\tag{1.1}
$$
The archived Theorem 6 (equations (2.28)–(2.38) of the archive) assumes $\alpha\in(1/2,1)$, $\Lambda=0$, $Q>0$ and fixed endpoints $q(0)=0$, $q(T)=Q$. It gives the unique stationary profile
$$
q_*(t)=Q\,\Phi_\alpha(t/T),\qquad q_*>0,\quad \dot q_*>0\quad(0<t<T),
\tag{1.2}
$$
with $\Phi_\alpha$ as in (0.1), plus the endpoint expansions
$$
q_*(t)=Q\frac{2\alpha-1}{\alpha}\left(\frac tT\right)^\alpha
\left[1+O\!\left(\frac tT\right)\right]
\qquad(t\downarrow0),
\tag{1.3}
$$
and, with $\varepsilon:=1-t/T$,
$$
q_*(t)=Q\left[1+O(\varepsilon)+K_\alpha\,\varepsilon^{2\alpha-1}\right],
\tag{1.4}
$$
$$
\dot q_*(t)=\frac{Q}{T}\left[-K_\alpha(2\alpha-1)\,\varepsilon^{2\alpha-2}+O(1)\right]
\longrightarrow+\infty
\qquad(t\uparrow T),
\tag{1.5}
$$
where
$$
K_\alpha=\frac{(2\alpha-1)\Gamma(\alpha)\Gamma(1-2\alpha)}{\Gamma(1-\alpha)}<0.
\tag{1.6}
$$
For reference, (1.4)–(1.5) are equations (2.35)–(2.37) of the archive. The archive also proves that the ordinary dust constraint $B\dot q^2=V_0\rho_{m0}$, i.e.
$$
\rho_{m0}=\frac{\dot q^{\,2}}{6\pi G},
\tag{1.7}
$$
fails for $\alpha\ne1$, since $\dot q$ is not constant (and near $t=0$ its exponent is wrong). We use (1.2)–(1.6) as input and do not re-prove them.

Let $x:=t/T\in(0,1)$ and write primes for $d/dx$ when needed. Then
$$
\Phi_\alpha(x)=\frac{2\alpha-1}{\alpha}\,x^\alpha F(x),
\qquad
F(x):={}_2F_1(1,1-\alpha;\alpha+1;x).
\tag{1.8}
$$

---

## 2. Geometry of the archived background

### 2.1 The variable $A$ and the apparent-horizon identities

For any positive $C^3$ function $q$ on an interval, put
$$
v:=\dot q,\qquad A:=\frac{q\ddot q}{v^2},\qquad
H=\frac{2v}{3q},\qquad R_A=\frac1H=\frac{3q}{2v}.
\tag{2.1}
$$
The apparent horizon radius is well defined and finite on $(0,T)$ because $q>0$ and $v=\dot q>0$ by (1.2).

**Lemma 2.1 (kinematic identities).** The following identities hold identically on $(0,T)$:
$$
\dot R_A=\frac32\,(1-A),\qquad
\kappa:=-\frac1{R_A}\left(1-\frac{\dot R_A}{2}\right)
=-\frac{v}{6q}(3A+1),
\tag{2.2}
$$
$$
\rho_{\rm eff}:=\frac{3H^2}{8\pi G}=\frac{v^2}{6\pi G q^2}.
\tag{2.3}
$$
Defining $p_{\rm eff}$ by the flat-FLRW acceleration combination
$$
p_{\rm eff}:=-\frac{\dot H}{4\pi G}-\rho_{\rm eff},
\qquad
w_{\rm eff}:=\frac{p_{\rm eff}}{\rho_{\rm eff}},
\tag{2.4}
$$
one has
$$
w_{\rm eff}=-\frac{q\ddot q}{v^2}=-A.
\tag{2.5}
$$
Finally, with $S:=\pi R_A^2/G$ and $T_{\rm AH}:=\kappa/(2\pi)$,
$$
T_{\rm AH}\dot S_{\rm AH}
=\frac{3}{8G}(A-1)(3A+1).
\tag{2.6}
$$

**Proof.** Differentiating $R_A=3q/(2v)$ gives
$$
\dot R_A=\frac32\,\frac{v^2-q\ddot q}{v^2}=\frac32(1-A).
$$
Then
$$
\kappa=-\frac{2v}{3q}\left(1-\frac{3}{4}(1-A)\right)
=-\frac{2v}{3q}\frac{1+3A}{4}
=-\frac{v(3A+1)}{6q}.
$$
Next $\dot H=\frac23(v^2/q^2)(A-1)$, so
$$
w_{\rm eff}
=-1-\frac{2\dot H}{3H^2}
=-1-\frac{2(2/3)(v^2/q^2)(A-1)}{3(4/9)(v^2/q^2)}
=-1-(A-1)=-A,
$$
and $\rho_{\rm eff}=\frac{3}{8\pi G}\frac{4v^2}{9q^2}=\frac{v^2}{6\pi Gq^2}$, $p_{\rm eff}=w_{\rm eff}\rho_{\rm eff}$. Finally
$$
\dot S_{\rm AH}=\frac{2\pi R_A\dot R_A}{G}
=\frac{2\pi}{G}\frac{3q}{2v}\frac32(1-A)
=\frac{9\pi q}{2Gv}(1-A),
$$
and
$$
T_{\rm AH}\dot S_{\rm AH}
=\frac{\kappa}{2\pi}\dot S_{\rm AH}
=\left[-\frac{v(3A+1)}{6q\cdot2\pi}\right]
\left[\frac{9\pi q(1-A)}{2Gv}\right]
=-\frac{3(3A+1)(1-A)}{8G}
=\frac{3(A-1)(3A+1)}{8G}.
\qquad\square
$$

**Remark 2.2.** Equation (2.2) makes the thermodynamic meaning of $A$ transparent: $\kappa$ is proportional to $3A+1=1-3w_{\rm eff}$. In particular the apparent horizon is "null" ($\kappa=0$) exactly when the effective fluid has the radiation value $w_{\rm eff}=1/3$.

### 2.2 Unified first law for the effective fluid

**Lemma 2.3.** For every positive $C^3$ function $q$ (not necessarily satisfying any Friedmann equation with dust), the effective fluid defined by (2.3)–(2.4) satisfies
$$
\frac{d}{dt}\bigl(\rho_{\rm eff}V_{\rm AH}\bigr)
=T_{\rm AH}\frac{dS_{\rm AH}}{dt}
+\frac{\rho_{\rm eff}-p_{\rm eff}}{2}\frac{dV_{\rm AH}}{dt},
\tag{2.7}
$$
where $V_{\rm AH}=4\pi R_A^3/3$, and
$$
\rho_{\rm eff}V_{\rm AH}=\frac{R_A}{2G}
\tag{2.8}
$$
is the flat-FLRW Misner–Sharp energy.

**Proof.** This is the standard flat-FLRW unified first law, but we verify it algebraically in the present variables. From $\dot R_A=\frac32(1-A)$ and $R_A=3q/(2v)$,
$$
\dot V_{\rm AH}=4\pi R_A^2\dot R_A
=4\pi\frac{9q^2}{4v^2}\frac32(1-A)
=\frac{27\pi q^2}{2v^2}(1-A).
\tag{2.9}
$$
Also
$$
\rho_{\rm eff}V_{\rm AH}
=\frac{v^2}{6\pi Gq^2}\frac{4\pi}{3}\frac{27q^3}{8v^3}
=\frac{3q}{4Gv}=\frac{R_A}{2G},
\tag{2.10}
$$
so
$$
\frac{d}{dt}\bigl(\rho_{\rm eff}V_{\rm AH}\bigr)
=\frac{3}{4G}\frac{v^2-q\ddot q}{v^2}
=\frac{3(1-A)}{4G}.
\tag{2.11}
$$
Moreover $W_{\rm eff}:=(\rho_{\rm eff}-p_{\rm eff})/2=(1+A)\rho_{\rm eff}/2=(1+A)v^2/(12\pi Gq^2)$, hence
$$
W_{\rm eff}\dot V_{\rm AH}
=\frac{(1+A)v^2}{12\pi Gq^2}\cdot
 \frac{27\pi q^2}{2v^2}(1-A)
=\frac{9(1-A^2)}{8G}.
\tag{2.12}
$$
Combining (2.6), (2.11) and (2.12), and using $A-1=-(1-A)$,
$$
\begin{aligned}
T_{\rm AH}\dot S_{\rm AH}+W_{\rm eff}\dot V_{\rm AH}
&=\frac{3(A-1)(3A+1)}{8G}+\frac{9(1-A^2)}{8G}\\
&=\frac{3(1-A)\bigl[-(3A+1)+3(1+A)\bigr]}{8G}
=\frac{3(1-A)\cdot2}{8G}\\
&=\frac{3(1-A)}{4G}
=\frac{d}{dt}\bigl(\rho_{\rm eff}V_{\rm AH}\bigr).
\end{aligned}
$$
This proves (2.7). $\square$

---

## 3. Monotonicity of $A$ and sharp thresholds

### 3.1 A hypergeometric monotonicity lemma

From (1.8), differentiate the archived solution with respect to $x$: $q\propto\Phi$ and $T$ are constants, so
$$
A(x)=\frac{\Phi(x)\Phi''(x)}{\Phi'(x)^2}.
\tag{3.1}
$$
Set
$$
u(x):=\frac{\Phi'(x)}{\Phi(x)}=\frac{\alpha}{x}+\frac{F'(x)}{F(x)}.
\tag{3.2}
$$
Then
$$
A(x)=1+\frac{u'(x)}{u(x)^2}.
\tag{3.3}
$$

**Lemma 3.1.** Let $\alpha\in(1/2,1)$. For every $x\in(0,1)$, with $A$ defined by (3.1),
$$
A'(x)>0.
\tag{3.4}
$$

**Proof.** We use the integral representation
$$
F(x)=\alpha\int_0^1(1-s)^{\alpha-1}(1-xs)^{\alpha-1}\,ds,
\qquad 0<x<1.
\tag{3.5}
$$
It follows from (0.1)/(1.8) and the substitution $u=xs$ in the defining integral; equivalently it is a standard Euler-type representation of the hypergeometric function. Since the integrand is positive, $F>0$. Write
$$
\omega(x):=\frac{F'(x)}{F(x)}.
\tag{3.6}
$$
Differentiating under the integral (valid for $0<x<1$) gives
$$
F'(x)=\alpha(1-\alpha)\int_0^1 s(1-s)^{\alpha-1}(1-xs)^{\alpha-2}\,ds\ge0,
\tag{3.7}
$$
so $\omega\ge0$. Also $(1-xs)^{\alpha-1}\ge1$ for $s\in[0,1]$ because $1-xs\le1$ and $\alpha-1<0$; hence
$$
F(x)\ge\alpha\int_0^1(1-s)^{\alpha-1}\,ds=1.
\tag{3.8}
$$
Similarly, $(1-xs)^{\alpha-2}\le(1-x)^{\alpha-2}$ because $\alpha-2<0$ and $1-xs\ge1-x$. Therefore
$$
\omega(x)\le\alpha(1-\alpha)(1-x)^{\alpha-2}\int_0^1 s(1-s)^{\alpha-1}\,ds
=\frac{1-\alpha}{\alpha+1}(1-x)^{\alpha-2}.
\tag{3.9}
$$
On $0<x\le1/3$ this gives
$$
0\le \omega(x)\le\frac{1-\alpha}{\alpha+1}\left(\frac23\right)^{\alpha-2}
\le \frac13\left(\frac32\right)^{3/2}
=\sqrt{\frac38}<1.
\tag{3.10}
$$
Indeed $(1-\alpha)/(\alpha+1)\le1/3$ for $\alpha\ge1/2$, and $(2/3)^{\alpha-2}\le(2/3)^{-3/2}=(3/2)^{3/2}$ for $\alpha\ge1/2$ (the function $t\mapsto(2/3)^t$ decreases and $\alpha-2\ge-3/2$).

Now $F$ obeys the hypergeometric equation
$$
x(1-x)F''+\bigl[\alpha+1-(3-\alpha)x\bigr]F'-(1-\alpha)F=0.
\tag{3.11}
$$
Substituting $u=\alpha/x+\omega$ gives the first-order Riccati equation
$$
u'(x)=\frac{2\alpha^2-3\alpha xu+\alpha u-3\alpha+x^2u^2-xu^2+3xu-u+1}{x(1-x)}.
\tag{3.12}
$$
Using (3.12) in (3.3), a direct differentiation yields
$$
A'(x)=\frac{(\alpha-1)\bigl(1-2\alpha-(1-x)u\bigr)\,Q_2(x,u)}
{u^3x^2(1-x)^2},
\tag{3.13}
$$
where
$$
Q_2(x,u):=4\alpha^2-7\alpha ux+\alpha u-6\alpha+3u^2x^2-u^2x+5ux+2.
\tag{3.14}
$$
The first factor in parentheses is negative:
$$
1-2\alpha-(1-x)u<0
\tag{3.15}
$$
since $1-2\alpha<0$, $1-x>0$, $u>0$. Also $\alpha-1<0$. It remains to show $Q_2>0$.

Put $u=\alpha/x+\omega$. Expanding (3.14) gives
$$
Q_2=(2-\alpha)+\bigl(5x-\alpha(1+x)\bigr)\omega+x(3x-1)\omega^2.
\tag{3.16}
$$
If $x\ge1/3$, then $x(3x-1)\ge0$, $2-\alpha>0$, and
$$
5x-\alpha(1+x)\ge 5x-(1+x)=4x-1\ge\frac13>0,
\tag{3.17}
$$
so $Q_2>0$.

If $0<x<1/3$, then $x(3x-1)<0$. By (3.10), $0\le \omega<1$, so
$$
x(3x-1)\omega^2\ge x(3x-1),\qquad
\bigl(5x-\alpha(1+x)\bigr)\omega\ge \min\bigl(0,5x-\alpha(1+x)\bigr).
\tag{3.18}
$$
Thus
$$
Q_2\ge 2-\alpha+x(3x-1)+\min\bigl(0,5x-\alpha(1+x)\bigr).
\tag{3.19}
$$
If $5x-\alpha(1+x)\ge0$, then $x(3x-1)\ge-1/12$ on $(0,1/3)$ (minimum at $x=1/6$) and the right side is at least $2-\alpha-1/12>11/12>0$. If $5x-\alpha(1+x)<0$, then the right side is
$$
2-\alpha+x(3x-1)+5x-\alpha(1+x)
=2-2\alpha+(4-\alpha)x+3x^2>0.
\tag{3.20}
$$
Therefore $Q_2>0$ everywhere. The denominator of (3.13) is positive, and numerator signs give $A'>0$. $\square$

**Remark 3.2.** The proof also yields a quantitative bound on $\omega$ on the first third of the interval, which is the only non-obvious global ingredient. The formulas (3.13)–(3.14), (3.16) are checked symbolically in `verify.py`.

### 3.2 Endpoint limits and exact thresholds

**Theorem 3.3.** Let $\alpha\in(1/2,1)$ and let $A$ be as above. Then:
1. $A$ is continuous and strictly increasing on $(0,1)$;
2. $\displaystyle \lim_{x\downarrow0}A(x)=\frac{\alpha-1}{\alpha}$ and $\displaystyle \lim_{x\uparrow1}A(x)=+\infty$, with
   $$
   A(x)=\frac{2-2\alpha}{|K_\alpha|(2\alpha-1)}(1-x)^{-(2\alpha-1)}\bigl(1+o(1)\bigr)
   \qquad(x\uparrow1);
   \tag{3.21}
   $$
3. There is a unique $t_0\in(0,T)$ with $A(t_0)=0$, a unique $t_{\rm ph}\in(0,T)$ with $A(t_{\rm ph})=1$ (equivalently $w_{\rm eff}=-1$), and, if and only if $\alpha<3/4$, a unique $t_\gamma\in(0,T)$ with $A(t_\gamma)=-1/3$ (equivalently $w_{\rm eff}=1/3$ and $\kappa=0$);
4. with $x=t/T$, the surface-gravity asymptotics are
   $$
   \kappa(t)=-\frac{4\alpha-3}{6t}+O(1)\quad(t\downarrow0),
   \qquad
   \kappa(t)=-\frac{1-\alpha}{T(1-t/T)}+o\!\left(\frac{1}{1-t/T}\right)\quad(t\uparrow T).
   \tag{3.22}
   $$
   In particular, for $\alpha<3/4$: $\kappa>0$ on $(0,t_\gamma)$, $\kappa=0$ at $t_\gamma$, and $\kappa<0$ on $(t_\gamma,T)$; for $\alpha>3/4$: $\kappa<0$ on all of $(0,T)$; for $\alpha=3/4$: $\kappa<0$ on $(0,T)$ and $\lim_{t\downarrow0}\kappa(t)=-4/(21T)$.

**Proof.** Item 1 is Lemma 3.1. For item 2, the expansion at $x\downarrow0$ follows from (1.3) differentiated twice: write $q=Q\frac{2\alpha-1}{\alpha}x^\alpha(1+O(x))$, so
$$
\dot q=\frac{Q}{T}\frac{2\alpha-1}{\alpha}\alpha x^{\alpha-1}(1+O(x)),
\qquad
\ddot q=\frac{Q}{T^2}\frac{2\alpha-1}{\alpha}\alpha(\alpha-1)x^{\alpha-2}(1+O(x)),
$$
and substitution into $q\ddot q/\dot q^2$ gives $(\alpha-1)/\alpha$.

At $x\uparrow1$, put $\varepsilon=1-x$. From (1.4),
$$
\Phi(x)=H_1(x)+K_\alpha\varepsilon^{2\alpha-1},\qquad
H_1(x):=x^\alpha{}_2F_1(1,1-\alpha;2-2\alpha;1-x),
\tag{3.23}
$$
where $H_1$ is real-analytic in a neighborhood of $x=1$ because $2-2\alpha>0$. Thus, with $q=Q\Phi$,
$$
\dot q=\frac{Q}{T}\left[-K_\alpha(2\alpha-1)\varepsilon^{2\alpha-2}+O(1)\right],
\qquad
\ddot q=\frac{Q}{T^2}\left[K_\alpha(2\alpha-1)(2\alpha-2)\varepsilon^{2\alpha-3}+O(1)\right].
\tag{3.24}
$$
Since $K_\alpha<0$, $2\alpha-1\in(0,1)$ and $2\alpha-2<0$, the leading coefficients are positive in the appropriate derivative expressions; substituting into $A=q\ddot q/\dot q^2$ gives (3.21). Because $1-2\alpha<0$, $A\to+\infty$.

Item 3 now follows from the intermediate value theorem and strict monotonicity: $A$ runs strictly from $(\alpha-1)/\alpha$ (which lies in $(-1,0)$ since $1/2<\alpha<1$) to $+\infty$. It crosses $0$ and $1$ exactly once. It crosses $-1/3$ in the open interval iff the initial value is $<-1/3$, i.e.
$$
\frac{\alpha-1}{\alpha}<-\frac13
\iff 3\alpha-3<-\alpha
\iff 4\alpha<3
\iff \alpha<\frac34.
\tag{3.25}
$$
At $\alpha=3/4$, the initial limit equals $-1/3$ and strict increase gives $A>-1/3$ on all of $(0,1)$, hence $3A+1>0$ there.

Item 4 follows from (2.2) and the limits: near $0$, $u=\dot q/q\sim\alpha/t$ and $A\to(\alpha-1)/\alpha$, so
$$
\kappa=-\frac{\dot q}{6q}(3A+1)
\sim-\frac{\alpha}{6t}\left(\frac{3(\alpha-1)}{\alpha}+1\right)
=-\frac{4\alpha-3}{6t}.
$$
Near $T$, using (3.21) and (1.5),
$$
\frac{\dot q}{q}\sim \frac1T|K_\alpha|(2\alpha-1)\varepsilon^{2\alpha-2},
\qquad
3A+1\sim 3\frac{2-2\alpha}{|K_\alpha|(2\alpha-1)}\varepsilon^{1-2\alpha},
$$
so
$$
\kappa\sim-\frac{1}{6T}|K_\alpha|(2\alpha-1)
\cdot3\frac{2-2\alpha}{|K_\alpha|(2\alpha-1)}\varepsilon^{-1}
=-\frac{1-\alpha}{T\varepsilon}.
$$
At $\alpha=3/4$, the leading term $-(4\alpha-3)/(6t)$ vanishes; expanding (1.3) to one higher order (or directly using the hypergeometric series) gives $A=-1/3+(32/63)x+O(x^2)$ and hence $\kappa\to-4/(21T)$. The sign assertions follow from $\kappa=-(\dot q/(6q))(3A+1)$ and monotonicity. $\square$

**Remark 3.4 (thermodynamic reading).** Since $w_{\rm eff}=-A$, Theorem 3.3 says that for $\alpha\in(1/2,1)$ the effective fluid necessarily crosses both $w=1/3$ (if $\alpha<3/4$) and $w=-1$; at $w=1/3$ the signed Hawking temperature vanishes, while beyond $w=-1$ the first-law required dust density becomes negative (Theorem 4.2 below).

---

## 4. First law for physical dust and generalized second law

### 4.1 The exact defect formula

Let $\rho_m(t)=\rho_{m0}/a^3=\rho_{m0}/q^2$ with $\rho_{m0}>0$ a constant, $p_m=0$. Define
$$
E_m:=\rho_mV_{\rm AH},\qquad W_m:=\frac{\rho_m}{2}.
\tag{4.1}
$$
This is the Akbar–Cai matter energy and dust work density.

**Lemma 4.1 (first-law defect).** On $(0,T)$,
$$
\dot E_m=\frac{9\pi\rho_{m0}}{2\dot q^{\,2}}(1-3A),
\qquad
W_m\dot V_{\rm AH}=\frac{27\pi\rho_{m0}}{4\dot q^{\,2}}(1-A),
\qquad
\dot E_m-W_m\dot V_{\rm AH}=-\frac{9\pi\rho_{m0}(3A+1)}{4\dot q^{\,2}}.
\tag{4.2}
$$
Consequently,
$$
\boxed{\ 
D_m:=\dot E_m-T_{\rm AH}\dot S_{\rm AH}-W_m\dot V_{\rm AH}
=\frac{3(3A+1)}{8G\dot q^{\,2}}
\left[(1-A)\dot q^{\,2}-6\pi G\rho_{m0}\right].
\ }
\tag{4.3}
$$
Moreover, for the Misner–Sharp energy $E_{\rm MS}:=R_A/(2G)$,
$$
\boxed{\ 
D_{\rm MS}:=\dot E_{\rm MS}-T_{\rm AH}\dot S_{\rm AH}-W_m\dot V_{\rm AH}
=-\frac{9(A-1)}{8G\dot q^{\,2}}
\left[(A+1)\dot q^{\,2}-6\pi G\rho_{m0}\right].
\ }
\tag{4.4}
$$

**Proof.** Since $V_{\rm AH}=4\pi R_A^3/3=9\pi q^3/(2v^3)$ and $\rho_m=\rho_{m0}/q^2$, we have
$$
E_m=\frac{9\pi\rho_{m0}}{2}\frac{q}{v^3}.
\tag{4.5}
$$
Differentiating with respect to $t$,
$$
\dot E_m=\frac{9\pi\rho_{m0}}{2}\left(\frac{1}{v^2}-\frac{3q\ddot q}{v^4}\right)
=\frac{9\pi\rho_{m0}}{2v^2}(1-3A).
\tag{4.6}
$$
Equation (2.9) gives
$$
W_m\dot V_{\rm AH}
=\frac{\rho_{m0}}{2q^2}\frac{27\pi q^2}{2v^2}(1-A)
=\frac{27\pi\rho_{m0}}{4v^2}(1-A).
\tag{4.7}
$$
Therefore
$$
\dot E_m-W_m\dot V_{\rm AH}
=\frac{9\pi\rho_{m0}}{4v^2}\bigl[2(1-3A)-3(1-A)\bigr]
=-\frac{9\pi\rho_{m0}}{4v^2}(3A+1).
\tag{4.8}
$$
Subtracting (2.6) gives (4.3):
$$
D_m=-\frac{9\pi\rho_{m0}(3A+1)}{4v^2}
-\frac{3(A-1)(3A+1)}{8G}
=\frac{3(3A+1)}{8Gv^2}\bigl[(1-A)v^2-6\pi G\rho_{m0}\bigr].
$$
For the Misner–Sharp energy, $\dot E_{\rm MS}=\frac{3}{4G}(1-A)$ and $T_{\rm AH}\dot S_{\rm AH}=\frac{3}{8G}(A-1)(3A+1)$; combining with (4.7) yields
$$
D_{\rm MS}
=\frac{3(1-A)}{4G}-\frac{3(A-1)(3A+1)}{8G}-\frac{27\pi\rho_{m0}}{4v^2}(1-A)
=-\frac{9(A-1)}{8Gv^2}\bigl[(A+1)v^2-6\pi G\rho_{m0}\bigr].
\qquad\square
$$

### 4.2 The first-law no-go theorem

**Theorem 4.2 (no apparent-horizon first law for positive dust).** Let $\alpha\in(1/2,1)$ and let $t_{\rm ph}$ be the unique phantom-crossing time from Theorem 3.3 ($A(t_{\rm ph})=1$). For every $\rho_{m0}>0$:
1. On $(t_{\rm ph},T)$ one has the strict inequality
   $$
   D_m(t)<0.
   \tag{4.9}
   $$
   Hence no constant positive dust normalization $\rho_{m0}$ can make the Akbar–Cai first law $\dot E_m=T_{\rm AH}\dot S_{\rm AH}+W_m\dot V_{\rm AH}$ hold on $(0,T)$;
2. the required density $\rho_{m0}^{\rm req}(t)$ defined in (0.12) is positive on $(0,t_{\rm ph})$, zero at $t_{\rm ph}$ and negative on $(t_{\rm ph},T)$; its endpoint behaviour is
   $$
   \rho_{m0}^{\rm req}(t)\sim
   \frac{Q^2(2\alpha-1)^2}{6\pi G\,\alpha\,T^{2\alpha}}\,
   t^{2\alpha-2}
   \to+\infty\qquad(t\downarrow0),
   \tag{4.10}
   $$
   $$
   \rho_{m0}^{\rm req}(t)\sim
   -\frac{(2-2\alpha)|K_\alpha|(2\alpha-1)Q^2}{6\pi G\,T^2}
   \left(1-\frac tT\right)^{2\alpha-3}
   \to-\infty\qquad(t\uparrow T);
   \tag{4.11}
   $$
3. for the Misner–Sharp version (4.4), the required density
   $$
   \rho_{m0}^{{\rm MS,req}}(t)=\frac{(A+1)\dot q^{\,2}}{6\pi G}
   \tag{4.12}
   $$
   is positive on $(0,T)$ and tends to $+\infty$ at both endpoints; it is not constant, so no constant $\rho_{m0}>0$ can make (4.4) vanish identically on $(0,T)$;
4. at $\alpha=1$ (the classical dust limit), $A\equiv0$, $\dot q=Q/T$,
   $$
   \rho_{m0}^{\rm req}\equiv\frac{Q^2}{6\pi GT^2},
   \tag{4.13}
   $$
   which is exactly the archived Friedmann constraint (1.7). In that case $D_m\equiv0$ identically iff $\rho_{m0}=Q^2/(6\pi GT^2)$; otherwise $D_m$ has a constant sign.

**Proof.** Part 1 follows from (4.3), Theorem 3.3 and (3.25):
for $t>t_{\rm ph}$ we have $A(t)>1$, hence $1-A<0$, $3A+1>0$, $\dot q^2>0$ and $(1-A)\dot q^2-6\pi G\rho_{m0}<0$. Product in (4.3) is strictly negative.

Part 2: substituting $A$ into (0.12), the sign is the sign of $1-A$ because $\dot q^2>0$; by strict increase of $A$ this is positive for $A<1$ and negative for $A>1$. The endpoint expansions follow from (1.3), (1.5) and (3.21). Let us record the leading terms explicitly. Near $t=0$,
$$
\dot q\sim \frac{Q}{T}(2\alpha-1)\left(\frac tT\right)^{\alpha-1}
=\frac{Q(2\alpha-1)}{T^\alpha}t^{\alpha-1},
\qquad
1-A\to1-\frac{\alpha-1}{\alpha}=\frac1\alpha,
$$
so
$$
\rho_{m0}^{\rm req}\sim\frac{1}{\alpha}\frac{Q^2(2\alpha-1)^2}{6\pi G T^{2\alpha}}t^{2\alpha-2}.
$$
Near $t=T$, from (3.21) and (1.5),
$$
A\dot q^2\sim
\frac{2-2\alpha}{|K_\alpha|(2\alpha-1)}\varepsilon^{1-2\alpha}
\cdot\frac{Q^2}{T^2}K_\alpha^2(2\alpha-1)^2\varepsilon^{4\alpha-4}
=\frac{(2-2\alpha)|K_\alpha|(2\alpha-1)Q^2}{T^2}\varepsilon^{2\alpha-3},
$$
and $1-A\sim-A$, giving (4.11); since $2\alpha-3<0$, the power diverges and is negative.

Part 3: by Theorem 3.3, $A$ is strictly increasing from $(\alpha-1)/\alpha$ to $+\infty$, and $(\alpha-1)/\alpha+1=1/\alpha>0$. Hence $A+1>0$ on $(0,T)$. Also $\dot q^2>0$, so $\rho_{m0}^{\rm MS,req}>0$. Its limits are $+\infty$ as $t\downarrow0$ because $\dot q^2\to+\infty$ and $A+1\to1/\alpha$; and $+\infty$ as $t\uparrow T$ because $A\to+\infty$ and $\dot q^2\to+\infty$. Therefore it cannot be a finite constant on $(0,T)$; the right side of (4.4) cannot vanish identically for any constant $\rho_{m0}$.

Part 4: for $\alpha=1$, the archived profile is $q(t)=Qt/T$, so $\dot q=Q/T$ is constant and $A=0$. Then (0.12) gives (4.13), which is (1.7). Formula (4.3) has the positive prefactor $3/(8G\dot q^2)\cdot(3A+1)=3/(8G\dot q^2)>0$ and vanishes iff $(1-A)\dot q^2-6\pi G\rho_{m0}=0$, i.e. $\rho_{m0}=Q^2/(6\pi GT^2)$. $\square$

**Remark 4.3 (temperature-sign convention).** The identity (4.3) uses the signed $T_{\rm AH}=\kappa/(2\pi)$, the convention under which the Einstein-gravity first law is exact (Lemma 2.3), so the no-go is already present in the most favorable convention. The physical temperature is $|T_{\rm AH}|$. Since on $(t_{\rm ph},T)$ one has $A>1$, hence $\kappa<0$ and $\dot S_{\rm AH}<0$, replacing $T_{\rm AH}$ by $|T_{\rm AH}|=-T_{\rm AH}$ changes the left side of (4.3) to $D_m+2T_{\rm AH}\dot S_{\rm AH}$, which is a different identity and whose sign need not remain negative near $T$. We make no claim about that modified absolute-temperature law; our no-go concerns the standard signed $\kappa/(2\pi)$ law, which is the identity that holds identically in general relativity.

### 4.3 Generalized second law

**Corollary 4.4 (failure of the generalized second law near $T$).** Let $\alpha\in(1/2,1)$ and assume the dust entropy inside the apparent horizon is given by an isentropic comoving law
$$
S_m(t)=\sigma(t)V_{\rm AH}(t),\qquad \sigma(t)=\frac{\sigma_0}{a(t)^3}=\frac{\sigma_0}{q(t)^2},
\qquad \sigma_0\ge0.
\tag{4.14}
$$
Define $S_{\rm tot}(t):=S_{\rm AH}(t)+S_m(t)$. Then $S_{\rm tot}>0$ on $(0,T)$ and
$$
\lim_{t\downarrow0}S_{\rm tot}(t)=0,\qquad
\lim_{t\uparrow T}S_{\rm tot}(t)=0.
\tag{4.15}
$$
Consequently $\dot S_{\rm tot}\ge0$ cannot hold everywhere on $(0,T)$: for every $t_0\in(0,T)$ there exists $t\in(t_0,T)$ with $\dot S_{\rm tot}(t)<0$. In particular, the generalized second law is violated near the terminal singularity for every $\alpha\in(1/2,1)$ and every $\sigma_0\ge0$.

**Proof.** Positivity is clear: $S_{\rm AH}=\pi R_A^2/G>0$ on $(0,T)$, and $S_m\ge0$.

Near $t\downarrow0$, from (1.3) and $q=Q\Phi$,
$$
H=\frac{2\dot q}{3q}\sim\frac{2\alpha}{3t},\qquad
R_A\sim\frac{3t}{2\alpha},\qquad
V_{\rm AH}\sim \frac{4\pi}{3}\left(\frac{3t}{2\alpha}\right)^3,
\qquad q^2\sim \mathrm{const}\cdot t^{2\alpha}.
\tag{4.16}
$$
Thus $S_{\rm AH}\sim\frac{\pi}{G}\frac{9t^2}{4\alpha^2}\to0$ and
$S_m\sim \mathrm{const}\cdot t^{3-2\alpha}\to0$ because $3-2\alpha>1>0$.

Near $t\uparrow T$, (1.5) and $q\to Q>0$ give $H\to+\infty$ and
$R_A\sim \mathrm{const}\cdot\varepsilon^{2-2\alpha}\to0$, with $2-2\alpha>0$. Hence $S_{\rm AH}\sim \mathrm{const}\cdot\varepsilon^{4-4\alpha}\to0$, $V_{\rm AH}\sim \mathrm{const}\cdot\varepsilon^{6-6\alpha}\to0$, and $q^{-2}\to Q^{-2}$, so $S_m\to0$. This proves (4.15).

If $\dot S_{\rm tot}\ge0$ on $(0,T)$, then $S_{\rm tot}$ would be nondecreasing. For any fixed $t_1\in(0,T)$ and any $t_2>t_1$, this would give $S_{\rm tot}(t_2)\ge S_{\rm tot}(t_1)>0$; letting $t_2\uparrow T$ contradicts (4.15). Thus $\dot S_{\rm tot}$ is negative somewhere. More quantitatively, given $t_0$, choose $t_1>t_0$ with $S_{\rm tot}(t_1)<S_{\rm tot}(t_0)$ (possible because the limit at $T$ is $0<S_{\rm tot}(t_0)$); the mean value theorem on $[t_0,t_1]$ produces $t\in(t_0,t_1)$ with $\dot S_{\rm tot}(t)<0$. $\square$

**Remark 4.5.** If one sets $\sigma_0=0$, the same argument applies to the horizon entropy alone: $S_{\rm AH}$ rises from $0$ and returns to $0$, so it cannot be nondecreasing. Including the dust entropy only strengthens the statement because $\sigma_0 V_{\rm AH}/q^2$ also vanishes at both endpoints.

---

## 5. Verification record

The deterministic script `verify.py` in this directory performs three groups of checks and writes `verify_output.txt` ending in `ALL CHECKS PASSED`:

1. **Symbolic identities (SymPy).** It verifies, with independent symbolic variables $q,v=\dot q,\ddot q,G,\rho_{m0},A$:
   - $\dot R_A=\frac32(1-A)$ and $\kappa=-\frac{v}{6q}(3A+1)$;
   - $\rho_{\rm eff}=v^2/(6\pi Gq^2)$, $p_{\rm eff}=-A\rho_{\rm eff}$, $w_{\rm eff}=-A$;
   - the effective-fluid first law (Lemma 2.3) vanishes identically;
   - the dust defect factorizations (4.3) and (4.4) are exact;
   - the hypergeometric ODE gives (3.13)–(3.14) and the substitution $u=\alpha/x+\omega$ gives (3.16).
2. **High-precision numerical checks (mpmath, 60 digits).** For a grid of fractional orders
   $$
   \alpha\in\{0.55,0.60,0.70,0.74,0.75,0.76,0.80,0.90,0.99\}
   $$
   and a grid of $x\in(0,1)$, it checks positivity of $\Phi,\Phi'$, positivity of $A'$ from (3.13), strict increase of $A$, the endpoint limits (0.8), and the location of the unique roots $A=-1/3$ and $A=1$ by bisection. It verifies the threshold: $A=-1/3$ has a root exactly for $\alpha<3/4$; at $\alpha=3/4$, $\kappa<0$ and its limit $-4/21$; for $\alpha>3/4$, $\kappa<0$ on the grid. It also checks the asymptotic coefficients (0.9) on representative orders, the signs of $D_m$ after $t_{\rm ph}$ for several $\rho_{m0}>0$, the endpoint signs of $\rho_{m0}^{\rm req}$, and the decrease of $S_{\rm tot}$ near $T$ for several $\sigma_0\ge0$.
3. **Classical limit.** It checks symbolically and numerically that at $\alpha=1$, with $q=Qt/T$, one has $A\equiv0$, $w_{\rm eff}\equiv0$, $\rho_{m0}^{\rm req}=Q^2/(6\pi GT^2)$ (the archived Friedmann constraint) and $D_m\equiv0$ exactly at that density.

The exact symbolic identities and the analytic proof are primary; the numerical checks are a deterministic consistency record, not a substitute for the proof.

---

## 6. Limitations and open directions

- **Fixed background only.** All statements concern the archived exact Caputo–FLRW dust profile with $\alpha\in(1/2,1)$ and fixed endpoints $q(0)=0,q(T)=Q$. Other fractional actions, different weights, added radiation or $\Lambda$, or different boundary conditions are outside this result. The value $\alpha=1$ is included only as the classical endpoint/limit; the archived theorem itself assumes $\alpha<1$.
- **Apparent horizon, not event or particle horizon.** We use the flat-FLRW apparent horizon $R_A=1/H$ and the Akbar–Cai/Misner–Sharp definitions. We make no claim about event-horizon thermodynamics, which is different in a decelerating/accelerating fractional history, nor about quantum or microscopic entropy.
- **Entropy law assumption.** Corollary 4.4 assumes an isentropic comoving dust entropy density $\sigma=\sigma_0/a^3$. This is the standard adiabatic dust scaling; if a different non-equilibrium entropy production law is postulated, the total-entropy conclusion would have to be revisited, although the horizon entropy alone already returns to zero.
- **No claim of physical viability or uniqueness.** The result is a consistency/no-go theorem: the archived Caputo model cannot simultaneously have its exact dust profile, Bekenstein–Hawking area entropy, and the standard apparent-horizon first law with positive dust. It does not assert that no alternative fractional cosmological model or modified entropy law could do so.
- **No literature-priority claim.** The classical first-law formalism is Akbar–Cai's; the endpoint expansion is the archive's; the monotonicity lemma, exact effective EOS/surface-gravity identities, factorized defect and no-go conclusions are what is proved here.
