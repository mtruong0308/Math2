# Scalar-field fractional FLRW minisuperspace: exact Noether defect and weighted-action no-go

**Member:** m6 (swarm `smy567602`)  
**Direction:** P6, scalar-field extension of the weighted fractional FLRW minisuperspace obstruction.  
**Status:** complete, self-contained report of the result proved and verified in this run. No claim of literature priority is made.

---

## 0. Scope and relation to prior material

The archived report `smy3iinmw/m6` (volume I, Part IV, Theorem 2) considered the gauge-fixed flat FLRW minisuperspace with a single scale variable and a positive time weight \(w(t)\). It proved that if \(w\) is nonconstant, the lapse constraint and the scale-factor Euler–Lagrange equation are incompatible for a nonstatic solution with nonzero total potential. Its open point 2 asks:

> Perfect fluids with additional velocity degrees of freedom (scalar fields) may evade the single-function potential assumption in Theorem 2; a full analysis needs the coupled lapse, scale, and scalar equations with the broken Noether identity included.

This report settles that open point in the same weighted-action arena, and in fact adds a quantitative exact identity for the failure of the Noether/Bianchi identity. The new results are:

1. the coupled lapse–scale–scalar Euler–Lagrange equations for a homogeneous canonical scalar field \(\phi(t)\) with an arbitrary \(C^2\) minisuperspace potential \(V(q,\phi)\);
2. the **exact broken Noether identity**
   \[
   \dot C+2\frac{w'}{w}C
   =-2\frac{w'}{w}V(q,\phi),
   \tag{0.1}
   \]
   where \(C=0\) is the lapse (Hamiltonian) constraint and the identity holds on every solution of the scale and scalar equations;
3. the **sharp no-go**: if the lapse constraint \(C=0\) holds identically, then
   \[
   w'(t)\,V(q(t),\phi(t))=0
   \tag{0.2}
   \]
   pointwise. In particular, a strictly positive total potential \(V>0\) forces \(w'=0\): no nonconstant weight, including the fractional power weights \(t^{\alpha-1}\) or \((T-t)^{\alpha-1}\) with \(0<\alpha<1\), admits a solution with the lapse constraint. This holds for arbitrary scalar potential \(U(\phi)\), so the scalar velocity degree does **not** evade the obstruction;
4. **sharpness and complete exceptional classification**: when \(V\equiv0\), the obstruction disappears. All local solutions with nonconstant scalar velocity are classified explicitly via a Bernoulli equation, and explicit nonconstant-weight solutions are exhibited for \(w=e^{\lambda t}\), \(w=t^\beta\), and the fractional-integral weight \(w=(T-t)^{\alpha-1}/\Gamma(\alpha)\).

We do not re-prove the one-function Theorem 2 or the Caputo trace threshold of the archive; the scalar-free case reduces to the algebra of Theorem 2 and is recovered as a special case.

---

## 1. Conventions and the reduced weighted action

Set \(c=1\). Consider a spatially flat FLRW metric on a three-torus \(\mathbb T^3\) of coordinate volume \(V_0\):
\[
ds^2=-N(t)^2\,dt^2+a(t)^2\,\delta_{ij}\,dx^i dx^j,
\qquad i,j=1,2,3,
\tag{1.1}
\]
with \(N(t)>0\) and \(a(t)>0\). Introduce
\[
q:=a^{3/2}>0,\qquad
A:=\frac{3V_0}{8\pi G},\qquad
B:=\frac{4A}{9}=\frac{V_0}{6\pi G}>0.
\tag{1.2}
\]
The Einstein–Hilbert plus cosmological-constant action, after dropping the Gibbons–Hawking–York boundary term, is
\[
S_{g+\Lambda}
=\int dt\left[-A\,a\,\frac{\dot a^2}{N}-V_0\rho_\Lambda N a^3\right],
\qquad
\rho_\Lambda:=\frac{\Lambda}{8\pi G}.
\tag{1.3}
\]
A homogeneous canonical scalar field \(\phi(t)\) with potential \(U(\phi)\), and pressureless dust of conserved comoving mass \(V_0\rho_{m0}\), contribute
\[
S_{\phi+\mathrm{dust}}
=\int dt\left[\frac{V_0}{2}a^3\frac{\dot\phi^2}{N}
                    -V_0 N\bigl(a^3 U(\phi)+\rho_{m0}\bigr)\right].
\tag{1.4}
\]
Using \(a\dot a^2=\tfrac49\dot q^2\) and \(a^3=q^2\), and allowing a positive time weight \(w(t)\), define
\[
V(q,\phi):=V_0\left[q^2\bigl(\rho_\Lambda+U(\phi)\bigr)+\rho_{m0}\right],
\tag{1.5}
\]
and the weighted minisuperspace action
\[
\boxed{\;
S_w[N,q,\phi]
=\int_{t_0}^{t_1} w(t)\left[
-\frac{B\dot q^{\,2}}{N}
+\frac{V_0}{2}\,q^2\frac{\dot\phi^{\,2}}{N}
-N\,V(q,\phi)
\right]dt .
\;}
\tag{1.6}
\]
Here \(w\in C^1(I)\) is strictly positive on an interval \(I\), \(q>0\), \(q,\phi\in C^2(I)\), and \(V\in C^2((0,\infty)\times\mathbb R)\). We shall also write
\[
x(t):=\frac{w'(t)}{w(t)} .
\tag{1.7}
\]

**Fractional weights.** The choices used in fractional-integral actions are \(w(t)=t^{\alpha-1}/\Gamma(\alpha)\) or \(w(t)=(T-t)^{\alpha-1}/\Gamma(\alpha)\), \(0<\alpha<1\), for which
\[
\frac{w'}w=\frac{\alpha-1}{t}\quad\text{or}\quad
\frac{w'}w=\frac{1-\alpha}{T-t},
\tag{1.8}
\]
respectively. Both are nonconstant for \(0<\alpha<1\) and vanish only at the local limit \(\alpha=1\). The gamma factor is inessential to the equations of motion, but we keep it to identify the Riemann–Liouville fractional-integral weight. Indeed, for \(0<\alpha<1\), the left Riemann–Liouville fractional integral of the minisuperspace Lagrangian is \(I_{0+}^{\alpha}L(T)=\frac1{\Gamma(\alpha)}\int_0^T(T-t)^{\alpha-1}L(t)\,dt\), so the weight \(w(t)=(T-t)^{\alpha-1}/\Gamma(\alpha)\) is precisely the fractional-action weight of order \(\alpha\). The first variation of this weighted action gives (2.4)–(2.5); Theorem 2 below therefore applies directly to this fractional-action formulation.

---

## 2. Coupled lapse, scale, and scalar equations

We vary (1.6) with respect to \(N\), \(q\), and \(\phi\), and then use the lapse-fixing gauge \(N=1\) (as in the archived Theorem 2). Put
\[
v:=\dot q,\qquad u:=\dot\phi,\qquad
a_q:=\ddot q,\qquad a_\phi:=\ddot\phi .
\tag{2.1}
\]

### 2.1 Lapse equation

Since \(N\) has no derivative in (1.6),
\[
\frac{\delta S_w}{\delta N}
=w(t)\left[
\frac{B\dot q^{\,2}}{N^2}
-\frac{V_0}{2}q^2\frac{\dot\phi^{\,2}}{N^2}
-V(q,\phi)\right]=0.
\tag{2.2}
\]
Because \(w>0\), the lapse constraint at \(N=1\) is
\[
\boxed{\;
C:=B v^2-\frac{V_0}{2}q^2u^2-V(q,\phi)=0.
\;}
\tag{2.3}
\]
In the scalar-free case \(\phi=\mathrm{const}\) this reduces to \(B\dot q^2=V(q)\), i.e. the Friedmann constraint (after multiplying back, \(3H^2=8\pi G(\rho_\Lambda+\rho_{m0}/a^3+U)\)).

### 2.2 Scale equation

At \(N=1\),
\[
L=w(t)\left[-Bv^2+\frac{V_0}{2}q^2u^2-V(q,\phi)\right].
\]
The Euler–Lagrange equation \(\partial L/\partial q-\frac{d}{dt}(\partial L/\partial v)=0\) is
\[
w\left[V_0 q u^2-V_q\right]+2B\left(w'v+w a_q\right)=0.
\]
Dividing by \(w>0\):
\[
\boxed{\;
2B\,a_q+V_0 q u^2-V_q+2B\,x\,v=0,
\;}
\tag{2.4}
\]
where \(V_q:=\partial V/\partial q\) and \(x=w'/w\). Equivalently,
\[
2B\,a_q=V_q-V_0 q u^2-2B x v.
\tag{2.4'}
\]

### 2.3 Scalar equation

Similarly,
\[
\frac{\partial L}{\partial\phi}=-wV_\phi,\qquad
\frac{\partial L}{\partial u}=V_0w q^2u,
\]
and
\[
\frac{d}{dt}\left(V_0w q^2u\right)
=V_0\left[w'q^2u+2w q v u+w q^2a_\phi\right].
\]
The Euler–Lagrange equation \(\partial L/\partial\phi-\frac{d}{dt}(\partial L/\partial u)=0\), divided by \(V_0w q^2\) (\(q>0\)), gives
\[
\boxed{\;
a_\phi+2\frac{v}{q}u+x\,u+\frac{V_\phi}{V_0q^2}=0,
\;}
\tag{2.5}
\]
i.e.
\[
a_\phi=-2\frac{v}{q}u-xu-\frac{V_\phi}{V_0q^2}.
\tag{2.5'}
\]
When \(w=1\) (\(x=0\)), equations (2.4)–(2.5) are the standard gauge-fixed Einstein–scalar minisuperspace equations.

---

## 3. Exact broken Noether identity

### Proposition 1 (Noether defect)

Let \(w\in C^1(I)\), \(w>0\), \(q,\phi\in C^2(I)\), \(q>0\), \(V\in C^2\), and suppose the scale and scalar equations (2.4), (2.5) hold on \(I\). Define \(C\) by (2.3). Then
\[
\dot C
=x\left(V_0q^2u^2-2Bv^2\right)
=-2x\,(C+V).
\tag{3.1}
\]
Equivalently,
\[
\boxed{\;
\dot C+2x\,C=-2x\,V(q,\phi).
\;}
\tag{3.2}
\]

**Proof.** Differentiate (2.3):
\[
\dot C
=2Bv\,a_q-V_0q v u^2-V_0q^2u\,a_\phi-V_qv-V_\phi u.
\]
Substitute \(2B a_q=V_q-V_0q u^2-2B x v\) from (2.4') and \(a_\phi=-2(v/q)u-xu-V_\phi/(V_0q^2)\) from (2.5'):
\[
\begin{aligned}
\dot C
&=\left(V_qv-V_0q v u^2-2B x v^2\right)
  -V_0q v u^2
  -V_0q^2u\left(-2\frac vq u-xu-\frac{V_\phi}{V_0q^2}\right)
  -V_qv-V_\phi u\\
&=V_qv-V_0q v u^2-2B x v^2
  -V_0q v u^2
  +2V_0q v u^2+V_0q^2 x u^2+V_\phi u
  -V_qv-V_\phi u\\
&=x\left(V_0q^2u^2-2Bv^2\right).
\end{aligned}
\]
Since
\[
C+V=Bv^2-\frac{V_0}{2}q^2u^2
\quad\Longrightarrow\quad
V_0q^2u^2-2Bv^2=-2(C+V),
\]
equation (3.1) follows, and (3.1) rearranges to (3.2). \(\square\)

### Corollary 1 (Classical Noether conservation)

If \(w\) is constant (\(x=0\)), then every solution of (2.4)–(2.5) satisfies \(\dot C=0\): the Hamiltonian constraint is automatically preserved. This is the standard second-Noether/Bianchi identity of the reparametrization-invariant Einstein–scalar minisuperspace. A nonconstant weight produces the exact source term \(-2xV\) in (3.2).

---

## 4. Main theorem: scalar field does not evade the weighted no-go

### Theorem 2 (weighted-action no-go with a scalar field)

Assume \(w\in C^1(I)\), \(w>0\), \(q,\phi\in C^2(I)\), \(q>0\), \(V\in C^2\), and let \((q,\phi)\) solve (2.4), (2.5) together with the lapse constraint \(C=0\) everywhere on \(I\). Then
\[
\boxed{\;
w'(t)\,V(q(t),\phi(t))=0
\qquad\text{for every }t\in I.
\;}
\tag{4.1}
\]
Equivalently,
\[
\operatorname{supp}(w')\subseteq
\{\,t\in I:V(q(t),\phi(t))=0\,\}.
\tag{4.2}
\]
In particular:

1. **Strictly positive total potential.** If \(V(q(t),\phi(t))\neq0\) for every \(t\in I\), then \(w'=0\) on \(I\), i.e. \(w\) is constant. Hence no nonconstant weight admits a solution satisfying the lapse constraint together with the scale and scalar equations.
2. **Standard energy-positivity case.** For \(V(q,\phi)=V_0[q^2(\rho_\Lambda+U(\phi))+\rho_{m0}]\) with \(V_0,q>0\), if \(\rho_\Lambda\ge0\), \(U(\phi)\ge0\), \(\rho_{m0}\ge0\), and \(V(q(t),\phi(t))\) does not vanish identically on \(I\), then \(V>0\) at every \(t\) where at least one of \(\rho_\Lambda\), \(\rho_{m0}\), \(U(\phi(t))\) is positive; in particular if \(V>0\) on \(I\) then \(w\) must be constant. Thus adding an arbitrary nonnegative scalar potential and a scalar velocity degree does **not** evade the obstruction.
3. **Fractional weights.** For the fractional-integral weights
   \[
   w(t)=\frac{t^{\alpha-1}}{\Gamma(\alpha)}
   \quad\text{or}\quad
   w(t)=\frac{(T-t)^{\alpha-1}}{\Gamma(\alpha)},
   \qquad 0<\alpha<1,
   \tag{4.3}
   \]
   one has \(x=(\alpha-1)/t\neq0\) or \(x=(1-\alpha)/(T-t)\neq0\) on the interior of the interval. Hence any solution satisfying all three equations must obey
   \[
   V(q(t),\phi(t))=0
   \quad\text{identically.}
   \tag{4.4}
   \]
   At \(\alpha=1\), \(w\equiv1/\Gamma(1)=1\), \(x=0\), and the obstruction disappears.
4. **Sign-changing potentials.** If \(V\) is allowed to take both signs, \(w\) can vary only on the set where the total potential vanishes; on every connected component of \(\{V(q(t),\phi(t))\neq0\}\), \(w\) is constant.

**Proof.** Since \(C=0\) identically, \(\dot C=0\). Proposition 1 gives
\[
0=\dot C=-2x(C+V)=-2xV.
\]
Because \(w>0\) on \(I\), \(x=w'/w\) is defined everywhere, and \(w'V=0\) follows. The stated consequences are immediate:
1. if \(V\neq0\) everywhere then \(w'=0\);
2. for nonnegative \(\rho_\Lambda,U,\rho_{m0}\) the three summands \(V_0q^2\rho_\Lambda\), \(V_0q^2U(\phi)\), \(V_0\rho_{m0}\) are nonnegative, and if not all vanish then their sum is strictly positive;
3. substitute (1.8);
4. pointwise support statement.
\(\square\)

**Dimensional constants.** Restoring the definitions,
\[
\gamma:=\sqrt{\frac{V_0}{2B}}=\sqrt{3\pi G}.
\tag{4.5}
\]
The combination \(\gamma\phi\) is dimensionless in natural units and appears in the exceptional solutions below.

---

## 5. Sharpness: exact \(V=0\) solutions with nonconstant weights

The hypothesis \(V>0\) in Theorem 2 cannot be removed. When the total minisuperspace potential vanishes identically, the constraint and both Euler–Lagrange equations are consistent with arbitrary positive \(C^1\) weights. We classify all such solutions locally.

### Proposition 3 (free-kinetic solutions, \(V\equiv0\))

Assume \(V\equiv0\) on the region of \((q,\phi)\) under consideration, and let \(w\in C^1(I)\), \(w>0\), \(q,\phi\in C^2(I)\), \(q>0\). Then:

1. **Constant scalar branch.** If \(u=\dot\phi\equiv0\), then \(C=0\) gives \(Bv^2=0\), so \(v=0\) and \(q\equiv q_0>0\); the scale and scalar equations reduce to \(V_q=V_\phi=0\), which hold automatically when \(V\equiv0\). Thus any positive weight \(w\) and any constants \(q_0>0,\phi_0\) give a static solution.
2. **Nonconstant scalar branch.** Suppose \(u\not\equiv0\). Pick \(\varepsilon\in\{+1,-1\}\) and write \(\gamma=\sqrt{V_0/(2B)}>0\). Then \(C=0\) forces
   \[
   v=\varepsilon\gamma q u,\qquad
   q(t)=q_0\,e^{\varepsilon\gamma(\phi(t)-\phi_0)},\qquad q_0>0,
   \tag{5.1}
   \]
   and \(u=\dot\phi\) satisfies the Bernoulli equation
   \[
   u'+x\,u+2\varepsilon\gamma\,u^2=0.
   \tag{5.2}
   \]
   Conversely, any \(C^2\) solution of (5.2) on an interval where \(u\neq0\), together with (5.1), solves (2.4), (2.5), and \(C=0\).
3. **Explicit general integral.** Put \(z:=1/u\). Equation (5.2) is equivalent to the linear equation
   \[
   z'-x\,z=2\varepsilon\gamma.
   \tag{5.3}
   \]
   Since \(x=w'/w\), with an arbitrary reference point \(t_0\in I\) and constant \(C_1=z(t_0)/w(t_0)\),
   \[
   z(t)=w(t)\left[C_1+2\varepsilon\gamma\int_{t_0}^{t}\frac{ds}{w(s)}\right],
   \tag{5.4}
   \]
   on any interval where \(z(t)\neq0\), and
   \[
   u(t)=\frac{1}{z(t)},\qquad
   \phi(t)=\phi_0+\int_{t_0}^{t}u(s)\,ds,\qquad
   q(t)=q_0\,e^{\varepsilon\gamma(\phi(t)-\phi_0)}.
   \tag{5.5}
   \]
   This is the general local solution of the \(V=0\) system with \(u\neq0\).

**Proof.** With \(V\equiv0\), equation (2.3) becomes
\[
Bv^2-\frac{V_0}{2}q^2u^2=0.
\]
If \(u\not\equiv0\), on any interval where \(u\neq0\) we may write \(v/(qu)=\varepsilon\sqrt{V_0/(2B)}=\varepsilon\gamma\); this is (5.1), and solving \(q'/q=\varepsilon\gamma\phi'\) gives \(q=q_0e^{\varepsilon\gamma(\phi-\phi_0)}\).

Substituting \(V=V_\phi=0\) and (5.1) into (2.5') gives
\[
a_\phi=-2\frac{v}{q}u-xu=-2\varepsilon\gamma u^2-xu,
\]
i.e. \(u'+xu+2\varepsilon\gamma u^2=0\). For \(V=0\), equation (2.4') reads
\[
2B a_q=-V_0q u^2-2B x v.
\]
Differentiate \(v=\varepsilon\gamma q u\):
\[
a_q=\varepsilon\gamma(vu+q a_\phi)
=\gamma^2q u^2+\varepsilon\gamma q a_\phi
=\gamma^2q u^2+\varepsilon\gamma q\left(-2\varepsilon\gamma u^2-xu\right)
=-\gamma^2q u^2-\varepsilon\gamma q x u.
\]
Since \(2B\gamma^2=V_0\), this gives
\[
2B a_q=-2B\gamma^2q u^2-2B\varepsilon\gamma q x u
=-V_0q u^2-2B x v,
\]
which is exactly (2.4') with the sign already absorbed (\(v=\varepsilon\gamma qu\)). Thus (2.4) is automatic once (5.1) and (5.2) hold.

For \(z=1/u\),
\[
z'=-\frac{u'}{u^2}
=\frac{xu+2\varepsilon\gamma u^2}{u^2}
=xz+2\varepsilon\gamma,
\]
which is (5.3). The integrating factor for \(z'-xz=2\varepsilon\gamma\) is \(1/w\), because \((z/w)'=(z'-xz)/w=2\varepsilon\gamma/w\). Integrating gives (5.4). \(\square\)

### 5.1 Smooth exponential-weight counterexample

Take any \(\lambda\neq0\) and \(w(t)=e^{\lambda t}\). Then \(x=\lambda\), and
\[
q(t)=q_0e^{-\lambda t/2},\qquad
\phi(t)=\phi_0-\frac{\lambda}{2\gamma}\,t,
\quad t\in I,
\tag{5.6}
\]
with \(q_0>0\), solves the \(V=0\) system exactly. Indeed \(u=-\lambda/(2\gamma)\) is the constant solution of \(u'+\lambda u+2\gamma u^2=0\) (with \(\varepsilon=+1\)), and \(v=-\lambda q/2=\gamma qu\). All quantities are smooth and positive on any compact interval. This shows that a smooth nonconstant weight is perfectly admissible when \(V\equiv0\).

### 5.2 Fractional-power counterexample

Let \(0<\alpha<1\) and take the fractional-integral weight
\[
w(t)=\frac{(T-t)^{\alpha-1}}{\Gamma(\alpha)},\qquad \beta:=\alpha-1\in(-1,0).
\tag{5.7}
\]
Set
\[
p:=\frac{1-\beta}{2}=1-\frac{\alpha}{2}\in\left(\frac12,1\right),
\tag{5.8}
\]
and, for \(q_0>0\), \(\phi_0\in\mathbb R\),
\[
q(t)=q_0(T-t)^p,\qquad
\phi(t)=\phi_0-\frac{p}{\gamma}\ln(T-t),\qquad
t\in[0,T).
\tag{5.9}
\]
Then
\[
u=\dot\phi=\frac{p}{\gamma(T-t)},\qquad
v=\dot q=-\frac{p\,q}{T-t}=-\gamma q u,
\]
so \(\varepsilon=-1\), and
\[
x=\frac{w'}w=-\frac{\beta}{T-t}=\frac{1-\alpha}{T-t}\neq0.
\]
Moreover
\[
u'+xu+2\varepsilon\gamma u^2
=-\frac{p}{\gamma(T-t)^2}
-\frac{\beta p}{\gamma(T-t)^2}
-\frac{2p^2}{\gamma(T-t)^2}
=\frac{p}{\gamma(T-t)^2}\bigl[-1-\beta-2p\bigr]=0
\]
because \(2p=1-\beta\). The constraint is
\[
Bv^2=B\frac{p^2q^2}{(T-t)^2}
=\frac{V_0}{2}\frac{p^2q^2}{\gamma^2(T-t)^2}
=\frac{V_0}{2}q^2u^2,
\]
and the scale equation also holds by the general proof (or directly). Thus (5.9) is an exact solution with nonconstant fractional weight. Analogously, for \(w(t)=t^\beta/\Gamma(\beta+1)\) on \((0,T]\), the same formulas with \((T-t)\) replaced by \(t\), \(q=q_0t^p\), \(\phi=\phi_0+(p/\gamma)\ln t\) give an exact solution. These examples show that the positivity hypothesis \(V>0\) in Theorem 2 is genuinely sharp.

---

## 6. Verification

The deterministic script `verify.py` (Python 3 with `sympy` and `mpmath`) performs 68 checks; its saved output is `verification_output.txt`, ending with `ALL CHECKS PASSED`. It checks:

1. the symbolic Euler–Lagrange coefficient identities (2.4), (2.5) and the exact residual (3.1)–(3.2), including the scalar-free reduction;
2. the algebraic decomposition of \(V(q,\phi)\) and sample positivity checks for nonnegative \(\rho_\Lambda,U,\rho_{m0}\);
3. symbolic residuals of all exact \(V=0\) solutions for \(w=e^{\lambda t}\), \(w=t^\beta\), \(w=(T-t)^\beta\), and the Bernoulli reduction \(u=1/z\);
4. high-precision numerical residuals (60 decimal digits) of the exponential and fractional-weight solutions for \(\alpha=0.25,0.5,0.75,0.9\), all below \(10^{-30}\);
5. an independent RK4 integration of the positive-potential system with \(V(q,\phi)=q^2+1\), \(w=e^{\lambda t}\), initial constraint \(C(0)=0\): the constraint is driven away from zero, and the numerical value agrees with the integral formula following from (3.2) to better than \(10^{-9}\);
6. the fractional-weight formula \(x=(1-\alpha)/(T-t)\), its positivity for \(0<\alpha<1\), and the local limit \(x=0\) at \(\alpha=1\).

Representative output from `verification_output.txt`:

- symbolic residual of (3.1): `0`; all exact-solution residuals: `0`;
- exponential solution max residual: \(1.556\times10^{-61}\);
- fractional weight \(\alpha=0.25\) max residual: \(2.489\times10^{-60}\);
- ODE check: \(C(T)=-3.20059841\) numerically versus \(-3.20059841\) from the broken-identity integral; central finite-difference check of \(\dot C=-2x(C+V)\) matches to \(10^{-6}\);
- all 68 checks passed with exit status 0.

---

## 7. Scope, limitations, and what is not claimed

- The result is a minisuperspace statement for a spatially flat FLRW three-torus, one homogeneous canonical scalar field, and the weighted action (1.6), i.e. the weighted-action arena of the archived Theorem 2. It is not a statement about general inhomogeneous spacetimes.
- The lapse is varied at general \(N\), and the gauge \(N=1\) is imposed after the lapse variation, exactly as in the archived one-function theorem. We do not claim a generally covariant nonlocal action or a full Hamiltonian analysis of a nonlocal Caputo kinetic term.
- The weight \(w(t)\) includes the Riemann–Liouville fractional-integral weights \(t^{\alpha-1}\) and \((T-t)^{\alpha-1}\) for \(0<\alpha<1\). The report does not solve the fully nonlocal coupled Caputo boundary-value problem with scalar field; the obstruction proved here is the exact local Noether defect of the weighted action.
- The exceptional \(V\equiv0\) solutions are real and explicitly constructed; thus the no-go needs the positive-total-potential hypothesis. If \(V\) is sign-changing, the theorem only gives the support statement (4.2), not nonexistence of solutions on the zero set.
- No physical viability, stability, quantum Wheeler–DeWitt, or literature-priority claim is made.
