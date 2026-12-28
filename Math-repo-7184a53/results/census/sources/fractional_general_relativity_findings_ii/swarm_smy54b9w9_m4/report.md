# Sharp rotation and shear thresholds in the fractional Raychaudhuri equation

**Member:** m4 (swarm `smy54b9w9`)  
**Direction:** GR3 — variable-curvature / rotation-shear thresholds for the proper-time Caputo Raychaudhuri model  
**Status:** one narrow complete theorem (with explicit constants) plus deterministic numerical verification.

## Abstract

We settle the rotation/shear-threshold open point of Part II of the fractional
general-relativity findings volume for the controlled constant-scalar class of
the proper-time Caputo Raychaudhuri equation.  For every fractional order
$0<\alpha\le 1$ and every initially converging congruence ($\theta_0<0$), the
competition between rotation, shear, timelike Ricci curvature and expansion has
an **exact sharp threshold that is independent of both $\alpha$ and the
fractional length scale $\ell$**:

$$
\omega_{\mathrm{crit}}^2
   \;=\; \sigma_{\mu\nu}\sigma^{\mu\nu}
       +\frac{1}{2}R_{\mu\nu}u^\mu u^\nu
       +\frac{\theta_0^2}{6}.
$$

Below this rotation strength the maximal solution blows up to $-\infty$ in
finite proper time; above it the expansion exists globally and remains trapped
in an explicit window; at equality the congruence is an exact stationary
fractional solution $\theta(\tau)\equiv\theta_0$.  Equivalently we obtain the
sharp critical shear, the sharp critical initial expansion, and an explicit
blow-up-time bound that strictly generalises the archived rotation-free bound.

---

## 1. The model and the constant-scalar class

Let $\gamma$ be a timelike curve parametrised by proper time $\tau$ and let
$u^\mu$ be the tangent of a smooth timelike geodesic congruence with expansion
$\theta$, shear $\sigma_{\mu\nu}$ and rotation $\omega_{\mu\nu}$.  In the
proper-time Caputo deformation introduced in Part II of
`fractional_general_relativity_findings.tex` (there equation
(p2:eq:fracray)), for a scale $\ell>0$ and fractional order $0<\alpha\le1$,

$$
{}^C D_{0+}^{\alpha}\theta
  = \ell^{\,1-\alpha}\left(
      -\frac{\theta^2}{3}
      -2\sigma_{\mu\nu}\sigma^{\mu\nu}
      +2\omega_{\mu\nu}\omega^{\mu\nu}
      -R_{\mu\nu}u^\mu u^\nu
    \right).
\tag{1}
$$

Recall that for $0<\alpha<1$ the Caputo derivative is

$$
{}^C D_{0+}^{\alpha}f(\tau)
   =\frac{1}{\Gamma(1-\alpha)}
      \int_0^\tau (\tau-s)^{-\alpha}f'(s)\,ds,
\tag{2}
$$

and for $\alpha=1$ it is the ordinary derivative.  Introduce the dimensionless
variables of Part II,

$$
x=\frac{\tau}{\ell},\qquad
\Theta=\ell\theta,\qquad
\Sigma_{\mu\nu}=\ell\sigma_{\mu\nu},\qquad
\Omega_{\mu\nu}=\ell\omega_{\mu\nu},\qquad
\kappa_R=\ell^2 R_{\mu\nu}u^\mu u^\nu .
\tag{3}
$$

Then (1) becomes the dimensionless equation

$$
{}^C D_{0+}^{\alpha}\Theta(x)
   =-\frac{\Theta^2}{3}
     -2\Sigma_{\mu\nu}\Sigma^{\mu\nu}
     +2\Omega_{\mu\nu}\Omega^{\mu\nu}
     -\kappa_R .
\tag{4}
$$

**Constant-scalar class.**  We analyse (4) on the class in which the three
scalars

$$
S^2:=\Sigma_{\mu\nu}\Sigma^{\mu\nu}\ge0,\qquad
W^2:=\Omega_{\mu\nu}\Omega^{\mu\nu}\ge0,\qquad
K:=\kappa_R\in\mathbb R
\tag{5}
$$

are constants (independently of $x$) on the interval of existence.  Define

$$
C:=3\bigl(2W^2-2S^2-K\bigr).
\tag{6}
$$

Then (4) is the scalar fractional Riccati equation

$$
{}^C D_{0+}^{\alpha}\Theta
   =\frac{C-\Theta^2}{3},
   \qquad \Theta(0)=\Theta_0 .
\tag{7}
$$

In physical variables $C=3\ell^2(2\omega_{\mu\nu}\omega^{\mu\nu}
-2\sigma_{\mu\nu}\sigma^{\mu\nu}-R_{\mu\nu}u^\mu u^\nu)$ and
$\Theta_0=\ell\theta_0$.

---

## 2. Main theorem

### Theorem 1 (sharp rotation–shear dichotomy)

Let $0<\alpha\le1$, let $\Theta$ be the maximal solution of (7) in the
constant-scalar class (5), and assume the congruence is initially converging:
$\Theta_0<0$.  Put

$$
u_0:=-\Theta_0>0,\qquad
C:=3(2W^2-2S^2-K),\qquad
C_+:=\max(C,0),\qquad
c_0:=1-\frac{C_+}{u_0^2}\in(0,1].
\tag{8}
$$

Then exactly one of the following three alternatives holds.

1. **Finite-time focusing (blow-up).**  If $C<u_0^2$, the maximal existence
   time $x_{\max}\in(0,\infty)$ is finite, $\Theta(x)\to-\infty$ as
   $x\uparrow x_{\max}$, and
   $$
   x_{\max}\ \le\
   T_*:=\left(
     \frac{3\,\Gamma(2\alpha)}
          {c_0\,\Gamma(\alpha)\,u_0}
     \right)^{1/\alpha}.
   \tag{9}
   $$
   In physical proper time $\tau_{\max}=\ell x_{\max}\le \ell T_*$.

2. **Exact stationary fractional solution.**  If $C=u_0^2$, then
   $$
   \Theta(x)\equiv\Theta_0=-u_0=-\sqrt C\qquad\text{for all }x\ge0.
   \tag{10}
   $$
   Thus in particular $C>0$ in this case, and no finite-time focusing occurs.

3. **Global non-focusing (rotation dominated).**  If $C>u_0^2$, then
   $\Theta$ exists on $[0,\infty)$ and remains trapped:
   $$
   -\sqrt C<\Theta(x)<\sqrt C\qquad\text{for all }x\ge0.
   \tag{11}
   $$

At $\alpha=1$ the same trichotomy holds for the classical Riccati equation,
with $T_*=3/(c_0u_0)$ in (9).

**Remark 2.1 (archived rotation-free case).**  With $\omega_{\mu\nu}=0$ one has
$C=-3(2S^2+K)$.  If in addition $K\ge0$ and $S^2\ge0$, then $C\le0<u_0^2$, so
Theorem 1 gives finite-time blow-up for every initially converging congruence
with $c_0=1$ and the bound (9) reduces exactly to the archived bound of Part II
Theorem 4.2.  Theorem 1 therefore extends, rather than repeats, that result:
rotation can now prevent blow-up, and the critical amount is exact.

### Corollary 1 (critical rotation, shear and initial expansion)

Let $\theta_0<0$, and let
$s^2:=\sigma_{\mu\nu}\sigma^{\mu\nu}\ge0$,
$w^2:=\omega_{\mu\nu}\omega^{\mu\nu}\ge0$,
$R:=R_{\mu\nu}u^\mu u^\nu\in\mathbb R$ be constants on the existence interval.

1. **Critical rotation.**  Define
   $$
   w_{\mathrm{crit}}^2:=s^2+\frac{R}{2}+\frac{\theta_0^2}{6}.
   \tag{12}
   $$
   Then the fractional congruence has finite-time negative blow-up if
   $w^2<w_{\mathrm{crit}}^2$, is the exact stationary solution
   $\theta(\tau)\equiv\theta_0$ if $w^2=w_{\mathrm{crit}}^2$, and exists
   globally with $|\ell\,\theta(x\ell)|<\sqrt C$ if
   $w^2>w_{\mathrm{crit}}^2$.  The threshold is independent of $\alpha$ and
   $\ell$.

2. **Critical shear.**  Define
   $$
   s_{\mathrm{crit}}^2:=w^2-\frac{R}{2}-\frac{\theta_0^2}{6}.
   \tag{13}
   $$
   Then finite-time focusing occurs if $s^2>s_{\mathrm{crit}}^2$, stationary
   expansion occurs if $s^2=s_{\mathrm{crit}}^2$, and global non-focusing
   occurs if $s^2<s_{\mathrm{crit}}^2$.

3. **Critical initial expansion for $C>0$.**  If $C>0$, then
   $\Theta_0=-\sqrt C$ is the sharp threshold: finite-time blow-up for
   $\Theta_0<-\sqrt C$, stationary expansion for $\Theta_0=-\sqrt C$, and
   global existence for every $\Theta_0>-\sqrt C$.

### Corollary 2 (explicit stationary fractional congruence)

For every $0<\alpha\le1$ and every $\ell>0$, if
$\omega_{\mu\nu}\omega^{\mu\nu}=s^2+R/2+\theta_0^2/6$ throughout a
congruence with constant scalar invariants, then

$$
\theta(\tau)\equiv\theta_0
\tag{14}
$$

satisfies the fractional Raychaudhuri equation (1) exactly, because the Caputo
derivative of a constant vanishes while the right-hand side of (1) is
identically zero.

---

## 3. Proofs

### Lemma 1 (strict order preservation for Caputo equations)

Let $0<\alpha<1$, let $T>0$, and let $F:[0,T]\times\mathbb R\to\mathbb R$ be
continuous.  Suppose $u,v\in C^1[0,T]$ solve

$$
{}^C D_{0+}^{\alpha}u(t)=F(t,u(t)),\qquad
{}^C D_{0+}^{\alpha}v(t)=F(t,v(t)),
\qquad 0<t\le T,
\tag{15}
$$

and assume $u(0)>v(0)$.  Then $u(t)>v(t)$ for every $t\in(0,T]$.

**Proof.**  Suppose not.  Set $w:=u-v$.  By continuity, $w(0)>0$, and the
first contact time

$$
t_0:=\inf\{\,t\in(0,T]: w(t)\le0\,\}
$$

is positive, with $w(t)>0$ on $[0,t_0)$ and $w(t_0)=0$.  Since $w\in C^1[0,T]$,
we may integrate by parts in the Caputo integral at $t_0$:

$$
\begin{aligned}
{}^C D_{0+}^{\alpha}w(t_0)
 &=\frac{1}{\Gamma(1-\alpha)}
   \int_0^{t_0}(t_0-s)^{-\alpha}w'(s)\,ds \\
 &=\frac{1}{\Gamma(1-\alpha)}
   \left(
     -w(0)\,t_0^{-\alpha}
     -\alpha\int_0^{t_0}w(s)(t_0-s)^{-\alpha-1}\,ds
   \right)<0 .
\end{aligned}
\tag{16}
$$

Here the upper boundary term is zero because $w(t_0)=0$ and
$w(s)=O(t_0-s)$, and the remaining two terms are strictly negative because
$w(0)>0$ and $w(s)>0$ on $(0,t_0)$.  On the other hand, subtracting the two
equations (15) at $t_0$ gives

$$
{}^C D_{0+}^{\alpha}w(t_0)
   =F(t_0,u(t_0))-F(t_0,v(t_0))=0,
\tag{17}
$$

because $u(t_0)=v(t_0)$.  This contradicts (16).  $\square$

For $\alpha=1$, strict order preservation is the classical ODE comparison
principle (or follows from uniqueness of the scalar IVP: two solutions
starting at different values cannot meet at a finite time).

### Lemma 2 (constants)

For every constant $c$ and every $0<\alpha\le1$, ${}^C D_{0+}^{\alpha}c=0$.
Hence a constant $\Theta\equiv c$ solves (7) if and only if $c^2=C$.
In particular, when $C\ge0$, the two constants $\Theta\equiv\pm\sqrt C$ are
exact solutions of (7).

### Lemma 3 (imported Caputo blow-up barrier)

We use the barrier lemma proved in Part II (Lemma 4.1 of
`fractional_general_relativity_findings.tex`), which we state here for
reference and do not reprove.  If $0<\alpha<1$, $c>0$, and $u\ge0$ is
continuous on $[0,T)$ with continuous Caputo derivative, $u(0)=u_0>0$, and

$$
{}^C D_{0+}^{\alpha}u(t)\ge c\,u(t)^2\qquad(0<t<T),
\tag{18}
$$

then $u$ cannot remain finite up to

$$
\left(\frac{\Gamma(2\alpha)}
           {c\,\Gamma(\alpha)\,u_0}\right)^{1/\alpha}.
\tag{19}
$$

More precisely, $u(t)\to+\infty$ as $t\uparrow T_1$ for some
$T_1\le(\Gamma(2\alpha)/(c\Gamma(\alpha)u_0))^{1/\alpha}$.  At $\alpha=1$
the identical statement is the elementary Riccati comparison bound.

### Proof of Theorem 1

Throughout the proof, solutions of (7) are classical Caputo solutions; since
$F(\Theta)=(C-\Theta^2)/3$ is $C^1$, they are $C^1[0,T]$ on their interval of
existence and satisfy the standard Volterra existence–uniqueness and
continuation theorem for fractional initial-value problems.

#### Case 1: $C<u_0^2$

Set $u:=-\Theta$.  Then $u(0)=u_0>0$ and, by linearity of the Caputo
derivative,

$$
{}^C D_{0+}^{\alpha}u
   =-\frac{C-\Theta^2}{3}
   =\frac{u^2-C}{3}.
\tag{20}
$$

We first show $u(x)\ge u_0>0$ on the existence interval.

- If $C\le0$, then $u^2-C>0$ for every real $u$, so
  ${}^C D_{0+}^{\alpha}u>0$.  Integrating the Caputo equation from $0$,

  $$
  u(x)=u_0+\frac{1}{\Gamma(\alpha)}
       \int_0^x(x-s)^{\alpha-1}\frac{u(s)^2-C}{3}\,ds\ge u_0 .
  \tag{21}
  $$

- If $C>0$ and $C<u_0^2$, then $u_0>\sqrt C$.  By Lemma 2 the constant
  $v\equiv\sqrt C$ is a solution of (20).  Lemma 1 applied to $u$ and $v$
  gives $u(x)>\sqrt C$ on the existence interval, hence
  $u^2-C>0$ and again (21) gives $u(x)\ge u_0$.

Consequently, in all subcases $u(x)\ge u_0>0$.  For $u\ge u_0$, the inclusion
$C\mapsto C_+=\max(C,0)$ gives

$$
u^2-C\ge c_0 u^2,\qquad c_0=1-\frac{C_+}{u_0^2}\in(0,1],
\tag{22}
$$

because for $C\le0$ one has $u^2-C\ge u^2=c_0u^2$, while for $0<C<u_0^2$ one
has $u^2-C\ge u^2(1-C/u_0^2)$.  Therefore

$$
{}^C D_{0+}^{\alpha}u
   \ge \frac{c_0}{3}\,u^2 .
\tag{23}
$$

Lemma 3 with $c=c_0/3$ yields finite-time blow-up with
$T_*=(3\Gamma(2\alpha)/(c_0\Gamma(\alpha)u_0))^{1/\alpha}$.  Since
$\Theta=-u$, the expansion $\Theta\to-\infty$.  At $\alpha=1$ the same
calculation gives $u'\ge(c_0/3)u^2$ and $T_*\le3/(c_0u_0)$.

#### Case 2: $C=u_0^2$

Then $C>0$ and $\Theta_0=-u_0=-\sqrt C$.  By Lemma 2 the constant
$\Theta(x)\equiv-\sqrt C$ solves (7).  Uniqueness of the Caputo initial-value
problem (locally Lipschitz right-hand side) gives (10).  Hence the solution
exists globally and no blow-up occurs.

#### Case 3: $C>u_0^2$

Then $C>0$ and $u_0<\sqrt C$, so
$-\sqrt C<\Theta_0<0<\sqrt C$.  The constants
$\Theta_\pm\equiv\pm\sqrt C$ solve (7) by Lemma 2.  Applying Lemma 1 twice,

$$
\Theta_0>-\sqrt C\ \Longrightarrow\ \Theta(x)>-\sqrt C,
\qquad
\Theta_0<\sqrt C\ \Longrightarrow\ \Theta(x)<\sqrt C
\tag{24}
$$

on the maximal existence interval.  Thus $|\Theta(x)|<\sqrt C$.  A maximal
Caputo solution that stays bounded cannot terminate at a finite time (standard
Volterra continuation: boundedness of $\Theta$ makes the forcing
$(C-\Theta^2)/3$ bounded, so the integral representation extends across any
finite endpoint).  Therefore the solution is global and (11) holds. $\square$

### Proof of Corollary 1

Substituting (6) into $C\gtrless u_0^2$ gives

$$
C-u_0^2
 =3(2W^2-2S^2-K)-\Theta_0^2
 =6\ell^2\left(
     \omega_{\mu\nu}\omega^{\mu\nu}
     -\sigma_{\mu\nu}\sigma^{\mu\nu}
     -\frac{R}{2}
     -\frac{\theta_0^2}{6}
   \right),
\tag{25}
$$

using $\Theta_0=\ell\theta_0$, $W^2=\ell^2w^2$, $S^2=\ell^2s^2$,
$K=\ell^2R$.  Thus $C<u_0^2$, $C=u_0^2$, $C>u_0^2$ are exactly the three
rotation alternatives of (12).  The shear alternatives follow by rearranging
(25) in $s^2$.  The initial-expansion statement follows from the cases of
Theorem 1: if $C>0$ and $\Theta_0=-\sqrt C$, Case 2 applies; if
$\Theta_0<-\sqrt C$ then $u_0=\sqrt{-\Theta_0}>\sqrt C$ and Case 1 applies;
if $\Theta_0>-\sqrt C$ then either $|\Theta_0|<\sqrt C$, where strict
comparison with both constants $\Theta_\pm\equiv\pm\sqrt C$ (Lemma 1)
traps the solution and gives global existence, or $\Theta_0\ge\sqrt C$:
for $\Theta_0>\sqrt C$ comparison with $\Theta_+\equiv\sqrt C$ gives
$\Theta>\sqrt C$, and ${}^C D_{0+}^{\alpha}\Theta=(C-\Theta^2)/3<0$
gives $\Theta\le\Theta_0$, hence global existence; $\Theta_0=\sqrt C$
is the constant solution.  Corollary 2 is immediate from
Lemma 2. $\square$

---

## 4. Relation to prior results and what is new

- The proper-time fractional Raychaudhuri model (1) and its dimensionless form
  (4) are taken from Part II (equation (p2:eq:fracray)) of the volume; they are
  not derived here from an action.
- Lemma 3 is the archived barrier Lemma 4.1 of Part II and is imported, not
  reproved.
- Part II Theorem 4.2 proves finite-time focusing when $\omega_{\mu\nu}=0$,
  Riccati nonnegative and initial expansion negative.  The present theorem
  determines the exact rotation threshold for all constant shear and Ricci
  values, proves the existence of exact stationary fractional congruences at
  equality, proves global non-focusing above threshold, and gives the
  quantitative blow-up bound (9) with the new factor
  $c_0=1-\max(C,0)/u_0^2$.
- A notable outcome is that the critical rotation/shear coefficient is
  independent of the fractional order $\alpha$ and of the scale $\ell$, while
  the transient dynamics and the blow-up time depend on both.  This sharpens
  the fractional versus classical comparison in the open point on rotation and
  shear thresholds.

---

## 5. Deterministic numerical verification

The script `verify.py` (Python 3, NumPy/SymPy/mpmath) performs the following
deterministic checks; its saved output is `verification_output.txt` and ends in
`ALL CHECKS PASSED`.

1. Symbolic verification of the equality of the dimensionless and physical
   forms of $C$, of
   $C-\Theta_0^2=6\ell^2(\omega^2-\omega_{\mathrm{crit}}^2)$ with
   $\omega_{\mathrm{crit}}^2=\sigma^2+R/2+\theta_0^2/6$, and of the shear
   form.
2. Numerical confirmation of the first-crossing sign identity (16) for
   $w(t)=1-t/T$ at $\alpha=0.35,0.6,0.85$.
3. Exact residual-zero check of the constant threshold solution
   $\Theta\equiv-\sqrt C$ for $\alpha=0.25,0.5,0.75,0.9,1$.
4. Implicit L1 product-integration solutions of (7) for the transformed
   equation (20), with grid sizes $N=4000$ (blow-up), $N=5000$ (global
   trapping, $T=30$) and $N=2000$ (stationary):
   - below threshold $u_0=1$, $C\in\{-1,0,0.5,0.9\}$, all five orders blow up
     at the first grid time with $|u|>4$, and every observed time is strictly
     below the rigorous bound (9);
   - above threshold $C=1.05$ and $C=2$, all orders remain in
     $|\Theta|<\sqrt C$ up to $T=30$ (numerically within $2\times10^{-5}$);
   - at threshold $C=1$, all orders reproduce $\Theta\equiv-1$ to better than
     $10^{-9}$.
5. Comparison at $\alpha=1$ of the classical exact blow-up time with the
   barrier bound (9) for $C\in\{-1,0,0.5,0.9\}$; the inequality $T_*\ge T_{\rm exact}$
   holds in all cases, with equality in the Riccati case $C=0$.
6. Numerical strict order preservation for two close initial data
   $u_0=1.01$ versus $u_0=0.99$ at $\alpha=0.5$, $C=0.5$.

---

## 6. Limitations and open points

1. **Constant-scalar class only.**  Theorem 1 assumes that
   $\Sigma_{\mu\nu}\Sigma^{\mu\nu}$,
   $\Omega_{\mu\nu}\Omega^{\mu\nu}$ and $\kappa_R$ are constant on the
   existence interval.  Time-dependent shear/rotation invariants would require
   a genuinely non-autonomous Caputo comparison theory; the threshold (12) is
   not claimed for that case.
2. **Kinematic model.**  Equation (1) is a controlled fractional deformation
   of the Raychaudhuri equation, not a consequence of a covariant fractional
   field equation or Bianchi identities; see the corresponding open point of
   Part II.
3. **Non-converging initial data with $C<0$.**  The theorem covers all
   initially converging data and all $\Theta_0$ when $C\ge0$.  The case
   $C<0$ with $\Theta_0\ge0$ is not needed for the focusing threshold and is
   left unclassified here.
4. **Base-point dependence.**  As proved in Part II, the Caputo base point
   $\tau=0$ is extra structure for $\alpha\ne1$.  The stationary solution at
   equality is insensitive to that choice because its derivative vanishes
   identically, but transient thresholds remain tied to the chosen initial
   slice.
5. **No literature-priority claim.**  The result is a self-contained theorem
   about the stated controlled model.

---

## 7. Sources and provenance

See `sources.md` for the separation between classical background, archived
results of the original GR swarm, and new material proved in this report.
