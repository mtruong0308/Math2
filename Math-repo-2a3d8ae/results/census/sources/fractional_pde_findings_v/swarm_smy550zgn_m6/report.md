# Nonlinear orbital instability of focusing fractional cubic NLS plane waves on the circle for $\alpha>1$

**Member:** `m6` (swarm `smy550zgn`, direction `d10`; target PDE8 / Part VIII open points (1) and (4), focusing case).
**Files of this directory:** `report.md` (this file, complete proof), `sources.md` (separation of archived, classical and new material), `verify.py`, `verify_output.txt` (deterministic tests, output ending in `ALL CHECKS PASSED`).

---

## 0. Statement of the new theorem

Let $\mathbb T_{2\pi}=\mathbb R/(2\pi\mathbb Z)$ and $\alpha>1$. For
$u=\sum_{n\in\mathbb Z}\widehat u_ne^{inx}$ set
\[
  \widehat{A_\alpha u}_n=|n|^\alpha\widehat u_n .
\]
Consider the **focusing** cubic space-fractional NLS on $\mathbb T_{2\pi}$,
\[
  i\,\partial_tu=A_\alpha u-|u|^2u .
\tag{0.1}
\]
For $A>0$ the plane wave
\[
  u_A(t,x):=A\,e^{\,i(x-\omega t)},\qquad \omega:=1-A^2,
\tag{0.2}
\]
is an exact solution of (0.1), since $i\,\partial_tu_A=\omega u_A$ and
$(A_\alpha-|\cdot|^2)u_A=(1-A^2)u_A$.

Define, for $m\ge 1$,
\[
  S_m:=|1+m|^\alpha+|1-m|^\alpha-2 .
\tag{0.3}
\]
In particular
\[
  S_1=2^\alpha-2,\qquad S_2=3^\alpha-1 .
\tag{0.4}
\]

**Theorem 1 (nonlinear orbital instability in the focusing regime).**
Assume
\[
  \alpha>1,\qquad 2^\alpha-2<4A^2<3^\alpha-1 .
\tag{0.5}
\]
Put
\[
  \gamma:=\frac12\sqrt{(2^\alpha-2)\bigl(4A^2-(2^\alpha-2)\bigr)}>0 .
\tag{0.6}
\]
Let $s=2$ and use the Fourier Sobolev norm
$\|f\|_{H^2}^2=\sum_{n\in\mathbb Z}(1+n^2)^2|\widehat f_n|^2$.
There exists a constant $\varepsilon=\varepsilon(\alpha,A)>0$ (given explicitly through the escape lemma of §5) such that for every $\delta>0$ there is an initial datum
$u_0\in H^2(\mathbb T_{2\pi})$ with
\[
  \mathcal M(u_0):=\int_0^{2\pi}|u_0(x)|^2\,dx=2\pi A^2,
  \qquad
  \inf_{\theta\in\mathbb R}\|u_0-e^{i\theta}Ae^{ix}\|_{H^2}<\delta ,
\tag{0.7}
\]
whose maximal forward solution $u(t)$ of (0.1) reaches, at some finite $t>0$,
\[
  \inf_{\theta\in\mathbb R}
  \bigl\|u(t)-e^{i\theta}u_A(t,\cdot)\bigr\|_{H^2}>\varepsilon .
\tag{0.8}
\]
The same conclusion holds for the carrier $k=-1$ (replace $x$ by $-x$).

Thus condition (0.5) describes a nonempty open set of focusing plane waves
($S_1<4A^2<S_2$), and on the exact mass shell (0.7), modulo the global phase,
the linear instability of the pair $m=\pm1$ is genuine nonlinearly. The proof works for every Sobolev space $H^s$, $s>\frac12$; we state and prove it in the algebra $H^2$.

**What is new relative to the archive.** The archived reports settled the linear spectrum and the linear focusing threshold (Theorem 5 of `smy4zvbn2/m2`) and proved nonlinear orbital instability for the *defocusing* sign with $0<\alpha<1$, $|k|=1$ (`smy53rnyl/m2`). The focusing nonlinear problem, $\alpha>1$, the carrier $k$ with $|k|\ge2$, and $\alpha>2$ were explicitly left open there. Theorem 1 settles the focusing case in the one-unstable-pair window (0.5). It does not treat the borderline $4A^2=S_1$ or the multi-mode unstable range $4A^2\ge S_2$ (see §7).

---

## 1. Notation, pair coordinates, and imported facts

### 1.1 Fourier conventions and the Sobolev algebra

For $f\in L^2(\mathbb T_{2\pi})$ write
\[
  \widehat f_n=\frac1{2\pi}\int_0^{2\pi}f(x)e^{-inx}\,dx,\qquad
  f=\sum_{n\in\mathbb Z}\widehat f_ne^{inx},\qquad
  \int_0^{2\pi}|f|^2=2\pi\sum_{n\in\mathbb Z}|\widehat f_n|^2 .
\tag{1.1}
\]
For $s\ge0$, let $\|f\|_{H^s}^2=\sum_n(1+n^2)^s|\widehat f_n|^2$. Let
\[
  E_0:=\Big(\sum_{n\in\mathbb Z}\frac1{(1+n^2)^2}\Big)^{1/2},\qquad
  E_1:=\Big(\sum_{n\in\mathbb Z}\frac{n^2}{(1+n^2)^2}\Big)^{1/2},\qquad
  C_{\mathrm{alg}}:=6(E_0+E_1).
\tag{1.2}
\]
By Cauchy--Schwarz, $\|f\|_{L^\infty}\le E_0\|f\|_{H^2}$ and $\|f'\|_{L^\infty}\le E_1\|f\|_{H^2}$, hence
\[
  \|fg\|_{H^2}\le C_{\mathrm{alg}}\|f\|_{H^2}\|g\|_{H^2},\qquad
  \|\,|f|^2f\,\|_{H^2}\le C_{\mathrm{alg}}^2\|f\|_{H^2}^3 .
\tag{1.3}
\]
These explicit inequalities are those of the archived nonlinear report
(`smy53rnyl/m2`, §1.2); they are elementary for the $H^2$ Fourier norm.

Let
\[
  X:=\{w\in H^2(\mathbb T_{2\pi}):\widehat w_0=0\},\qquad
  \|w\|_{X}:=\|w\|_{H^2}=\Big(\sum_{m\ne0}(1+m^2)^2|\widehat w_m|^2\Big)^{1/2}.
\tag{1.4}
\]
For $w\in X$ write $a_m:=\widehat w_m$ ($m\ne0$). For $m\ge1$ introduce the pair
\[
  b_m:=a_m,\qquad c_m:=\overline{a_{-m}},\qquad
  v_m:=\binom{b_m}{c_m}\in\mathbb C^2 .
\tag{1.5}
\]
Then
\[
  \|w\|_X^2=\sum_{m\ge1}(1+m^2)^2\bigl(|b_m|^2+|c_m|^2\bigr).
\tag{1.6}
\]

### 1.2 Imported linear facts for $\alpha>1$

We use the following statements from the accepted linear report
`results/fractional_pde_findings_ii/swarm_smy4zvbn2_m2/report.md`
(they are also in Part VIII of `results/fractional_pde_findings.tex`).

* **(L1) Convexity and monotonicity.** For $\alpha>1$, $S_m>0$ for every $m\ne0$,
  $m\mapsto S_m$ is strictly increasing on $m\ge1$, and $S_m\to+\infty$
  (Lemma 1 of that report).
* **(L2) Pair equation.** With $k=1$, $A>0$, sign $\sigma\in\{+1,-1\}$,
  \[
    a_m^{(0)}:=|1+m|^\alpha-1,\qquad
    T_m:=a_m^{(0)}-a_{-m}^{(0)},\qquad
    S_m=a_m^{(0)}+a_{-m}^{(0)},
  \]
  the pair $v_m$ of the linearized equation satisfies
  \[
    i\dot v_m=M_mv_m,\qquad
    M_m=\begin{pmatrix}
      a_m^{(0)}+\sigma A^2 & \sigma A^2\\[1mm]
      -\sigma A^2 & -a_{-m}^{(0)}-\sigma A^2
    \end{pmatrix}\in M_2(\mathbb R).
  \tag{1.7}
  \]
  Its trace and discriminant are
  \[
    \operatorname{tr}M_m=T_m,\qquad
    \Delta_m:=(\operatorname{tr}M_m)^2-4\det M_m=S_m(S_m+4\sigma A^2).
  \tag{1.8}
  \]
  If $\Delta_m>0$, then $K_m:=(2M_m-T_mI)/\sqrt{\Delta_m}$ satisfies $K_m^2=I$ and
  \[
    e^{-iM_mt}=e^{-iT_mt/2}\bigl(\cos\theta_m\,I-i\sin\theta_m\,K_m\bigr),
    \qquad \theta_m=\frac{\sqrt{\Delta_m}}2\,t,
  \tag{1.9}
  \]
  and for real $M_m$ with $K_{m,12}=\beta_m$ one has
  \[
    \sup_{t\in\mathbb R}\|e^{-iM_mt}\|_{\mathbb C^2\to\mathbb C^2}
      =|\beta_m|+\sqrt{1+\beta_m^2}.
  \tag{1.10}
  \]
  Here $\|K_m\|$ and the matrix norm are the Euclidean ones on $\mathbb C^2$.
  (Lemma 2 of the linear report; finite-dimensional algebra.)

* **(L3) Exact focusing classification (linear level).** For $\alpha>1$,
  $k\in\mathbb Z$, $A>0$ and $\sigma=-1$:
  if $4A^2>S_m$ then the eigenvalues of $M_m$ are
  $\mu_\pm=T_m/2\pm\frac i2\sqrt{-\Delta_m}$; the time generator $B_m:=-iM_m$ has
  eigenvalues
  \[
    \lambda_m^\pm=\pm\gamma_m-\frac i2T_m,\qquad
    \gamma_m:=\frac12\sqrt{S_m(4A^2-S_m)}>0 .
  \tag{1.11}
  \]
  If $4A^2<S_m$ (so $\Delta_m>0$), then for every $t\in\mathbb R$
  \[
    \sup_{t\in\mathbb R}\|e^{-iM_mt}\|
      =\sqrt{\frac{S_m}{S_m-4A^2}} .
  \tag{1.12}
  \]
  These are immediate from (1.8)--(1.10) with $\sigma=-1$ and the algebra
  \[
    \frac{2A^2}{\sqrt{S(S-4A^2)}}+
    \sqrt{1+\frac{4A^4}{S(S-4A^2)}}
      =\sqrt{\frac{S}{S-4A^2}}\qquad(S>4A^2>0),
  \tag{1.13}
  \]
  because $S(S-4A^2)+4A^4=(S-2A^2)^2$ and $S-2A^2>0$.
  (Theorem 5 of the linear report.)

### 1.3 Imported nonlinear escape lemma

We use the following abstract result, which is Lemma 3.1 of the archived nonlinear
report `.ultramath/smy53rnyl/m2/report.md`. Its proof is a backward contraction
on an unstable graph followed by radial growth on that graph and uses only the
Banach-space structure; we state it in the real form needed here.

* **(E1) Escape lemma.** Let $X$ be a real Banach space, $S(t)$ a strongly
  continuous semigroup, $X=U\oplus Y$ closed $S(t)$-invariant subspaces with
  $U$ finite-dimensional. Suppose there are $\gamma>0$, $M\ge1$ such that
  $\|S(t)|_U\|=e^{\gamma t}$ for all $t\in\mathbb R$ and
  $\|S(t)|_Y\|\le M$ for $t\ge0$. Let $N$ be continuous near $0$ with
  $N(0)=0$ and
  \[
    \|N(x)\|\le L\|x\|^2,\qquad
    \|N(x)-N(z)\|\le L(\|x\|+\|z\|)\|x-z\|
  \]
  for small $x,z$. Assume mild solutions of $\dot x=Bx+N(x)$ exist locally,
  are unique, and extend until leaving every ball. Then there is
  $\varepsilon_0>0$ such that for every $\delta>0$ there exists $x_0$ with
  $\|x_0\|<\delta$ whose maximal forward mild solution satisfies
  $\|x(t)\|\ge\varepsilon_0$ at some finite $t>0$.

When $U$ is the complex scalar unstable line of our pair $m=1$, under the real
identification $U\simeq\mathbb C$ the operator $S(t)|_U$ is multiplication by
$e^{(\gamma-i\omega)t}$; its real operator norm is exactly $e^{\gamma t}$.
Every finite-dimensional subspace of a Banach space is complemented, so the
bounded projections $P_U,P_Y$ exist. Thus the archived proof applies verbatim.

### 1.4 Elementary modulation equivalence

For $h\in H^2$ let $T_1h:=e^{ix}h$. Then
$\widehat{T_1h}_n=\widehat h_{n-1}$, and
\[
  \frac{\|T_1h\|_{H^2}^2}{\|h\|_{H^2}^2}
  =\frac{\sum_m(1+(m+1)^2)^2|\widehat h_m|^2}
         {\sum_m(1+m^2)^2|\widehat h_m|^2}
\]
is a convex combination of
\[
  f(m)^2,\qquad f(m):=\frac{1+(m+1)^2}{1+m^2}
  =\frac{m^2+2m+2}{m^2+1}.
\tag{1.14}
\]
The identities
\[
  f(m)-\frac25=\frac{(3m+4)(m+2)}{5(m^2+1)}\ge0,\qquad
  \frac52-f(m)=\frac{(3m-1)(m-1)}{2(m^2+1)}\ge0
\tag{1.15}
\]
hold for every integer $m$ (the quadratic numerators are nonnegative on
$\mathbb Z$). Hence
\[
  \frac25\|h\|_{H^2}\le \|e^{ix}h\|_{H^2}\le \frac52\|h\|_{H^2},
  \qquad h\in H^2 .
\tag{1.16}
\]
This is elementary and repeats the archived bound of `smy53rnyl/m2` §4.4 for
later comparison of distances.

---

## 2. Linearization in the focusing regime

Put $u=e^{i(x-\omega t)}\psi$ with $\omega=1-A^2$ and write
$\psi=A+w$, $w=\sum_{m\in\mathbb Z}a_m(t)e^{imx}$. Equation (0.1) becomes
\[
  i\,\partial_tw
   =\big[(A_\alpha^{(1)}-1-A^2)w-A^2\bar w\big]
     -\big(Aw^2+2A|w|^2+|w|^2w\big),
\tag{2.1}
\]
where $A_\alpha^{(1)}$ is the Fourier multiplier $|1+n|^\alpha$.
On Fourier modes,
\[
  i\dot a_m
   =\big(|1+m|^\alpha-1-A^2\big)a_m-A^2\overline{a_{-m}}
     -(\widehat{F^{\mathrm{nl}}})_m,\qquad m\in\mathbb Z ,
\tag{2.2}
\]
where
\[
  F^{\mathrm{nl}}:=|A+w|^2(A+w)-A^3-A^2(2w+\bar w)
   =Aw^2+2A|w|^2+|w|^2w
\tag{2.3}
\]
is the nonlinear part of \(|A+w|^2(A+w)\); this identity is the Fourier form of (2.1).
In particular the linearized pair matrices are (1.7) with $\sigma=-1$:
\[
  M_m=\begin{pmatrix}
    |1+m|^\alpha-1-A^2 & -A^2\\[1mm]
    A^2 & -(|1-m|^\alpha-1-A^2)
  \end{pmatrix}.
\tag{2.4}
\]

**Proposition 2.1 (linear blocks under condition (0.5)).**
Assume $\alpha>1$ and $S_1<4A^2<S_2$, where $S_1=2^\alpha-2$, $S_2=3^\alpha-1$.
Then:
1. For $m=1$, $\Delta_1=S_1(S_1-4A^2)<0$. The matrix $B_1:=-iM_1$ has the two
   distinct eigenvalues
   \[
     \lambda_+=\gamma-i\,2^{\alpha-1},\qquad
     \lambda_-=-\gamma-i\,2^{\alpha-1},
     \qquad
     \gamma=\frac12\sqrt{S_1(4A^2-S_1)}>0 .
   \tag{2.5}
   \]
2. For every $m\ge2$, $S_m\ge S_2>4A^2$, hence $\Delta_m>0$, and
   \[
     \sup_{t\in\mathbb R}\|e^{-iM_mt}\|
       =\sqrt{\frac{S_m}{S_m-4A^2}}
       \le M:=\sqrt{\frac{S_2}{S_2-4A^2}}<\infty .
   \tag{2.6}
   \]

**Proof.** By (L1), $S_m$ is strictly increasing and $S_2=3^\alpha-1$.
Since $S_1<4A^2$, $\Delta_1=S_1(S_1-4A^2)<0$, so the eigenvalues of $M_1$ are
$T_1/2\pm\frac i2\sqrt{-\Delta_1}$ with $T_1=|2|^\alpha-|0|^\alpha=2^\alpha$;
multiplying by $-i$ gives (2.5). For $m\ge2$, $\Delta_m>0$, and (1.10)--(1.13)
with $\sigma=-1$ give (2.6); finally $S\mapsto S/(S-4A^2)$ is decreasing on
$(4A^2,\infty)$, so the maximum over $m\ge2$ is at $S_2$. $\square$

---

## 3. Mass- and phase-fixed reduction

The NLS (0.1) conserves mass: multiplying by $\bar u$, taking imaginary parts and
integrating over the circle gives
\[
  \frac d{dt}\int_0^{2\pi}|u|^2\,dx=2\operatorname{Re}\int_0^{2\pi}\bar u\,u_t\,dx=0
\]
because $\int\bar uA_\alpha u$ is real and $\int|u|^4$ is real. It is also
$U(1)$-equivariant.

Let $u$ be a solution with the same mass as $u_A$:
\[
  \sum_{n\in\mathbb Z}|\widehat\psi_n|^2=A^2
  \quad\Longleftrightarrow\quad
  \int_0^{2\pi}|u|^2\,dx=2\pi A^2.
\tag{3.1}
\]
Multiplying $\psi$ by a constant phase does not change the equation up to the
gauge term, so choose the unique phase multiple $\phi=e^{i\theta(t)}\psi$ with
\[
  \widehat\phi_0=\rho>0\quad\text{real}.
\tag{3.2}
\]
Write
\[
  \phi=\rho+\sum_{m\ne0}a_me^{imx},\qquad
  a_m:=\widehat\phi_m\quad(m\ne0).
\tag{3.3}
\]
so that (3.1) determines $\rho$ algebraically:
\[
  \rho(w)=\Big(A^2-\sum_{m\ne0}|a_m|^2\Big)^{1/2},\qquad
  w:=P_{\ne0}(\phi-A)\in X,\qquad \widehat w_m=a_m\ (m\ne0).
\tag{3.4}
\]
Here $c(w):=\rho(w)-A$. For $\|w\|_X\le A/2$ one has
\[
  \rho(w)\ge A\sqrt3/2>A/2,\qquad
  |c(w)|=\frac{\sum_{m\ne0}|a_m|^2}{A+\rho(w)}
        \le\frac{\|w\|_X^2}{A}.
\tag{3.5}
\]

Let $\theta'(t)=\nu(t)$. Since the equation is $U(1)$-equivariant, $\phi$
satisfies
\[
  i\phi_t=(A_\alpha^{(1)}-\omega)\phi-|\phi|^2\phi-\nu(t)\phi
  =(A_\alpha^{(1)}-1+A^2)\phi-|\phi|^2\phi-\nu(t)\phi .
\tag{3.6}
\]
Let $F(\phi):=|\phi|^2\phi=\phi^2\bar\phi$ and $F_n:=\widehat F(\phi)_n$. The
$n=0$ component of (3.6) is
\[
  i\dot\phi_0=A^2\phi_0-F_0-\nu\phi_0,\qquad \phi_0=\rho(w)\in\mathbb R .
\tag{3.7}
\]
Taking real parts determines the scalar gauge speed:
\[
  \nu(w)= A^2-\frac{\operatorname{Re}F_0}{\rho(w)} .
\tag{3.8}
\]
Indeed the real part of the right side of (3.7) is
$A^2\rho-\operatorname{Re}F_0-\nu\rho$, which must vanish.
The imaginary part of (3.7) then reads
\[
  \dot\rho=-\operatorname{Im}F_0 ;
\tag{3.9}
\]
this is consistent with differentiating (3.4), as checked in §3.1.

Put $\widetilde w:=\phi-A=w+c(w)$ (including the mean component $c(w)$). Then
\[
  F(\phi)=(A+\widetilde w)|A+\widetilde w|^2
   =A^3+A^2(2\widetilde w+\overline{\widetilde w})
     +A(\widetilde w^2+2|\widetilde w|^2)+|\widetilde w|^2\widetilde w .
\tag{3.10}
\]
For $m\ne0$, equation (3.6) becomes
\[
  i\dot a_m
   =\big(|1+m|^\alpha-1+A^2\big)a_m-F_m-\nu a_m .
\tag{3.11}
\]
Using (3.10) for the $m\ne0$ Fourier coefficient and defining
\[
  N(w):=-P_{\ne0}\Bigl[
      A(\widetilde w^2+2|\widetilde w|^2)+|\widetilde w|^2\widetilde w
      +\nu(w)\widetilde w\Bigr]\in X ,
\tag{3.12}
\]
we rewrite (3.11) as
\[
  i\dot a_m=\big(|1+m|^\alpha-1-A^2\big)a_m-A^2\overline{a_{-m}}+N_m(w),
  \qquad m\ne0 .
\tag{3.13}
\]
In pair coordinates (1.5), (3.13) is equivalent to
\[
  i\dot v_m=M_mv_m+\binom{N_m}{\overline{N_{-m}}},\qquad m\ge1,
\tag{3.14}
\]
with $M_m$ from (2.4) ($\sigma=-1$). Equivalently, on $X$,
\[
  \dot w=Bw+N(w),
\tag{3.15}
\]
where $B$ is the block-diagonal operator with blocks $-iM_m$ ($m\ge1$) and
$N:X\to X$ is given by (3.12).

### 3.1 Compatibility of (3.8)--(3.9) with the constraint (3.4)

Differentiating (3.4) gives
$2\rho\dot\rho+\sum_{m\ne0}2\operatorname{Re}(\bar a_m\dot a_m)=0$.
On the other hand, using (3.11) for $m\ne0$ and the identity
$\sum_{m\in\mathbb Z}\bar\phi_mF_m=\int_0^{2\pi}|\phi|^4\,dx\in\mathbb R$,
one obtains
\[
  \sum_{m\ne0}2\operatorname{Re}(\bar a_m\dot a_m)
   =2\rho\,\operatorname{Im}F_0 ,
\]
so $2\rho\dot\rho+2\rho\operatorname{Im}F_0=0$, i.e. (3.9). Thus the algebraic
constraint (3.4), the choice (3.8) and the $m\ne0$ equations form a closed
system; solving (3.15) with $N$ from (3.12) and then setting
$\phi:=\rho(w)+\sum_{m\ne0}a_me^{imx}$ produces a solution of (3.6) and hence
of (0.1). This is the focusing ($\sigma=-1$) version of the reduction of
`smy53rnyl/m2` §2.

---

## 4. The nonlinear remainder

**Lemma 4.1.** There exist $r_A>0$ and an explicit finite constant $L_A$,
depending only on $A$ and $C_{\mathrm{alg}}$, such that for all
$w,z\in X$ with $\|w\|_X,\|z\|_X\le r_A$,
\[
  \|N(w)\|_X\le L_A\|w\|_X^2,\qquad
  \|N(w)-N(z)\|_X
    \le L_A\bigl(\|w\|_X+\|z\|_X\bigr)\|w-z\|_X .
\tag{4.1}
\]
In particular $N(0)=0$ and $DN(0)=0$.

**Proof.** The proof is the same as that of Lemma 2.1 of `smy53rnyl/m2`,
because the only difference in (3.12) relative to the defocusing formula is the
sign of $\sigma$, and every estimate below uses $|\sigma|=1$. We record the
bounds.

Take $r\le r_A:=\min\{1,A/2\}$ and $\|w\|_X\le r$. Then (3.5) gives
$\rho\ge A/2$, $|c|\le r^2/A$, and
$\|\widetilde w\|_{H^2}\le\|w\|_X+|c|\le 2r$ (writing
$\|w\|_X\ge\|w\|_{L^2}$). From (3.10),
\[
  F_0=A^3+3A^2c+A[(\widetilde w^2)_0+2(|\widetilde w|^2)_0]
      +(|\widetilde w|^2\widetilde w)_0,
\]
while $A^2\rho=A^3+A^2c$. Hence, using (1.3),
\[
  |F_0-A^2\rho|\le C_0r^2,\qquad
  C_0:=2A+12AC_{\mathrm{alg}}+8C_{\mathrm{alg}}^2 .
\tag{4.2}
\]
Therefore (3.8) gives
\[
  |\nu(w)|=\frac{|F_0-A^2\rho|}{\rho}
    \le\frac{2C_0}{A}r^2=:L_\nu r^2 .
\tag{4.3}
\]
Finally, (3.12) and (1.3) yield
\[
  \|N(w)\|_X
   \le 12AC_{\mathrm{alg}}r^2+8C_{\mathrm{alg}}^2r^2+2L_\nu r^2
   =:L_0r^2 .
\tag{4.4}
\]
Since $N$ is a polynomial of degree at most three in $(w,\bar w,\rho(w))$ and
$\rho(w)$ is analytic on $\|w\|_X\le r_A$ (with denominator
$A+\rho\ge3A/2$), differentiation on the ball gives the second inequality with,
for instance,
\[
  L_A:=100\bigl(1+A+C_{\mathrm{alg}}+L_\nu\bigr)^4 ,
\tag{4.5}
\]
which is more than sufficient for both bounds in (4.1). $\square$

---

## 5. Verification of the escape hypotheses

Assume (0.5). The linear part $B$ of (3.15) acts on the pair decomposition
(1.5)--(1.6) by the blocks $-iM_m$, $m\ge1$, and defines a strongly continuous
semigroup $S(t)$ on $X$ by
\[
  S(t)((v_m)_{m\ge1}):=\bigl(e^{-iM_mt}v_m\bigr)_{m\ge1}.
\tag{5.1}
\]
Strong continuity follows from dominated convergence: by Proposition 2.1 the
block norms are uniformly bounded for all $m\ge1$ and $t\in\mathbb R$, and for
each $m$ one has $e^{-iM_mt}\to I$ as $t\to0$, so
$\|S(t)w-w\|_X\to0$ for every $w\in X$ by the weighted-$\ell^2$
dominated-convergence theorem.

By Proposition 2.1, $B_1$ has the two distinct eigenvalues
$\lambda_+=\gamma-i2^{\alpha-1}$ and $\lambda_-=-\gamma-i2^{\alpha-1}$.
Let
\[
  U:=\text{the (real two-dimensional, one complex-dimensional) eigenspace of
    $B_1$ for }\lambda_+,
\]
\[
  V_-:=\text{the eigenspace of $B_1$ for }\lambda_-,
  \qquad
  Y:=V_-\oplus\bigoplus_{m\ge2}\mathbb C^2 ,
\tag{5.2}
\]
where the infinite sum uses the pair norm (1.6). Then $X=U\oplus Y$ is an
orthogonal (hence closed) $S(t)$-invariant decomposition in the pair
coordinates. On $U$,
\[
  S(t)|_U=e^{\lambda_+t},\qquad
  \|S(t)|_U\|=e^{\gamma t}\quad(t\in\mathbb R).
\tag{5.3}
\]
On $V_-$, $\|S(t)|_{V_-}\|=e^{-\gamma t}\le1$ for $t\ge0$; on each pair
$m\ge2$, (2.6) gives $\|e^{-iM_mt}\|\le M$. Therefore
\[
  \|S(t)|_Y\|\le M\qquad(t\ge0),
\tag{5.4}
\]
with the scalar weights $(1+m^2)^2$ unchanged by each pair block. Thus
hypotheses of the escape lemma (E1) hold.

By Lemma 4.1, $N$ satisfies the quadratic bound and local Lipschitz property in
(E1). Local mild solutions of (3.15) exist and are unique by the standard
Picard contraction on a ball: on a bounded ball $\|w\|_X\le R$, $N$ is
Lipschitz with constant $2L_AR$ and $\sup_{0\le t\le T_0}\|S(t)\|<\infty$;
hence the mild fixed-point equation
$w(t)=S(t)w_0+\int_0^tS(t-s)N(w(s))\,ds$ has a unique local solution, which
extends until its norm leaves every bounded ball. (This is the same argument as
in `smy53rnyl/m2` §4.2, with the same uniform bound (5.4).)

Applying (E1) to (3.15) gives a constant $\varepsilon_0>0$ such that for every
$\delta_0>0$ there exists $w_0\in X$ with $\|w_0\|_X<\delta_0$ whose maximal
forward solution satisfies
\[
  \|w(t_*)\|_X\ge\varepsilon_0
  \quad\text{for some finite }t_*>0 .
\tag{5.5}
\]

---

## 6. Lifting back: proof of Theorem 1

Let $w_0$ be as in (5.5) (chosen later sufficiently small) and let $w(t)$ be
the corresponding solution of (3.15). Define
\[
  \phi(t,x):=\rho(w(t))+\sum_{m\ne0}a_m(t)e^{imx},\qquad
  \nu(t):=\nu(w(t))=A^2-\frac{\operatorname{Re}F_0(\phi(t))}{\rho(w(t))},
\tag{6.1}
\]
\[
  \theta(t):=\int_0^t\nu(s)\,ds,\qquad
  \psi(t,x):=e^{-i\theta(t)}\phi(t,x),
\tag{6.2}
\]
\[
  u(t,x):=e^{i(x-\omega t)}\psi(t,x)=e^{i(x-(1-A^2)t)}e^{-i\theta(t)}\phi(t,x).
\tag{6.3}
\]
By §3 and §3.1, $u$ solves (0.1) with initial datum
$u_0(x)=e^{ix}\phi(w_0)(x)$, and its mass is
\[
  \frac1{2\pi}\mathcal M(u(t))
   =\rho(w(t))^2+\sum_{m\ne0}|a_m(t)|^2=A^2
  \qquad\text{for all }t,
\tag{6.4}
\]
so (0.7) holds exactly.

It remains to convert (5.5) into the physical distance (0.8). Since
$u(t)=e^{i(x-\omega t)}e^{-i\theta(t)}\phi(t)$ and
$u_A(t)=e^{i(x-\omega t)}A$, the scalar factor $e^{-i\omega t}$ is an
$H^2$-isometry and the arbitrary phase absorbs $e^{-i\theta(t)}$, so
\[
  \inf_{\theta\in\mathbb R}
  \bigl\|u(t)-e^{i\theta}u_A(t,\cdot)\bigr\|_{H^2}
  =\inf_{\vartheta\in\mathbb R}
  \bigl\|e^{ix}\bigl(\phi(t)-e^{i\vartheta}A\bigr)\bigr\|_{H^2}.
\tag{6.5}
\]
Put
\[
  D_0(w)^2:=\inf_{\vartheta\in\mathbb R}
    \bigl\|\phi_w-e^{i\vartheta}A\bigr\|_{H^2}^2,\qquad
  \phi_w:=\rho(w)+\sum_{m\ne0}a_me^{imx} .
\]
Since $\rho(w)>0$ is real,
\[
  D_0(w)^2=|\rho(w)-A|^2+\sum_{m\ne0}|a_m|^2
    =|\rho(w)-A|^2+\|w\|_X^2 .
\tag{6.6}
\]
(Indeed the minimum over $\vartheta$ of $|\rho-Ae^{i\vartheta}|^2+\|w\|_X^2$
is attained at $e^{i\vartheta}=1$.) By (1.16), (6.5)--(6.6),
\[
  \frac25\,D_0(w(t))
  \le
  \inf_{\theta\in\mathbb R}
  \bigl\|u(t)-e^{i\theta}u_A(t,\cdot)\bigr\|_{H^2}
  \le \frac52\,D_0(w(t)) .
\tag{6.7}
\]
At $t=t_*$, (5.5) and (6.6) yield $D_0(w(t_*))\ge\|w(t_*)\|_X\ge\varepsilon_0$,
so
\[
  \inf_{\theta\in\mathbb R}
  \bigl\|u(t_*)-e^{i\theta}u_A(t_*,\cdot)\bigr\|_{H^2}
  \ge\frac25\varepsilon_0>\frac15\varepsilon_0 .
\tag{6.8}
\]
Take $\varepsilon:=\frac15\varepsilon_0$; this proves (0.8).

At time $0$,
\[
  \inf_{\theta}\|u_0-e^{i\theta}Ae^{ix}\|_{H^2}
   =\inf_{\vartheta}\|e^{ix}(\phi_{w_0}-e^{i\vartheta}A)\|_{H^2}
   \le\frac52D_0(w_0).
\tag{6.9}
\]
By (3.5),
$|\rho(w_0)-A|=|c(w_0)|\le\|w_0\|_X^2/A\le\|w_0\|_X$ for small $w_0$,
hence $D_0(w_0)\le\sqrt2\,\|w_0\|_X\to0$ as $w_0\to0$. Given $\delta>0$,
take $\delta_0>0$ in (5.5) so small that $\frac52\sqrt2\,\delta_0<\delta$;
then (0.7) holds. This completes the proof of Theorem 1. $\square$

**Remark 6.1 (explicitness).** The quantities $\gamma$, $S_1$, $S_2$, $M$,
$C_{\mathrm{alg}}$, $L_A$, and the modulation constants $\frac25,\frac52$ are
all explicit. The escape radius $\varepsilon_0$ is also an explicit function of
these constants through the contraction in (E1): one may take
$\eta=\gamma/4$, $\rho>0$ with $K\rho\le\frac14$ and
$2K\rho\le\frac12$, where $K=\widetilde L((\gamma-2\eta)^{-1}+M/(2\eta))$ and
$\widetilde L$ is the Lipschitz constant of $N$ times the projection norm; then
$r_{\rm esc}<\min\{\rho,\gamma/(2C_R)\}$ with $C_R=4\|P_U\|L_A$ gives
$\varepsilon_0=r_{\rm esc}/\|P_U\|$ and $\varepsilon=\varepsilon_0/5$. We do
not optimize these constants.

---

## 7. Numerical corroboration and scope

`verify.py` is deterministic (fixed parameters, fixed grids, fixed RK4 step) and
ends with `ALL CHECKS PASSED`. It checks:

1. **Symbolic identities.** The trace/discriminant identity
   $\Delta_m=S_m(S_m-4A^2)$ for the focusing pair matrix (2.4), the
   Cayley--Hamilton identity $(2M_m-T_mI)^2=\Delta_mI$, the collapse (1.13),
   and the factorizations (1.15).
2. **Linear blocks.** For four parameter sets $(\alpha,A)$ satisfying (0.5)
   ($\alpha=1.2,1.5,2.0,3.0$), it verifies $S_1<4A^2<S_2$, monotonicity of
   $S_m$, the eigenvalue formula (2.5), the pair-block norms (2.6) against
   numerical matrix exponentials, and the uniform bound $M=\sqrt{S_2/(S_2-4A^2)}$.
3. **Reduction and remainder.** It verifies the algebraic constraint (3.4),
   the gauge formula (3.8), the compatibility identity (3.9)--(3.11), the
   formula (3.12) for $N(w)$ against the direct Fourier residual, the quadratic
   scaling $\|N(rw)\|/\|rw\|^2=O(1)$ as $r\to0$, and the modulation bounds
   (1.16).
4. **Nonlinear growth.** A fixed-step RK4 integration of the Galerkin
   truncation of (3.15) initialized along the unstable eigenvector grows in
   $H^2$ from $O(10^{-4})$ to $O(1)$ by a finite time, with the early growth
   rate agreeing with $\gamma$ to better than $0.2\%$, while respecting the
   mass constraint.
5. At several sample values of $(\alpha,A)$ the script prints the certified
   unstable eigenvalue and threshold data.

**Scope and open points.** (i) The theorem is stated for the one-unstable-pair
window $S_1<4A^2<S_2$; the multi-mode unstable regime $4A^2\ge S_2$ requires
the same escape argument with the higher-dimensional unstable space
$U=\bigoplus_{4A^2>S_m}U_m$ and is not carried out here. (ii) The borderline
$4A^2=S_1$, where $M_1$ is a Jordan block, is not treated. (iii) No threshold
statement at $4A^2=S_1$ (nonlinear stability below/at threshold) is claimed;
the theorem proves instability only in the open hyperbolic region (0.5). (iv)
Carriers $|k|\ge2$ and the fractional orders $\alpha>2$ are left open here
although the same method should apply. (v) No literature-priority claim is
made.

---

## 8. Provenance

* Member `m6`, swarm `smy550zgn`, direction `d10` (target PDE8).
* Archived linear inputs: `results/fractional_pde_findings_ii/swarm_smy4zvbn2_m2/report.md`
  (Theorem 5 focusing linear classification; Lemmas 1--4); Part VIII of
  `results/fractional_pde_findings.tex`.
* Archived nonlinear template: `.ultramath/smy53rnyl/m2/report.md` (accepted
  defocusing $0<\alpha<1$ theorem, mass/phase section and abstract escape
  Lemma 3.1).
* Classical ingredients: Fourier series, Sobolev algebra bounds, mass
  conservation, Cayley--Hamilton and $2\times2$ matrix exponentials, Picard
  local well-posedness, elementary convexity of $|x|^\alpha$ for $\alpha>1$.
* New in this report: the focusing ($\sigma=-1$) mass/phase reduction and
  remainder estimates, Proposition 2.1 in the one-unstable-pair window
  $S_1<4A^2<S_2$, verification of the escape hypotheses, and Theorem 1.
* Full citations and separation of sources are in `sources.md`.
