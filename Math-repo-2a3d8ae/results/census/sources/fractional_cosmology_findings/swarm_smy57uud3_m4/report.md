# End-anchored fractional slow-roll inflation: exact quadratic attractor and a sharp fractional-order e-fold bound

**Member:** m4 (swarm `smy57uud3`)  
**Direction:** d4 — fractional slow-roll inflation.  
**Status:** complete, self-contained report of the result proved and verified in this run. No claim of literature priority is made.

---

## 0. Scope and relation to archived work

This report studies a narrow, exactly solvable fractional deformation of the single-field slow-roll attractor in spatially flat FLRW cosmology. The fractional operator is applied to the homogeneous slow-roll trajectory in e-fold time, with terminal data fixed at the formal end of the attractor. The result is:

1. an **explicit closed-form fractional slow-roll solution** for the quadratic potential \(V(\phi)=\frac12 m^2\phi^2\);
2. its exact slow-roll parameters, scalar spectral tilt, tensor-to-scalar ratio and consistency relations;
3. a **finite-e-fold no-go for exact scale invariance**;
4. a **sharp fractional-order bound** on \(\alpha\) from a prescribed spectral tilt and a minimum number of e-folds, with a unique threshold \(\alpha_{\max}\) and explicit representative values.

The archived volume I, Part IV (`smy3iinmw`, Theorems 5–6 and open points) constructed a fixed-endpoint Caputo quadratic action for pressureless dust, obtained the finite-action order restriction \(\alpha>\frac12\), and found an exact scale factor with small-time exponent \(2\alpha/3\) and future endpoint dependence. The present work is different in object, operator placement and observables: it has no weighted action, no dust fluid, no variational Euler–Lagrange equation, and no re-proof of those theorems. It uses a right-sided fractional operator on a first-order e-fold slow-roll equation for a scalar inflaton.

The archived volume IV, member m6 (`smy567602`) proved a no-go for scalar fields in a **weighted minisuperspace action**: a nonconstant time weight forces the potential to vanish if the lapse constraint holds. That obstruction concerns weighted actions and does not apply here, since no time-weighted action is introduced. The archived tensor-mode results (volume I, Part VII, and volume II, member m2) concern gravitational-wave memory and a different fractional operator; they are not re-proved or extended here. The stochastic-inflation direction (other swarm members) is also distinct: the present model is deterministic classical slow-roll.

All conventions and definitions needed for the theorem are stated below; nothing from the archives is used as a black box except the general instruction to avoid duplicating archived FLRW dust, weighted-action and tensor-memory results.

---

## 1. Conventions and the fractional slow-roll model

Let \(c=1\), let \(M_P=(8\pi G)^{-1/2}\) be the reduced Planck mass, and consider a spatially flat FLRW metric
\[
ds^2=-dt^2+a(t)^2\,d\mathbf x^2.
\]
Let \(\phi(t)\) be a homogeneous canonical inflaton with potential
\[
V(\phi)=\frac12 m^2\phi^2,\qquad m>0.
\]
In ordinary single-field slow roll,
\[
H^2=\frac{V(\phi)}{3M_P^2},\qquad
\dot\phi=-\frac{V'(\phi)}{3H},
\qquad N:=\int^t H(t')\,dt',
\]
so that along the attractor
\[
\frac{d\phi}{dN}=-\frac{V'(\phi)}{3H^2}=-M_P^2\frac{V'(\phi)}{V(\phi)}
=-\frac{2M_P^2}{\phi}.
\tag{1.1}
\]
We deform the e-fold derivative in (1.1) to a right-sided (future-anchored) fractional derivative in forward orientation. For \(b>0\), \(0<\alpha<1\), and an absolutely continuous function \(f\) on \([N,b]\), define
\[
\boxed{\;
(\mathfrak D^\alpha_{b-}f)(N)
:=\frac{1}{\Gamma(1-\alpha)}\int_N^b (s-N)^{-\alpha}f'(s)\,ds,
\qquad 0<N<b.
\;}
\tag{1.2}
\]
At \(\alpha=1\) we set \(\mathfrak D^1_{b-}f:=f'\). This is the right-sided Caputo-type operator \(I_{b-}^{1-\alpha}\partial_N\); equivalently, with the common sign convention \({}^CD_{b-}^\alpha\) that tends to \(-f'\) at \(\alpha=1\), one has \(\mathfrak D^\alpha_{b-}=-{}^CD_{b-}^\alpha\). The sign in (1.2) is chosen so that \(\mathfrak D^\alpha_{b-}\) is the forward-time fractionalization of \(d/dN\) and reduces to \(d/dN\) at \(\alpha=1\). The integral converges in the applications below.

Define the **end-anchored fractional quadratic slow-roll model** by
\[
\boxed{\;
\mathfrak D^{\alpha}_{N_e-}\phi(N)
=-\frac{2M_P^2}{\phi(N)},\qquad 0<N<N_e,
\qquad \phi(N_e)=0,
\;}
\tag{1.3}
\]
where \(N_e>0\) is the formal terminal e-fold and \(0<\alpha\le1\). Equation (1.3) is a scalar terminal-value fractional problem; no lapse constraint or weighted action is imposed.

---

## 2. The exact fractional power rule

### Lemma 1 (right-sided fractional derivative of a power)

Let \(0<\alpha<1\), \(\beta>0\), \(A\in\mathbb R\), and \(b>N\). Then
\[
\boxed{\;
\mathfrak D^\alpha_{b-}\!\bigl[A(b-N)^\beta\bigr]
=-A\,\frac{\Gamma(\beta+1)}{\Gamma(1+\beta-\alpha)}\,(b-N)^{\beta-\alpha}.
\;}
\tag{2.1}
\]
The same formula holds at \(\alpha=1\), where it reduces to the ordinary derivative \(-A\beta(b-N)^{\beta-1}\).

**Proof.** Put \(f(N)=A(b-N)^\beta\). Then \(f'(s)=-A\beta(b-s)^{\beta-1}\). Hence
\[
\mathfrak D^\alpha_{b-}f(N)
=-\frac{A\beta}{\Gamma(1-\alpha)}
\int_N^b (s-N)^{-\alpha}(b-s)^{\beta-1}\,ds.
\]
With \(s=N+(b-N)u\), the integral becomes
\[
(b-N)^{\beta-\alpha}\int_0^1 u^{-\alpha}(1-u)^{\beta-1}\,du
=(b-N)^{\beta-\alpha}B(1-\alpha,\beta),
\]
which converges for \(0<\alpha<1\) and \(\beta>0\). Since
\[
\frac{\beta}{\Gamma(1-\alpha)}
B(1-\alpha,\beta)
=\frac{\beta\,\Gamma(\beta)}{\Gamma(1+\beta-\alpha)}
=\frac{\Gamma(\beta+1)}{\Gamma(1+\beta-\alpha)},
\]
(2.1) follows. At \(\alpha=1\), \(\Gamma(1+\beta-1)=\Gamma(\beta)\), giving \(-A\beta(b-N)^{\beta-1}\). \(\square\)

---

## 3. Exact fractional slow-roll attractor and observables

### Theorem 1 (explicit solution and spectral observables)

Fix \(0<\alpha\le1\), \(N_e>0\), and define
\[
\boxed{\;
K_\alpha:=\frac{\Gamma\!\left(1+\frac{\alpha}{2}\right)}
                     {\Gamma\!\left(1-\frac{\alpha}{2}\right)},
\qquad
A_\alpha:=\sqrt{2}\,M_P\,K_\alpha^{-1/2}
=\sqrt{2}\,M_P
\sqrt{\frac{\Gamma(1-\alpha/2)}{\Gamma(1+\alpha/2)}} .
\;}
\tag{3.1}
\]
Then, with \(\Delta N:=N_e-N>0\),
\[
\boxed{\;
\phi_\alpha(N)=A_\alpha\,(\Delta N)^{\alpha/2}
=\sqrt{\frac{2M_P^2}{K_\alpha}}\;(\Delta N)^{\alpha/2}
\;}
\tag{3.2}
\]
solves (1.3) on \(0<N<N_e\). It is positive, strictly decreasing, continuous up to \(\phi_\alpha(N_e)=0\), and absolutely continuous on every \([N,N_e]\) (its derivative is integrable at \(N_e\) because \(\alpha/2>0\)).

For the quadratic potential, the standard leading-order slow-roll parameters
\[
\epsilon:=\frac{M_P^2}{2}\left(\frac{V'}{V}\right)^2,
\qquad
\eta:=M_P^2\frac{V''}{V},
\]
evaluated on (3.2), are
\[
\boxed{\;
\epsilon(N)=\eta(N)=K_\alpha\,(\Delta N)^{-\alpha}.
\;}
\tag{3.3}
\]
Consequently the leading-order scalar tilt, tensor-to-scalar ratio and tensor tilt are
\[
\boxed{\;
n_s(N)-1=-4K_\alpha\,(\Delta N)^{-\alpha},
\qquad
r(N)=16K_\alpha\,(\Delta N)^{-\alpha},
\qquad
n_t(N)=-2K_\alpha\,(\Delta N)^{-\alpha}.
\;}
\tag{3.4}
\]
They obey
\[
\boxed{\;
r=-8n_t,
\qquad
n_s-1=-\frac{r}{4}.
\;}
\tag{3.5}
\]
The first relation is the single-field slow-roll consistency relation; the second is specific to the quadratic potential (\(\eta=\epsilon\)). At leading slow-roll order the running is
\[
\frac{dn_s}{d\ln k}
=-4\alpha K_\alpha\,(\Delta N)^{-\alpha-1}+O(\epsilon^2).
\tag{3.6}
\]

At \(\alpha=1\), \(K_1=\frac12\), \(A_1=2M_P\), so
\[
\phi_1(N)=2M_P\sqrt{\Delta N},\qquad
n_s=1-\frac{2}{\Delta N},\qquad
r=\frac{8}{\Delta N},\qquad
n_t=-\frac{1}{\Delta N},
\tag{3.7}
\]
which is the exact ordinary quadratic slow-roll attractor.

**Proof.** Put \(\beta=\alpha/2\) and \(A=A_\alpha\). By Lemma 1,
\[
\mathfrak D^\alpha_{N_e-}\phi_\alpha(N)
=-A_\alpha\frac{\Gamma(1+\alpha/2)}{\Gamma(1-\alpha/2)}
(\Delta N)^{-\alpha/2}
=-A_\alpha K_\alpha(\Delta N)^{-\alpha/2}.
\]
Since \(A_\alpha^2 K_\alpha=2M_P^2\), this equals
\[
-\frac{A_\alpha^2 K_\alpha}{A_\alpha}(\Delta N)^{-\alpha/2}
=-\frac{2M_P^2}{\phi_\alpha(N)},
\]
which is (1.3). Positivity and monotonicity are immediate from (3.2). The derivative is
\(\phi_\alpha'(N)=-(\alpha/2)A_\alpha(\Delta N)^{\alpha/2-1}\), whose integral over \([N,N_e]\) is \(A_\alpha(\Delta N)^{\alpha/2}<\infty\).

For \(V=\frac12m^2\phi^2\),
\[
\frac{V'}{V}=\frac{2}{\phi},\qquad \frac{V''}{V}=\frac{2}{\phi^2}.
\]
Using \(\phi_\alpha^2=(2M_P^2/K_\alpha)(\Delta N)^\alpha\) gives (3.3):
\[
\epsilon=\eta=\frac{2M_P^2}{\phi_\alpha^2}
=K_\alpha(\Delta N)^{-\alpha}.
\]
The standard leading-order relations \(n_s-1=-6\epsilon+2\eta\), \(r=16\epsilon\), \(n_t=-2\epsilon\) yield (3.4), and eliminating \(\epsilon\) gives (3.5). Differentiating (3.4) with respect to \(\ln k\approx N\) gives (3.6). The \(\alpha=1\) values follow from \(\Gamma(3/2)/\Gamma(1/2)=1/2\). \(\square\)

---

## 4. Strict monotonicity of the Gamma factor

### Lemma 2 (monotonicity of \(K_\alpha\))

For \(\alpha\in(0,1]\),
\[
\boxed{\;
K_\alpha=\frac{\Gamma(1+\alpha/2)}{\Gamma(1-\alpha/2)}
\text{ is strictly decreasing},\qquad
\lim_{\alpha\downarrow0}K_\alpha=1,\qquad K_1=\frac12.
\;}
\tag{4.1}
\]
In particular, \(\frac12\le K_\alpha<1\) for \(0<\alpha\le1\).

**Proof.** Set \(z=\alpha/2\in(0,\frac12]\). Then
\[
\frac{d}{d\alpha}\ln K_\alpha
=\frac12\bigl[\psi(1+z)+\psi(1-z)\bigr],
\]
where \(\psi=\Gamma'/\Gamma\). For \(|z|<1\),
\[
\psi(1+z)=-\gamma+\sum_{n=1}^{\infty}\frac{z}{n(n+z)},
\qquad
\psi(1-z)=-\gamma-\sum_{n=1}^{\infty}\frac{z}{n(n-z)} .
\]
Adding,
\[
\psi(1+z)+\psi(1-z)
=-2\gamma-\sum_{n=1}^{\infty}\frac{2z^2}{n(n^2-z^2)}<0
\]
for \(0<z\le\frac12\), since \(n^2-z^2>0\) for every \(n\ge1\). Hence \(K_\alpha\) is strictly decreasing. Continuity of \(\Gamma\) at \(1\) gives the endpoint limits. \(\square\)

---

## 5. Sharp fractional-order bound and scale-invariance no-go

### Theorem 2 (finite-e-fold no-go and sharp \(\alpha\)-bound)

Let \(0<\alpha\le1\) and \(\Delta N=N_e-N>0\).

1. **(No finite-e-fold exact scale invariance.)** For every finite \(\Delta N>0\),
   \[
   \boxed{\;
   n_s(N)=1-4K_\alpha(\Delta N)^{-\alpha}<1,
   \qquad
   1-n_s(N)\ge \frac{2}{(\Delta N)^\alpha}.
   \;}
   \tag{5.1}
   \]
   Moreover \(n_s(N)\) is strictly increasing in \(\Delta N\), and
   \(\lim_{\Delta N\to\infty}n_s(N)=1\). Thus exact scale invariance \(n_s=1\) is approached only in the infinite-e-fold limit, never at finite \(\Delta N\).

2. **(Sharp order bound.)** Fix a representative observed red tilt
   \[
   \delta:=1-n_s^{\rm obs}\in(0,1)
   \]
   and a minimum required number of e-folds \(N_{\min}>1\) measured from the mode exit to the formal terminal \(N_e\). Then the model can reproduce \(\delta\) at a mode with \(\Delta N\ge N_{\min}\) **if and only if**
   \[
   \boxed{\;
   4K_\alpha\ge \delta\,N_{\min}^{\alpha}.
   \;}
   \tag{5.2}
   \]
   The left side \(4K_\alpha\) is strictly decreasing in \(\alpha\), while the right side \(\delta N_{\min}^{\alpha}\) is strictly increasing in \(\alpha\) when \(N_{\min}>1\). Consequently:
   - if \(\delta N_{\min}\le2\), inequality (5.2) holds for every \(\alpha\in(0,1]\);
   - if \(\delta N_{\min}>2\), there is a **unique sharp threshold**
     \[
     \boxed{\;
     \alpha_{\max}\in(0,1),\qquad
     4K_{\alpha_{\max}}=\delta\,N_{\min}^{\alpha_{\max}},
     \;}
     \tag{5.3}
     \]
     and the model satisfies the tilt/e-fold requirement exactly for
     \(0<\alpha\le\alpha_{\max}\). For \(\alpha>\alpha_{\max}\) the required e-fold distance is strictly less than \(N_{\min}\).

   At the threshold the mode has exactly \(N_{\min}\) e-folds to the formal endpoint, since the exact inversion of (3.4) is
   \[
   \boxed{\;
   \Delta N_*(\alpha,\delta)
   =\left(\frac{4K_\alpha}{\delta}\right)^{1/\alpha}.
   \;}
   \tag{5.4}
   \]

**Proof.** Part 1 follows from (3.4) and Lemma 2: \(K_\alpha>0\), so \(n_s<1\) at every finite \(\Delta N\); since \(K_\alpha\in[\frac12,1)\), \(4K_\alpha\ge2\). Differentiating \(n_s=1-4K_\alpha(\Delta N)^{-\alpha}\) with respect to \(\Delta N\) gives \(4\alpha K_\alpha(\Delta N)^{-\alpha-1}>0\), so \(n_s\) increases with \(\Delta N\) and tends to \(1\) as \(\Delta N\to\infty\).

For part 2, (3.4) with \(1-n_s=\delta\) gives
\(\delta=4K_\alpha(\Delta N_*)^{-\alpha}\), equivalently (5.4). Requiring \(\Delta N_*(\alpha,\delta)\ge N_{\min}\) and raising to the positive power \(\alpha\) gives
\[
\frac{4K_\alpha}{\delta}\ge N_{\min}^{\alpha}
\iff 4K_\alpha\ge\delta N_{\min}^{\alpha},
\]
which is (5.2). By Lemma 2, the continuous function
\[
g(\alpha):=4K_\alpha-\delta N_{\min}^{\alpha}
\]
is strictly decreasing on \((0,1]\). Its endpoint values are
\(g(0+)=4-\delta>0\) (since \(\delta<1\)) and \(g(1)=2-\delta N_{\min}\).
If \(\delta N_{\min}\le2\), then \(g(1)\ge0\), so \(g(\alpha)\ge0\) for all \(\alpha\in(0,1]\). If \(\delta N_{\min}>2\), then \(g(1)<0<g(0+)\), so \(g\) has a unique zero \(\alpha_{\max}\in(0,1)\), with \(g(\alpha)>0\) for \(\alpha<\alpha_{\max}\) and \(g(\alpha)<0\) for \(\alpha>\alpha_{\max}\). This proves sharpness and (5.3). \(\square\)

### Representative thresholds

The following values are obtained from (5.3) by high-precision root finding (checked in `verify.py`):

\[
\begin{array}{c|c|c}
\delta=1-n_s & N_{\min} & \alpha_{\max}\\ \hline
0.035 & 60 & 0.990344433730847858\ldots\\
0.040 & 60 & 0.963826794980814635\ldots\\
0.050 & 60 & 0.919225938784470473\ldots\\
0.035 & 70 & 0.960920403786805553\ldots\\
0.035 & 80 & 0.936697403607508592\ldots
\end{array}
\]
For example, with the representative central value \(n_s=0.965\) (\(\delta=0.035\)) and the customary minimum \(N_{\min}=60\), the exact model requires \(\alpha\le0.9903444337\ldots\); the ordinary \(\alpha=1\) quadratic attractor gives only \(\Delta N_*=2/\delta=57.14\ldots<60\) at that tilt. Lower \(\alpha\) increases the e-fold distance at fixed tilt and therefore relaxes the bound. If \(\delta=0.03\) and \(N_{\min}=60\), then \(\delta N_{\min}=1.8\le2\) and every \(\alpha\in(0,1]\) is allowed.

---

## 6. Verification

The script `verify.py` performs deterministic symbolic and high-precision numerical checks and writes `verify_output.txt` (ending in `ALL CHECKS PASSED`):

1. SymPy simplifies the Beta-integral coefficient in Lemma 1 to
   \(-A\Gamma(\beta+1)/\Gamma(1+\beta-\alpha)\).
2. At 60-digit precision and for \(\alpha=0.20,0.50,0.73,0.90,1.00\), the right-sided fractional derivative of (3.2) is evaluated by endpoint-desingularized quadrature and agrees with \(-2M_P^2/\phi_\alpha(N)\) to relative residual at most \(10^{-60}\).
3. Equations (3.3)–(3.5), the \(\alpha=1\) reduction (3.7), and the consistency relations are checked numerically.
4. Monotonicity of \(K_\alpha\) is checked on a grid and through the digamma derivative.
5. The roots \(\alpha_{\max}\) of (5.3) are computed independently; at each root the inversion (5.4) equals \(N_{\min}\) to \(10^{-40}\), and the inequality (5.2) is checked to hold just below and fail just above the threshold.
6. The finite-\(\Delta N\) no-go (5.1) and monotonicity in \(\Delta N\) are checked numerically.

All checks completed with exit status \(0\).

---

## 7. Scope, limitations, and what is not claimed

- **Phenomenological operator placement.** The fractional operator is applied to the homogeneous slow-roll equation in e-fold time. It is not derived from a covariant action or from a complete fractional perturbation theory. The right-sided kernel `(1.2)` requires terminal data at the formal end \(N_e\) and is nonlocal into the future; it is a boundary-value refinement of the attractor, not an initial-value cosmological model in the usual sense.
- **Quadratic potential only.** The closed form (3.2) relies on \(V'\propto\phi\) with \(V=\frac12m^2\phi^2\). Other potentials generally give nonlinear fractional equations without the power-law solution; no statement is made about them.
- **Slow-roll leading order.** The spectral formulas \(n_s-1=-6\epsilon+2\eta\), \(r=16\epsilon\), \(n_t=-2\epsilon\) are the standard leading-order single-field slow-roll relations evaluated on the fractional background. Subleading slow-roll or full fractional Mukhanov–Sasaki corrections are not computed. The formal endpoint \(\phi\to0\) has \(\epsilon\to\infty\); physical slow-roll applies only at \(\Delta N\) sufficiently large that \(\epsilon\ll1\). At the observed tilt examples \(\epsilon=\delta/4\sim 10^{-2}\), so the quoted mode is in the slow-roll regime.
- **No observational or novelty claim.** The numerical examples use representative \(n_s\) values only for illustration; no fit to data, likelihood analysis, reheating model or literature-priority claim is made. The bound (5.2) is exact inside the stated model.
- **Orders.** Only \(0<\alpha\le1\) is treated. The case \(\alpha=1\) is the ordinary local attractor. Higher orders and variable-order operators are outside this report.
- **No conflict with archived no-gos.** No weighted action and no lapse constraint are used; the scalar-field weighted-action obstruction of volume IV m6 and the fixed-endpoint Caputo dust model of volume I Part IV are neither used nor re-proved.

---

## 8. Summary of the result

In the end-anchored fractional quadratic slow-roll model (1.3), the exact solution is
\(\phi_\alpha(N)=\sqrt{2}M_PK_\alpha^{-1/2}(N_e-N)^{\alpha/2}\), with
\(K_\alpha=\Gamma(1+\alpha/2)/\Gamma(1-\alpha/2)\). It gives
\(n_s-1=-4K_\alpha(N_e-N)^{-\alpha}\), \(r=16K_\alpha(N_e-N)^{-\alpha}\) and
\(r=-8n_t\). Finite-e-fold exact scale invariance is impossible; matching a red tilt \(\delta=1-n_s\) with at least \(N_{\min}\) e-folds is equivalent to the sharp inequality \(4K_\alpha\ge\delta N_{\min}^{\alpha}\), which has a unique threshold \(\alpha_{\max}\in(0,1)\) when \(\delta N_{\min}>2\).
