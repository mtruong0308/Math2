# Caputo-fractional primordial-black-hole evaporation with a general emission exponent: exact scaling, p-monotonicity, and explicit two-sided lifetime bounds

**Member:** `m4` (swarm `smy5940yz`, direction `d3`)  
**Status:** self-contained theorem with complete proof and deterministic checks (`verify.py`, output in `verify_output.txt`). No literature-priority claim is made.

---

## 0. Scope and relation to archived material

The archived report `results/fractional_cosmology_findings/swarm_smy57uud3_m6/report.md` (hereafter **m6**) studied the Caputo-fractional evaporation model
\[
{}^C D_{0+}^{\alpha}M=-A\,M^{-2},\qquad M(0)=M_0>0,\qquad 0<\alpha\le1,
\tag{0.1}
\]
proved finite-time extinction, the scaling \(T_*\propto(M_0^3/A)^{1/\alpha}\), the exact \(\alpha=1\) solution, and explicit two-sided bounds for the normalized extinction time. Its scope section explicitly leaves constant, spin/charge/accretion, and equation-of-state/spectral refinements untreated; see also its discussion of greybody factors.

The present report replaces the fixed exponent \(2\) in (0.1) by an arbitrary positive emission exponent \(p\). For \(\alpha=1\) this is the ordinary power-law evaporation law
\[
\frac{dM}{dt}=-A\,M^{-p}.
\tag{0.2}
\]
Besides being the direct mathematical generalization needed for scale-dependent effective emission laws, \(p\) has a concrete black-hole interpretation in spacetimes of dimension \(D\ge4\): the Schwarzschild–Tangherlini horizon radius satisfies \(r_h\propto M^{1/(D-3)}\), the horizon area scales as \(r_h^{D-2}\), the Hawking temperature as \(r_h^{-1}\), and \(D\)-dimensional blackbody radiation gives \(L\propto r_h^{D-2}(r_h^{-1})^{D}=r_h^{-2}\propto M^{-2/(D-3)}\). Thus
\[
p=\frac{2}{D-3}.
\tag{0.3}
\]
In particular \(D=4\) gives \(p=2\) and recovers the exponent of m6; \(D=5\) gives \(p=1\); \(D=6\) gives \(p=2/3\). Constant greybody/species factors only change \(A\) when the scale-invariant power law holds; a mass-dependent effective emission law can be represented approximately by a different positive \(p\), but is not derived here from a microscopic theory.

For \(0<\alpha<1\), equation
\[
{}^C D_{0+}^{\alpha}M=-A\,M^{-p}
\tag{0.4}
\]
is a phenomenological Caputo memory deformation of (0.2). The constant \(A>0\) has dimension \(M^{p+1}T^{-\alpha}\) and is left free. No derivation from a fractional gravitational action is claimed.

The new result is a complete analysis of (0.4) for all \(p>0\) and \(0<\alpha\le1\): existence and finite extinction, exact scaling, exact \(\alpha=1\) lifetime, explicit parameter-dependent bounds with the general barrier exponent \(\beta=\alpha/(p+1)\), strict ordering of the bounds, monotonicity in \(p\), the \(p\to\infty\) rate, and explicit critical-mass brackets. The case \(p=2\) is the archived special case and is not presented as new.

---

## 1. Definitions and notation

For \(0<\alpha<1\), the Caputo derivative is
\[
{}^C D_{0+}^{\alpha}f(t)=\frac{1}{\Gamma(1-\alpha)}
\int_0^t (t-s)^{-\alpha}f'(s)\,ds,\qquad t>0,
\tag{1.1}
\]
and for \(\alpha=1\) it is the ordinary derivative. The Riemann–Liouville fractional integral is
\[
I_{0+}^{\alpha}g(t)=\frac{1}{\Gamma(\alpha)}
\int_0^t(t-s)^{\alpha-1}g(s)\,ds,\qquad
I_{0+}^{1}g(t)=\int_0^t g(s)\,ds.
\tag{1.2}
\]
For absolutely continuous \(f\),
\[
I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}f=f-f(0).
\tag{1.3}
\]
We also use \(q:=p+1>1\). All equations below are considered in the normalized variables after the scaling reduction of Section 3.1, so \(A=M_0=1\) until scaling is restored.

---

## 2. Main results

### Theorem 2.1 (Caputo evaporation with general positive exponent)

Fix \(\alpha\in(0,1]\), \(p>0\), \(A>0\), and \(M_0>0\). The initial-value problem
\[
{}^C D_{0+}^{\alpha}M(t)=-A\,M(t)^{-p}\quad(t>0),
\qquad M(0)=M_0,
\tag{2.1}
\]
has a unique maximal positive solution. There exists a finite \(T_*=T_*(\alpha,p,A,M_0)\in(0,\infty)\) and a continuous function \(M\in C[0,T_*]\) such that \(M(t)>0\) on \([0,T_*)\), \(M(T_*)=0\), \(M\) is strictly decreasing on \([0,T_*]\), and \(M\in AC[0,T]\) for every \(T<T_*\). No positive solution can be continued past \(T_*\).

Moreover:

1. **Exact scaling.** There is a universal constant \(s_*(\alpha,p)\in(0,\infty)\), the extinction time of the normalized problem
   \[
   {}^C D_{0+}^{\alpha}m=-m^{-p},\qquad m(0)=1,
   \tag{2.2}
   \]
   such that
   \[
   \boxed{\;T_*(\alpha,p,A,M_0)=s_*(\alpha,p)
   \left(\frac{M_0^{\,p+1}}{A}\right)^{1/\alpha}.\;}
   \tag{2.3}
   \]

2. **Exact integer-order case.** For \(\alpha=1\),
   \[
   M(t)=\bigl(M_0^{\,p+1}-(p+1)A\,t\bigr)^{1/(p+1)},\qquad
   T_*=\frac{M_0^{\,p+1}}{(p+1)A},
   \qquad s_*(1,p)=\frac{1}{p+1}.
   \tag{2.4}
   \]

3. **Explicit two-sided bounds for \(0<\alpha<1\).** Define
   \[
   S_-(\alpha,p):=\left(\frac{\alpha^{\alpha+1}}
   {(p+1)\,\Gamma(2-\alpha)}\right)^{1/\alpha},
   \qquad
   S_+(\alpha,p):=\left(\frac{\Gamma(1+\alpha)}{p+1}\right)^{1/\alpha}.
   \tag{2.5}
   \]
   Then
   \[
   \boxed{\;
   S_-(\alpha,p)\ \le\ s_*(\alpha,p)\ \le\ S_+(\alpha,p).
   \;}
   \tag{2.6}
   \]

4. **Sharp endpoints and ordering.** For every \(p>0\) and \(0<\alpha<1\),
   \[
   \frac{S_-(\alpha,p)^\alpha}{S_+(\alpha,p)^\alpha}
   =\frac{\alpha^\alpha\sin(\pi\alpha)}{\pi(1-\alpha)}
   =\alpha^\alpha\,\frac{\sin(\pi(1-\alpha))}{\pi(1-\alpha)}
   \le \alpha^\alpha<1,
   \tag{2.7}
   \]
   independent of \(p\); as \(\alpha\uparrow1\),
   \[
   S_-(\alpha,p),\ S_+(\alpha,p)\longrightarrow \frac{1}{p+1}.
   \tag{2.8}
   \]

5. **Monotonicity and large-\(p\) rate.** For fixed \(0<\alpha\le1\), the normalized extinction time is nonincreasing in \(p>0\). More precisely, for \(0<p_1<p_2\),
   \[
   s_*(\alpha,p_2)\le s_*(\alpha,p_1),
   \tag{2.9}
   \]
   and
   \[
   s_*(\alpha,p)\longrightarrow0\qquad(p\to\infty),
   \qquad
   s_*(\alpha,p)=O\bigl(p^{-1/\alpha}\bigr).
   \tag{2.10}
   \]

6. **Degenerate \(p=0\) check.** The equation with \(p=0\), \({}^{C}D_{0+}^{\alpha}m=-1\), has the exact solution
   \[
   m(t)=1-\frac{t^\alpha}{\Gamma(1+\alpha)},
   \qquad
   s_*(\alpha,0)=\Gamma(1+\alpha)^{1/\alpha}=S_+(\alpha,0).
   \tag{2.11}
   \]
   Thus the upper bound is exact at \(p=0\), while the lower barrier still holds with \(p=0\).

### Corollary 2.2 (Lifetime power law and sharp critical mass)

Under (2.1), the lifetime scales with the factor
\[
T_*\propto M_0^{(p+1)/\alpha}.
\tag{2.12}
\]
For any prescribed lifetime \(t>0\), the exact initial mass whose lifetime is \(t\) is
\[
M_0(t)=\left(\frac{A\,t^\alpha}{s_*(\alpha,p)^\alpha}\right)^{1/(p+1)}.
\tag{2.13}
\]
Consequently, for \(0<\alpha<1\),
\[
\boxed{\;
\left(\frac{A\,t^\alpha(p+1)}{\Gamma(1+\alpha)}\right)^{1/(p+1)}
\le M_0(t)\le
\left(\frac{A\,t^\alpha(p+1)\Gamma(2-\alpha)}
{\alpha^{\alpha+1}}\right)^{1/(p+1)}.
\;}
\tag{2.14}
\]
Both endpoints coincide at \(\alpha=1\) and give
\[
M_0(t)=\bigl((p+1)A\,t\bigr)^{1/(p+1)}.
\tag{2.15}
\]
Because \(T_*\) is strictly increasing in \(M_0\), (2.13) is the exact critical-mass threshold: an isolated black hole with initial mass below \(M_0(t)\) has evaporated by time \(t\), while one above it has not.

### Corollary 2.3 (Tangherlini dimension \(D\))

With \(p=2/(D-3)\) from (0.3), \(q=(D-1)/(D-3)\), so for \(0<\alpha<1\)
\[
T_*=s_*\left(\alpha,\frac{2}{D-3}\right)
\left(\frac{M_0^{(D-1)/(D-3)}}{A}\right)^{1/\alpha},
\tag{2.16}
\]
and at \(\alpha=1\),
\[
T_*=\frac{D-3}{D-1}\,\frac{M_0^{(D-1)/(D-3)}}{A}.
\tag{2.17}
\]
In particular, the mass–lifetime exponent is \(3/\alpha\) only in \(D=4\) (the archived case); in \(D=5\) it is \(2/\alpha\).

---

## 3. Proof

### 3.1 Scaling reduction

Let \(M(t)=M_0\,m(t/T)\), \(T>0\). Substitution \(s=Tr\) in (1.1) gives
\[
{}^C D_{0+}^{\alpha}M(t)=M_0\,T^{-\alpha}\,
\bigl({}^C D_{0+}^{\alpha}m\bigr)(t/T)
\]
(and for \(\alpha=1\) this is the ordinary chain rule). Hence (2.1) becomes
\[
{}^C D_{0+}^{\alpha}m(\tau)
=-\frac{A\,T^\alpha}{M_0^{p+1}}\,m(\tau)^{-p},
\qquad \tau=\frac{t}{T}.
\]
Choosing
\[
T=\left(\frac{M_0^{p+1}}{A}\right)^{1/\alpha}
\tag{3.1}
\]
reduces the problem to (2.2). Thus, once the normalized problem is proved to have a unique finite extinction time \(s_*(\alpha,p)\), (2.3) follows. We henceforth set \(A=M_0=1\).

---

### 3.2 Well-posedness, continuation, monotonicity, and regularity

For \(0<\alpha<1\), (2.2) is equivalent to the Volterra equation
\[
m(t)=1-\Phi_\alpha[m^{-p}](t),\qquad
\Phi_\alpha g(t):=\frac{1}{\Gamma(\alpha)}
\int_0^t(t-s)^{\alpha-1}g(s)\,ds.
\tag{3.2}
\]
For \(\alpha=1\), \(\Phi_1g(t)=\int_0^t g(s)\,ds\).

**Lemma 3.1 (local existence and uniqueness).** There exists \(\tau>0\) such that (3.2) has a unique solution \(m\in C[0,\tau]\) satisfying \(1/2\le m\le1\).

*Proof.* Let \(X_\tau=\{u\in C[0,\tau]:1/2\le u\le1\}\) with the supremum norm, and define \(\mathcal Tu=1-\Phi_\alpha[u^{-p}]\). If \(u\in X_\tau\), then \(1\le u^{-p}\le 2^p\), so
\[
0\le \Phi_\alpha[u^{-p}](t)\le \frac{2^p t^\alpha}{\Gamma(\alpha+1)}
\le \frac{2^p\tau^\alpha}{\Gamma(\alpha+1)}.
\]
Thus \(\mathcal T\) maps \(X_\tau\) into itself if \(2^p\tau^\alpha/\Gamma(\alpha+1)\le1/2\). For \(u,v\in X_\tau\), the mean-value theorem gives
\[
|u^{-p}-v^{-p}|\le p\,2^{p+1}|u-v|,
\]
and therefore
\[
\|\Phi_\alpha[u^{-p}-v^{-p}]\|_\infty
\le \frac{p\,2^{p+1}\tau^\alpha}{\Gamma(\alpha+1)}
\|u-v\|_\infty.
\]
Choosing \(\tau\) with \(p\,2^{p+1}\tau^\alpha/\Gamma(\alpha+1)<1\), \(\mathcal T\) is a contraction of the complete metric space \(X_\tau\), so it has a unique fixed point. The case \(\alpha=1\) is identical with \(\Gamma(2)=1\). ∎

**Lemma 3.2 (maximal positive solution and finite endpoint).** The solution has a maximal interval \([0,T_{\max})\) of positivity. At its endpoint either \(T_{\max}=+\infty\), or \(T_{\max}<\infty\) and \(\lim_{t\uparrow T_{\max}}m(t)=0\). In either case the positive solution is unique.

*Proof.* If a solution exists on \([0,T]\) with \(m(T)=d>0\), then \(m\ge d/2\) near \(T\). On a short interval \([T,T+\delta]\), rewrite (3.2) as
\[
u(t)=F_T(t)-\frac{1}{\Gamma(\alpha)}
\int_T^t(t-s)^{\alpha-1}u(s)^{-p}\,ds,
\]
where \(F_T\) is the known contribution from \([0,T]\). The contraction argument of Lemma 3.1 applies and extends the solution while it stays positive. Thus a maximal positive solution can end only at a zero. Since (3.2) implies \(m(t)\le1\) and a bounded positive solution cannot blow up, the only alternatives are \(T_{\max}=\infty\) or \(m\downarrow0\) at finite \(T_{\max}\). Uniqueness follows because local solutions agree and cannot branch at a finite endpoint where one remains positive; at a zero endpoint the limit is fixed at \(0\). ∎

**Lemma 3.3 (monotonicity and absolute continuity).** On every compact interval where \(m>0\), \(m\) is strictly decreasing and belongs to \(AC[0,T]\cap C^1((0,T])\), with \(m'\le0\) almost everywhere.

*Proof.* For \(t_2>t_1\),
\[
\int_0^{t_2}(t_2-s)^{\alpha-1}g(s)\,ds
-\int_0^{t_1}(t_1-s)^{\alpha-1}g(s)\,ds
=\int_{t_1}^{t_2}(t_2-s)^{\alpha-1}g(s)\,ds
+\int_0^{t_1}\bigl[(t_2-s)^{\alpha-1}-(t_1-s)^{\alpha-1}\bigr]g(s)\,ds>0
\]
for \(g=m^{-p}>0\), because \(\alpha-1<0\). Hence \(m=1-\Phi_\alpha[m^{-p}]\) is strictly decreasing. (For \(\alpha=1\), \(m'=-m^{-p}<0\).)

On a compact interval where \(m\ge\delta>0\), the function \(g=m^{-p}\) is continuous and bounded. A fractional integral of a bounded function is Hölder continuous of order \(\alpha\); thus \(m\in C^\alpha[0,T]\), and then \(g=m^{-p}\in C^\alpha[0,T]\). Standard smoothing of fractional integrals (split the integral at distance \(2h\) from the singular endpoint) raises the Hölder exponent by \(\alpha\); iterating yields \(m\in C^1((0,T])\). Since \(m\) is decreasing, \(m'\le0\), and
\[
\int_0^T|m'(t)|\,dt
=\lim_{\varepsilon\downarrow0}\int_\varepsilon^T|m'(t)|\,dt
=\lim_{\varepsilon\downarrow0}\bigl(m(\varepsilon)-m(T)\bigr)
=m(0)-m(T)\le1,
\]
so \(m'\in L^1(0,T)\) and \(m\in AC[0,T]\). ∎

---

### 3.3 Upper bound: the \(m^{p+1}\) chain-rule inequality

Let \(q=p+1>1\) and \(0<\alpha<1\). On any interval before extinction, \(m\) is positive, decreasing, and absolutely continuous, so \(m^q\in AC[0,T]\) and
\[
{}^C D_{0+}^{\alpha}(m^q)(t)
=\frac{q}{\Gamma(1-\alpha)}
\int_0^t(t-s)^{-\alpha}m(s)^{q-1}m'(s)\,ds
\tag{3.3}
\]
for almost every \(t\). Also
\[
q\,m(t)^{q-1}\,{}^C D_{0+}^{\alpha}m(t)
=\frac{q\,m(t)^{q-1}}{\Gamma(1-\alpha)}
\int_0^t(t-s)^{-\alpha}m'(s)\,ds
=-q,
\tag{3.4}
\]
because \(m(t)^{q-1}m(t)^{-p}=1\). Subtracting,
\[
{}^C D_{0+}^{\alpha}(m^q)(t)
-q\,m(t)^{q-1}\,{}^C D_{0+}^{\alpha}m(t)
=\frac{q}{\Gamma(1-\alpha)}
\int_0^t(t-s)^{-\alpha}
\bigl[m(s)^{q-1}-m(t)^{q-1}\bigr]m'(s)\,ds\le0.
\tag{3.5}
\]
Indeed, \(0<s<t\) gives \(m(s)>m(t)>0\), and \(q-1>0\) gives \(m(s)^{q-1}-m(t)^{q-1}>0\), while \(m'(s)\le0\) a.e. Therefore
\[
{}^C D_{0+}^{\alpha}(m^q)(t)\le-q.
\tag{3.6}
\]
Applying \(I_{0+}^{\alpha}\) and using (1.3),
\[
m(t)^q=1+I_{0+}^{\alpha}\bigl[{}^C D_{0+}^{\alpha}(m^q)\bigr](t)
\le1-\frac{q\,t^\alpha}{\Gamma(1+\alpha)}.
\tag{3.7}
\]
The right side vanishes at
\[
U(\alpha,p):=\left(\frac{\Gamma(1+\alpha)}{q}\right)^{1/\alpha}=S_+(\alpha,p),
\tag{3.8}
\]
so positivity of \(m^q\) forces \(T_{\max}\le S_+(\alpha,p)\). Together with Lemma 3.2 this proves \(s_*(\alpha,p)\le S_+(\alpha,p)\).

For \(\alpha=1\), (2.2) integrates directly: \(d(m^q)/dt=-q\), hence
\[
m(t)=(1-q t)^{1/q},\qquad s_*(1,p)=\frac1q=\frac{1}{p+1},
\tag{3.9}
\]
which is (2.4) after restoring dimensions. This also shows both bounds in (2.6) are exact at \(\alpha=1\).

---

### 3.4 Lower bound: the generalized Caputo barrier

Let \(0<\alpha<1\), \(q=p+1\), put
\[
\beta:=\frac{\alpha}{q},
\qquad
S:=S_-(\alpha,p)=\left(\frac{\alpha^{\alpha+1}}
{q\,\Gamma(2-\alpha)}\right)^{1/\alpha},
\qquad
X:=S^\alpha=\frac{\alpha^{\alpha+1}}{q\,\Gamma(2-\alpha)}
=\frac{\alpha^\alpha\beta}{\Gamma(2-\alpha)},
\tag{3.10}
\]
and define, for \(0\le s\le S\),
\[
v(s):=\left(1-\left(\frac{s}{S}\right)^\alpha\right)^\beta,
\qquad v(S):=0.
\tag{3.11}
\]
Then \(v(0)=1\), \(v>0\) on \([0,S)\), and \(v\in AC[0,S]\): near \(s=0\) its derivative behaves as \(s^{\alpha-1}\in L^1\), and near \(s=S\) as \((S-s)^{\beta-1}\in L^1\) because \(\beta\in(0,1)\).

**Lemma 3.4 (barrier inequality).** For every \(s\in(0,S)\),
\[
{}^C D_{0+}^{\alpha}v(s)\le -v(s)^{-p}.
\tag{3.12}
\]

*Proof.* Put \(y:=(s/S)^\alpha\in(0,1)\). Since
\[
v'(u)=-\alpha\beta\,S^{-\alpha}u^{\alpha-1}
\left(1-\left(\frac{u}{S}\right)^\alpha\right)^{\beta-1},
\]
definition (1.1) and the substitution \(u=sr\) yield
\[
{}^C D_{0+}^{\alpha}v(s)
=-\frac{\alpha\beta}{X\,\Gamma(1-\alpha)}\,I(y),
\qquad
I(y):=\int_0^1(1-r)^{-\alpha}r^{\alpha-1}(1-yr^\alpha)^{\beta-1}\,dr.
\tag{3.13}
\]
Now substitute \(t=r^\alpha\) (equivalently \(r=t^{1/\alpha}\)):
\[
I(y)=\frac1\alpha\int_0^1(1-t^{1/\alpha})^{-\alpha}(1-yt)^{\beta-1}\,dt.
\tag{3.14}
\]
For \(t\in(0,1)\), the mean-value theorem applied to \(t^{1/\alpha}\) gives
\[
1-t^{1/\alpha}\le\frac1\alpha(1-t),
\]
because \(1/\alpha>1\) and the intermediate point lies in \((t,1)\). Hence
\[
(1-t^{1/\alpha})^{-\alpha}\ge \alpha^\alpha(1-t)^{-\alpha},
\]
so
\[
I(y)\ge\alpha^{\alpha-1}K(y),\qquad
K(y):=\int_0^1(1-t)^{-\alpha}(1-yt)^{\beta-1}\,dt.
\tag{3.15}
\]

We claim that, with \(\gamma:=p\beta=(q-1)\beta\),
\[
K(y)\ge\frac{1}{1-\alpha}(1-y)^{-\gamma}
\qquad(0\le y<1).
\tag{3.16}
\]
For \(p>0\), expand both sides for \(0\le y<1\):
\[
(1-yt)^{\beta-1}=\sum_{n=0}^{\infty}\frac{(1-\beta)_n}{n!}(yt)^n,
\qquad
(1-y)^{-\gamma}=\sum_{n=0}^{\infty}\frac{(\gamma)_n}{n!}y^n,
\]
where \((a)_n=\Gamma(a+n)/\Gamma(a)\). Using
\[
\int_0^1t^n(1-t)^{-\alpha}\,dt
=\frac{n!\,\Gamma(1-\alpha)}{\Gamma(n+2-\alpha)},
\]
we obtain
\[
K(y)=\Gamma(1-\alpha)\sum_{n=0}^{\infty}
\frac{(1-\beta)_n}{\Gamma(n+2-\alpha)}y^n,
\qquad
\frac{1}{1-\alpha}(1-y)^{-\gamma}
=\sum_{n=0}^{\infty}\frac{(\gamma)_n}{(1-\alpha)n!}y^n.
\tag{3.17}
\]
All coefficients are nonnegative because \(0<\beta<1\) and \(\gamma>0\). The ratio of the coefficient of \(y^n\) in the first series to that in the second is
\[
R_n=\frac{\Gamma(2-\alpha)\,(1-\beta)_n\,n!}
{\Gamma(n+2-\alpha)\,(\gamma)_n},
\qquad R_0=1.
\]
Using the Pochhammer recurrence,
\[
\frac{R_{n+1}}{R_n}
=\frac{(n+1-\beta)(n+1)}{(n+2-\alpha)(n+\gamma)}.
\tag{3.18}
\]
The numerator minus the denominator is
\[
(n+1-\beta)(n+1)-(n+2-\alpha)(n+\gamma)
=[\alpha-\beta-\gamma]\,n+\bigl[1-\beta-(2-\alpha)\gamma\bigr].
\]
Since \(\beta=\alpha/q\) and \(\gamma=(q-1)\alpha/q\), we have \(\beta+\gamma=\alpha\), so the coefficient of \(n\) vanishes, while the constant term equals
\[
1-\frac{\alpha}{q}-(2-\alpha)\frac{(q-1)\alpha}{q}
=\frac{(1-\alpha)\bigl[q(1-\alpha)+\alpha\bigr]}{q}>0.
\tag{3.19}
\]
Therefore \(R_{n+1}/R_n>1\) for every \(n\ge0\), so \(R_n\ge R_0=1\) for all \(n\). Termwise comparison of the two convergent nonnegative series proves (3.16). (For \(p=0\), \(\gamma=0\) and \(\beta=\alpha<1\); then \(y\mapsto(1-yt)^{\beta-1}\) is increasing, so \(K(y)\ge K(0)=1/(1-\alpha)=(1-y)^{-\gamma}/(1-\alpha)\) directly.)

Combining (3.13), (3.15), and (3.16),
\[
-{}^C D_{0+}^{\alpha}v(s)
\ge
\frac{\alpha\beta}{X\Gamma(1-\alpha)}
\cdot\alpha^{\alpha-1}\cdot\frac{1}{1-\alpha}
(1-y)^{-\gamma}
=
\frac{\alpha^\alpha\beta}{X\Gamma(2-\alpha)}
(1-y)^{-p\beta}.
\]
By (3.10), the prefactor equals \(1\), and
\[
(1-y)^{-p\beta}
=\left[(1-y)^\beta\right]^{-p}
=v(s)^{-p}.
\]
Thus \({}^C D_{0+}^{\alpha}v(s)\le-v(s)^{-p}\), proving (3.12). ∎

**Lemma 3.5 (fractional comparison).** Let \(0<\alpha\le1\) and let \(f:(0,\infty)\to\mathbb R\) be locally Lipschitz and nondecreasing. Suppose \(u,v\in C[0,T]\cap AC_{\rm loc}\) are positive, \(u(0)=v(0)\), and
\[
{}^C D_{0+}^{\alpha}u=f(u),\qquad
{}^C D_{0+}^{\alpha}v\le f(v)
\quad\text{a.e. on }(0,T).
\]
Then \(v\le u\) on \([0,T]\).

*Proof.* Put \(z:=v-u\). Then \(z(0)=0\) and
\[
{}^C D_{0+}^{\alpha}z\le f(v)-f(u)=K(t)z,
\]
where \(K(t)\ge0\) because \(f\) is nondecreasing and \(K\) is bounded on compact subsets of the positive range. Applying \(I_{0+}^{\alpha}\) gives \(z(t)\le I_{0+}^{\alpha}[Kz](t)\). Let \(z_+(t):=\max\{z(t),0\}\). Then \(z\le z_+\) and hence \(z_+\le L\,I_{0+}^{\alpha}z_+\) with \(L:=\sup|K|\). Iterating and using the semigroup property \(I_{0+}^{\alpha}I_{0+}^{\alpha}=I_{0+}^{2\alpha}\),
\[
z_+(t)\le L^n I_{0+}^{n\alpha}z_+(t)
\le L^n\frac{t^{n\alpha}}{\Gamma(n\alpha+1)}
\|z_+\|_\infty\longrightarrow0
\qquad(n\to\infty).
\]
Thus \(z_+=0\), i.e. \(v\le u\). ∎

For \(p>0\), \(f(x)=-x^{-p}\) has derivative \(p x^{-p-1}>0\) and is locally Lipschitz on \((0,\infty)\); for \(p=0\), \(f(x)=-1\) is constant. Apply Lemma 3.5 on any compact subinterval of \([0,S)\) with \(u=m\), \(v\) from (3.11), and \(f(x)=-x^{-p}\). Both functions remain bounded away from \(0\) there, so the hypothesis on \(f\) holds. Hence \(m(s)\ge v(s)\) on \([0,S)\). If \(T_{\max}<S\), then \(m(T_{\max})=0<v(T_{\max})\), contradicting the continuity of the inequality up to \(T_{\max}\). Therefore
\[
s_*(\alpha,p)=T_{\max}\ge S=S_-(\alpha,p),
\tag{3.20}
\]
which is the lower bound in (2.6). This completes the proof of parts 1–3 of Theorem 2.1.

---

### 3.5 Ordering, monotonicity in \(p\), limits, and \(p=0\)

**Ordering (2.7).** From (2.5),
\[
\frac{S_-^\alpha}{S_+^\alpha}
=\frac{\alpha^{\alpha+1}}{\Gamma(2-\alpha)\,\Gamma(1+\alpha)}.
\]
Using \(\Gamma(1+\alpha)=\alpha\Gamma(\alpha)\) and \(\Gamma(2-\alpha)=(1-\alpha)\Gamma(1-\alpha)\),
\[
\frac{S_-^\alpha}{S_+^\alpha}
=\frac{\alpha^\alpha}{(1-\alpha)\Gamma(1-\alpha)\Gamma(\alpha)}
=\frac{\alpha^\alpha\sin(\pi\alpha)}{\pi(1-\alpha)}.
\]
Since \(\sin(\pi\alpha)=\sin(\pi(1-\alpha))\le\pi(1-\alpha)\), this is at most \(\alpha^\alpha<1\). As \(\alpha\uparrow1\), \(\sin(\pi(1-\alpha))/(\pi(1-\alpha))\to1\) and \(\alpha^\alpha\to1\), so both bounds tend to \((p+1)^{-1}\), consistent with (2.4).

**Monotonicity (2.9).** Let \(0\le p_1<p_2\), and denote by \(m_{p_1},m_{p_2}\) the normalized solutions on their positive intervals. Both are in \((0,1)\) for \(t>0\). Put \(z=m_{p_2}-m_{p_1}\). Then
\[
{}^C D_{0+}^{\alpha}z
=-m_{p_2}^{-p_2}+m_{p_1}^{-p_1}
=\bigl[-m_{p_2}^{-p_1}+m_{p_1}^{-p_1}\bigr]
+\bigl[-m_{p_2}^{-p_2}+m_{p_2}^{-p_1}\bigr].
\tag{3.21}
\]
Because \(x\mapsto -x^{-p_1}\) is nondecreasing, the first bracket equals \(K(t)z\) with \(K(t)\ge0\). The second bracket is
\[
m_{p_2}^{-p_1}\left(1-m_{p_2}^{-(p_2-p_1)}\right)\le0,
\]
since \(m_{p_2}\in(0,1)\). Hence \({}^C D_{0+}^{\alpha}z\le K(t)z\). On any compact interval where both are positive, \(K\) is bounded; the iteration used in Lemma 3.5 gives \(z\le0\). Thus \(m_{p_2}\le m_{p_1}\) as long as both are positive, and therefore \(s_*(\alpha,p_2)\le s_*(\alpha,p_1)\).

**Large \(p\).** From (2.6),
\[
\left(\frac{\alpha^{\alpha+1}}{\Gamma(2-\alpha)}\right)^{1/\alpha}(p+1)^{-1/\alpha}
\le s_*(\alpha,p)\le
\Gamma(1+\alpha)^{1/\alpha}(p+1)^{-1/\alpha},
\]
so both sides tend to \(0\) as \(p\to\infty\), proving (2.10).

**The case \(p=0\).** For \(m(t)=1-t^\alpha/\Gamma(1+\alpha)\), the power rule
\[
{}^C D_{0+}^{\alpha}t^\alpha=\Gamma(1+\alpha)
\]
gives \({}^C D_{0+}^{\alpha}m=-1\), and \(m\) vanishes at \(T=\Gamma(1+\alpha)^{1/\alpha}=S_+(\alpha,0)\). This proves (2.11). The lower barrier proof above already covers \(p=0\), as noted after (3.19).

This proves parts 4–6 of Theorem 2.1. ∎

---

### 3.6 Proof of Corollaries 2.2 and 2.3

The lifetime formula (2.3) gives (2.12) immediately. Setting \(T_*=t\) in (2.3) and solving for \(M_0\) gives (2.13). The bounds (2.6) invert to yield (2.14); at \(\alpha=1\), \(S_\pm=1/(p+1)\) and (2.15) follows. Since \(M_0\mapsto T_*(\alpha,p,A,M_0)\) is proportional to \(M_0^{(p+1)/\alpha}\), it is strictly increasing, so the threshold interpretation is valid.

Substituting \(p=2/(D-3)\) gives \(q=(D-1)/(D-3)\), hence (2.16) and, at \(\alpha=1\), (2.17). ∎

---

## 4. Scope, limitations, and what is not claimed

- **Phenomenological model.** Equation (2.1) is the Caputo time-fractional deformation of a power-law mass-loss law. The constant \(A>0\) is free for \(\alpha<1\), and the fractional order is not derived from a microscopic evaporation mechanism.
- **Constant exponent.** The theorem assumes one fixed \(p>0\) throughout the evolution. It does not treat piecewise or mass-dependent exponents, thresholds in the particle spectrum, running greybody factors, spin, charge, accretion, or backreaction on the ambient spacetime. It does not prove that an effective greybody law is exactly a power law; it provides the rigorous core for any model whose emission is bounded or represented by such a power.
- **Order range.** Only \(0<\alpha\le1\) is considered. The range \(1<\alpha\le2\), negative mass, and non-monotone histories are outside scope.
- **Optimality.** The two-sided bounds (2.6) are exact at \(\alpha=1\) and the upper bound is exact at \(p=0\); for general \(0<\alpha<1\) and \(p>0\) they are rigorous but not asserted to be optimal. No sharp numerical value of \(s_*(\alpha,p)\) is claimed.
- **Observational claims.** No PBH abundance constraints, Page greybody factors, Standard Model particle content, or numerical bound on \(\alpha\) are asserted.
- **Relation to archived work.** The \(p=2\) case is the archived m6 theorem, recovered here as a special case. The general-\(p\) barrier, coefficient inequality, monotonicity, critical-mass brackets, and \(p\to\infty\) statement are new in this report. No archived result is re-proved as new, and no literature-priority claim is made.

---

## 5. Verification record

`verify.py` performs deterministic symbolic and high-precision checks of:

1. the exact \(\alpha=1\) power-law solution for \(p>0\);
2. the Caputo scaling identity on power-law test functions;
3. the generalized coefficient ratio \(R_{n+1}/R_n>1\) and direct Pochhammer evaluation over a grid of \(\alpha,p,n\);
4. the series form of the barrier integral \(K(y)\) against the lower bound (3.16);
5. the algebraic identities for \(S_\pm\), the ordering ratio (2.7), the \(p=2\) reduction to m6, and the \(p=0\) exact solution;
6. monotonicity of the bounds in \(p\), the explicit critical-mass bracket (2.14), and the Tangherlini exponents \(p=2/(D-3)\).

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
