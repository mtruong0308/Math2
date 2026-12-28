# Finite rest crossing, absorbing impact law and energy inequality for proper-time Caputo relaxation of order \(1<\alpha<2\)

**Member:** m8, swarm `smy587bzq`  
**Direction:** d2 — Part II proper-time dissipation, orders \(1<\alpha<2\)  
**Status:** complete report with full proofs and deterministic verification in `verify.py` / `verify_output.txt`.

---

## 0. Setting and summary

We work in the covariant rapidity model of the archived Part II report (`.ultramath/smy3daw2a/m8/report.md`, Sections 1 and 3), with \(c=1\), Minkowski metric
\[
\eta=\operatorname{diag}(1,-1,-1,-1),\qquad x\cdot y=x^0y^0-\sum_{i=1}^3x^iy^i .
\]
A worldline \(x^\mu(\tau)\) has proper time \(\tau\ge0\), four-velocity \(u^\mu=dx^\mu/d\tau\), \(u^2=1\), and four-momentum \(p^\mu=mu^\mu\) with constant rest mass \(m>0\). Fix a future unit timelike medium four-velocity \(U^\mu\) and a fixed spacelike unit vector \(N^\mu\) with \(U\cdot N=0\), \(N^2=-1\). For a scalar rapidity \(\rho\), set
\[
u^\mu(\tau)=\cosh\rho(\tau)\,U^\mu+\sinh\rho(\tau)\,N^\mu .
\tag{0.1}
\]
Then \(u^2=1\), \(p^2=m^2\), the speed relative to the medium is \(v=\tanh\rho\in(-1,1)\), and the medium-frame energy is \(E=p\cdot U=m\cosh\rho\). The archived report studied
\[
{}^{C}D_{0+}^{\alpha}\rho(\tau)=-\lambda\rho(\tau),
\tag{0.2}
\]
for \(0<\alpha<1\), with \(\rho(0)=\rho_0>0\). It proved that then \(0<\rho\le\rho_0\), \(\rho'<0\), \(\rho\) never vanishes at finite time, and the displacement is infinite. Its Section 7, item 1, explicitly leaves open the orders \(1<\alpha<2\), where a second initial datum \(\rho'(0)=v_0\) is required and where sign changes, finite-time zeros and velocity reversal may occur, as well as the viability of a constraint \(\rho\ge0\) with an impact law and the surviving energy inequality.

This report settles that open item in one narrow case with complete proofs:

* **Theorem A (zero initial slope, \(v_0=0\)).** For every \(1<\alpha<2\), \(\lambda>0\), \(\rho_0>0\), the unique solution \(\rho=\rho_0E_\alpha(-\lambda\tau^\alpha)\) has a **finite first rest time** \(T_*\in(0,\infty)\): \(0<\rho\le\rho_0\) and \(\rho'<0\) on \([0,T_*)\), \(\rho(T_*)=0\), \(\rho'(T_*)<0\), and \(\rho<0\) immediately after \(T_*\). Hence the unconstrained rapidity and velocity reverse sign. Imposing the constraint \(\rho\ge0\) by absorption at the first hit, \(\rho_*(\tau)=\rho(\tau)\) for \(\tau<T_*\), \(\rho_*(\tau)=0\) for \(\tau\ge T_*\), gives a globally defined stopped solution with a **nonnegative complementarity reaction** \(q\ge0\) and \(q\,\rho_*=0\); the energy \(E_*=m\cosh\rho_*\) is strictly decreasing on \((0,T_*)\), constant \(m\) after \(T_*\), and the total released energy is exactly \(m(\cosh\rho_0-1)\). The stopping distance is finite.
* **Theorem B (negative initial slope, \(v_0<0\)).** The same stopping conclusion holds for the general solution \(\rho=\rho_0E_\alpha(-\lambda\tau^\alpha)+v_0\tau E_{\alpha,2}(-\lambda\tau^\alpha)\); in particular the first zero is again finite and the constrained solution has a nonnegative reaction.
* **Sharp order threshold.** Combined with the archived \(0<\alpha\le1\) result, the first rest time for \(v_0=0\) is infinite for \(0<\alpha\le1\) and finite for \(1<\alpha<2\). Thus \(\alpha=1\) is the sharp order threshold for finite stopping within the linear Caputo law (at \(\alpha=2\), \(E_2(-x)=\cos\sqrt{x}\) also has finite zeros).

All statements are proved below. Explicit constants are given for the lower bound \(T_*\ge(4\lambda)^{-1/\alpha}\), for a large-\(x\) negativity threshold \(X_\alpha\), and for the leading and subleading tail coefficients. Numerical checks in `verify.py` are independent diagnostics, not substitutes for proofs.

---

## 1. Caputo calculus of order \(1<\alpha<2\) and the equivalent Volterra problem

For \(1<\alpha<2\), \(T>0\), let
\[
I_{0+}^{\beta}f(t)=\frac{1}{\Gamma(\beta)}\int_0^t (t-s)^{\beta-1}f(s)\,ds,\qquad \beta>0,
\]
and let \(AC^1[0,T]\) denote the functions \(f\in C^1[0,T]\) with \(f'\in AC[0,T]\) (so \(f''\in L^1(0,T)\)). The left-sided Caputo derivative of order \(\alpha\) is
\[
{}^{C}D_{0+}^{\alpha}f(t)
 =I_{0+}^{2-\alpha}f''(t)
 =\frac{1}{\Gamma(2-\alpha)}\int_0^t(t-s)^{1-\alpha}f''(s)\,ds,
 \qquad t\in(0,T].
\tag{1.1}
\]
The Riemann–Liouville semigroup \(I_{0+}^{\alpha}I_{0+}^{2-\alpha}=I_{0+}^{2}\) gives, for \(f\in AC^1[0,T]\),
\[
I_{0+}^{\alpha}\,{}^{C}D_{0+}^{\alpha}f(t)
 =\int_0^t(t-s)f''(s)\,ds
 =f(t)-f(0)-f'(0)t.
\tag{1.2}
\]

The two-parameter Mittag–Leffler function is the entire function
\[
E_{\alpha,\beta}(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+\beta)},
\qquad E_\alpha(z):=E_{\alpha,1}(z).
\tag{1.3}
\]

### Lemma 1.1 (Caputo initial-value problem)

Let \(1<\alpha<2\), \(\lambda>0\), \(\rho_0,v_0\in\mathbb R\). The unique solution in \(AC^1[0,T]\) for every \(T>0\) of
\[
{}^{C}D_{0+}^{\alpha}\rho(t)=-\lambda\rho(t),\qquad t>0,
\qquad \rho(0)=\rho_0,\quad \rho'(0)=v_0,
\tag{1.4}
\]
is
\[
\rho(t)=\rho_0 E_\alpha(-\lambda t^\alpha)+v_0\,t\,E_{\alpha,2}(-\lambda t^\alpha).
\tag{1.5}
\]
In particular, for \(v_0=0\),
\[
\rho(t)=\rho_0E_\alpha(-\lambda t^\alpha),\qquad
\rho'(t)=-\rho_0\lambda\,t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha),
\tag{1.6}
\]
and \(\rho'(0)=0\). Moreover,
\[
\rho(t)=\rho_0-\frac{\rho_0\lambda}{\Gamma(1+\alpha)}t^\alpha+O(t^{2\alpha})\quad(t\downarrow0),
\qquad
\rho''(t)=-\frac{\rho_0\lambda}{\Gamma(\alpha-1)}t^{\alpha-2}+O(t^{2\alpha-2}).
\tag{1.7}
\]

**Proof.** By (1.2), equation (1.4) with the two initial data is equivalent to the weakly singular Volterra equation
\[
\rho(t)=\rho_0+v_0t-\frac{\lambda}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}\rho(s)\,ds.
\tag{1.8}
\]
The right-hand side of (1.5) belongs to \(AC^1[0,T]\) and satisfies (1.8) term by term: using
\[
I_{0+}^{\alpha}\bigl(t^{\alpha n}\bigr)
 =\frac{\Gamma(\alpha n+1)}{\Gamma(\alpha n+\alpha+1)}t^{\alpha(n+1)}
\]
on the series (1.3), and the analogous identity for \(tE_{\alpha,2}(-\lambda t^\alpha)\), one obtains
\[
I_{0+}^{\alpha}\rho(t)
 =-\frac{1}{\lambda}\bigl(\rho(t)-\rho_0-v_0t\bigr).
\]
Uniqueness in \(C[0,T]\) follows by iteration: if two solutions differ by \(w\), then from (1.8)
\[
|w(t)|\le\lambda I_{0+}^{\alpha}|w|(t)
 \le\frac{\lambda^n t^{\alpha n}}{\Gamma(\alpha n+1)}\|w\|_{C[0,T]}
 \longrightarrow0\qquad(n\to\infty).
\]
Formula (1.6) comes from differentiating the convergent series of \(E_\alpha(-\lambda t^\alpha)\) for \(t>0\), using
\[
\frac{d}{dz}E_\alpha(z)=\frac{1}{\alpha}E_{\alpha,\alpha}(z),
\qquad
\frac{d}{dt}\Bigl[t\,E_{\alpha,2}(-\lambda t^\alpha)\Bigr]
 =E_\alpha(-\lambda t^\alpha)
\tag{1.9}
\]
(the second identity is immediate term by term from (1.3)). The expansions (1.7) are the beginning of the convergent series of \(E_\alpha(-\lambda t^\alpha)\), differentiated twice. \(\square\)

For future use we record the differentiated Volterra identity, valid for \(t>0\) because \(I_{0+}^{\alpha}=I^1I_{0+}^{\alpha-1}\) and \(I_{0+}^{\alpha-1}\rho\) is continuous:
\[
\rho'(t)=v_0-\frac{\lambda}{\Gamma(\alpha-1)}\int_0^t(t-s)^{\alpha-2}\rho(s)\,ds .
\tag{1.10}
\]
The kernel \((t-s)^{\alpha-2}\) is integrable at \(s=t\) because \(\alpha>1\).

---

## 2. Exact representation and asymptotics of \(E_\alpha(-x)\) for \(1<\alpha<2\)

For \(x>0\) put
\[
L=x^{1/\alpha},\qquad
c_\alpha=-\cos\frac{\pi}{\alpha}>0,\qquad
s_\alpha=\sin\frac{\pi}{\alpha}>0,
\tag{2.1}
\]
(the signs hold because \(1<\alpha<2\) implies \(\pi/2<\pi/\alpha<\pi\)), and
\[
Q(u)=1+2u^\alpha\cos(\pi\alpha)+u^{2\alpha}
 =(u^\alpha+\cos\pi\alpha)^2+\sin^2(\pi\alpha)>0.
\tag{2.2}
\]

### Lemma 2.1 (exact contour representation of \(E_\alpha(-x)\))

For \(1<\alpha<2\) and \(x>0\),
\[
E_\alpha(-x)
 =\frac{2}{\alpha}\,e^{-c_\alpha L}\cos(s_\alpha L)
 +\frac{\sin(\pi\alpha)}{\pi}\int_0^\infty e^{-Lu}\,
   \frac{u^{\alpha-1}}{Q(u)}\,du .
\tag{2.3}
\]
In particular, the second term is strictly negative.

**Proof.** For \(0<\alpha<2\) and \(\beta>0\), Hankel's integral representation of the Mittag–Leffler function is
\[
E_{\alpha,\beta}(z)=\frac{1}{2\pi i}\int_{\mathcal H}
 e^{\zeta}\frac{\zeta^{\alpha-\beta}}{\zeta^\alpha-z}\,d\zeta,
\tag{2.4}
\]
where \(\mathcal H\) is a Hankel contour around the negative real axis; for small \(|z|\) it follows by expanding \((\zeta^\alpha-z)^{-1}\) and using Hankel's formula \(1/\Gamma(s)=\frac{1}{2\pi i}\int_{\mathcal H}e^\zeta\zeta^{-s}d\zeta\), and then by analytic continuation in \(z\).

Take \(\beta=1\), \(z=-x\). Since \(1<\alpha<2\), the equation \(\zeta^\alpha+x=0\) has the two simple roots
\[
\zeta_\pm=x^{1/\alpha}e^{\pm i\pi/\alpha}=Le^{\pm i\pi/\alpha},
\]
which lie in the slit plane \(|\arg\zeta|<\pi\). Deforming (2.4) to the boundary of the slit plane, the contribution at infinity vanishes because
\[
\left|\frac{\zeta^{\alpha-1}}{\zeta^\alpha+x}\right|=O(|\zeta|^{-1})
\]
on the contour and \(e^{\operatorname{Re}\zeta}\) decays away from the imaginary axis. The simple poles contribute
\[
\sum_{\pm}\frac{e^{\zeta_\pm}\,\zeta_\pm^{\alpha-1}}{\alpha\,\zeta_\pm^{\alpha-1}}
 =\frac{e^{\zeta_+}+e^{\zeta_-}}{\alpha}
 =\frac{2}{\alpha}e^{-c_\alpha L}\cos(s_\alpha L).
\tag{2.5}
\]
On the upper lip \(\zeta=re^{i\pi}\), \(r>0\),
\[
\operatorname{Im}\frac{e^{\zeta}\zeta^{\alpha-1}}{\zeta^\alpha+x}
 =-\frac{e^{-r}r^{\alpha-1}x\sin(\pi\alpha)}
        {D(x,r)} ,
\qquad
D(x,r)=r^{2\alpha}+2xr^\alpha\cos(\pi\alpha)+x^2 .
\tag{2.6}
\]
Since \(\sin(\pi\alpha)<0\), this imaginary part is positive; the orientation of the Hankel contour gives minus the jump \((1/\pi)\int_0^\infty\operatorname{Im}(\cdot)\,dr\), hence the cut contribution is
\[
\frac{\sin(\pi\alpha)}{\pi}\,x\int_0^\infty
 \frac{e^{-r}r^{\alpha-1}}{D(x,r)}\,dr .
\tag{2.7}
\]
The substitution \(r=Lu\), using \(x=L^\alpha\) and \(D(Lu,Lu^\alpha)=L^{2\alpha}Q(u)\), transforms (2.7) into the second term of (2.3). Thus (2.3) holds. \(\square\)

### Lemma 2.2 (Watson asymptotics and eventual negativity)

For \(1<\alpha<2\),
\[
E_\alpha(-x)
 =\frac{1}{\Gamma(1-\alpha)\,x}
  -\frac{\sin(2\pi\alpha)\Gamma(2\alpha)}{\pi x^2}
  +O(x^{-3}),\qquad x\to\infty.
\tag{2.8}
\]
In particular \(E_\alpha(-x)<0\) for all sufficiently large \(x\). More explicitly, put
\[
X_\alpha:=\max\left\{\frac{8\pi e}{|\sin(\pi\alpha)|},
\ \left(\frac{4\alpha}{c_\alpha}\right)^{2\alpha}\right\}.
\tag{2.9}
\]
Then \(X_\alpha\ge1\) and
\[
E_\alpha(-x)<0\qquad\text{for all }x\ge X_\alpha .
\tag{2.10}
\]

**Proof.** We use the elementary form of Watson's lemma: if \(g\) is continuous on \((0,\infty)\), integrable at infinity, and
\[
g(u)=c_1u^{\beta_1-1}+c_2u^{\beta_2-1}+O(u^{\beta_3-1})\qquad(u\downarrow0),
\qquad 0<\beta_1<\beta_2<\beta_3,
\]
then
\[
\int_0^\infty e^{-Lu}g(u)\,du
 =c_1\Gamma(\beta_1)L^{-\beta_1}
  +c_2\Gamma(\beta_2)L^{-\beta_2}
  +O(L^{-\beta_3})\qquad(L\to\infty).
\tag{2.11}
\]
Indeed, subtract the two leading terms; the remainder is bounded by \(C u^{\beta_3-1}\) near \(0\), so its integral over \((0,1]\) is \(O(L^{-\beta_3})\), while the integral over \([1,\infty)\) is \(O(e^{-L})\) and hence also \(O(L^{-\beta_3})\).

Apply (2.11) to
\[
g(u)=\frac{u^{\alpha-1}}{Q(u)}
 =u^{\alpha-1}\bigl(1-2\cos(\pi\alpha)u^\alpha+O(u^{2\alpha})\bigr)
 \qquad(u\downarrow0).
\]
Here \(g(u)\sim u^{-\alpha-1}\) at infinity, so it is integrable. With the substitution \(w=Lu\) in (2.3),
\[
\frac{\sin\pi\alpha}{\pi}\int_0^\infty e^{-Lu}\frac{u^{\alpha-1}}{Q(u)}\,du
 =\frac{\sin\pi\alpha}{\pi}\Bigl[
   \Gamma(\alpha)L^{-\alpha}
   -2\cos(\pi\alpha)\Gamma(2\alpha)L^{-2\alpha}
   +O(L^{-3\alpha})\Bigr].
\]
Since \(L^{-\alpha}=x^{-1}\) and \(\sin(\pi\alpha)\Gamma(\alpha)/\pi=1/\Gamma(1-\alpha)\) by the reflection formula, this proves (2.8) after absorbing the exponentially small residue term \(|R(x)|\le(2/\alpha)e^{-c_\alpha L}\) into \(O(x^{-3})\).

First, the second term defining \(X_\alpha\) ensures \(e^{-c_\alpha X_\alpha^{1/\alpha}}\le X_\alpha^{-2}\): writing \(y=X_\alpha^{1/\alpha}\) and using \(\log y\le2\sqrt y\) and \(y\ge(4\alpha/c_\alpha)^2\), one has \(c_\alpha y\ge2\alpha\log y=2\log X_\alpha\), which is equivalent to that inequality. For (2.10), use \(Q(u)\ge\sin^2(\pi\alpha)\) and also \(D(x,r)=(r^\alpha+x\cos\pi\alpha)^2+r^{2\alpha}\sin^2(\pi\alpha)\le(r^\alpha+x)^2\). For \(x\ge1\) and \(0\le r\le1\) this gives \(D(x,r)\le(x+1)^2\le4x^2\), while \(\int_0^1 e^{-r}r^{\alpha-1}\,dr\ge e^{-1}/\alpha\). Hence the negative second term in (2.3) satisfies
\[
\left|\frac{\sin\pi\alpha}{\pi}x\int_0^\infty
 \frac{e^{-r}r^{\alpha-1}}{D(x,r)}\,dr\right|
 \ge \frac{|\sin\pi\alpha|}{\pi}x\,
 \frac{e^{-1}/\alpha}{4x^2}
 =\frac{|\sin\pi\alpha|e^{-1}}{4\pi\alpha\,x}.
\tag{2.12}
\]
If \(x\ge X_\alpha\), the residue term has modulus at most \((2/\alpha)x^{-2}\), which is strictly smaller than the right-hand side of (2.12) by the first inequality in (2.9). Thus \(E_\alpha(-x)<0\). \(\square\)

### Lemma 2.3 (companion function \(E_{\alpha,2}\))

For \(1<\alpha<2\) and \(x>0\),
\[
E_{\alpha,2}(-x)
 =\frac{2}{\alpha L}\,e^{-c_\alpha L}\cos\!\left(s_\alpha L-\frac{\pi}{\alpha}\right)
 -\frac{\sin(\pi\alpha)}{\pi L}\int_0^\infty e^{-Lu}
   \frac{u^{\alpha-2}}{Q(u)}\,du ,
\tag{2.13}
\]
and
\[
E_{\alpha,2}(-x)=\frac{1}{\Gamma(2-\alpha)\,x}+O(x^{-2})>0
\qquad(x\to\infty).
\tag{2.14}
\]

**Proof.** Use (2.4) with \(\beta=2\), \(z=-x\). The residues of \(e^\zeta\zeta^{\alpha-2}/(\zeta^\alpha+x)\) at \(\zeta_\pm\) are \(e^{\zeta_\pm}/(\alpha\zeta_\pm)\), giving the first term of (2.13) after summing conjugates. On the upper lip, the extra factor \(\zeta^{\alpha-2}=r^{\alpha-2}e^{i\pi(\alpha-2)}\) yields
\[
\operatorname{Im}\frac{e^\zeta\zeta^{\alpha-2}}{\zeta^\alpha+x}
 =\frac{e^{-r}r^{\alpha-2}x\sin(\pi\alpha)}{D(x,r)} ,
\]
so the cut contribution is \(-\frac{\sin\pi\alpha}{\pi}x\int e^{-r}r^{\alpha-2}/D\,dr\); substituting \(r=Lu\) gives (2.13). Note that \(u^{\alpha-2}\) is integrable near \(0\) since \(\alpha>1\). Applying (2.11) with
\[
\frac{u^{\alpha-2}}{Q(u)}
 =u^{\alpha-2}-2\cos(\pi\alpha)u^{2\alpha-2}+O(u^{3\alpha-2})
\]
gives
\[
\int_0^\infty e^{-Lu}\frac{u^{\alpha-2}}{Q(u)}\,du
 =\Gamma(\alpha-1)L^{-(\alpha-1)}+O(L^{-(2\alpha-1)}),
\]
and multiplication by \(L^{-1}\) in (2.13) yields (2.14), using
\(-\sin(\pi\alpha)\Gamma(\alpha-1)/\pi=1/\Gamma(2-\alpha)\). \(\square\)

---

## 3. Main theorem: finite rest crossing and the absorbing impact law

### Theorem A (zero initial slope \(v_0=0\))

Let \(1<\alpha<2\), \(\lambda>0\), \(\rho_0>0\), and let
\[
\rho(t)=\rho_0E_\alpha(-\lambda t^\alpha),\qquad t\ge0 .
\]
Then:

1. \(\rho\in C^\infty(0,\infty)\cap AC^1_{\mathrm{loc}}[0,\infty)\) is the unique solution of
   \[
   {}^{C}D_{0+}^{\alpha}\rho=-\lambda\rho,\qquad
   \rho(0)=\rho_0,\quad\rho'(0)=0,
   \]
   with \(\rho'(0)=0\) finite and \(\rho''(t)=-\rho_0\lambda t^{\alpha-2}/\Gamma(\alpha-1)+O(t^{2\alpha-2})\to-\infty\) as \(t\downarrow0\).
2. Define
   \[
   T_*:=\inf\{t>0:\rho(t)\le0\}.
   \tag{3.1}
   \]
   Then \(0<T_*<\infty\), and
   \[
   0<\rho(t)\le\rho_0,\qquad \rho'(t)<0\qquad(0<t<T_*),
   \tag{3.2}
   \]
   \[
   \rho(T_*)=0,\qquad \rho'(T_*)<0,
   \tag{3.3}
   \]
   and \(\rho(t)<0\) for all \(t>T_*\) sufficiently close to \(T_*\). Thus the unconstrained velocity \(v=\tanh\rho\) reverses sign immediately after \(T_*\).
3. Explicit bounds and scaling:
   \[
   T_*\ge (4\lambda)^{-1/\alpha},\qquad
   T_*=\lambda^{-1/\alpha}x_1(\alpha),
   \tag{3.4}
   \]
   where \(x_1(\alpha)>0\) is the first positive zero of \(x\mapsto E_\alpha(-x)\) and \(x_1(\alpha)\ge1/4\). Moreover \(T_*<\infty\) and equivalently
   \[
   T_*\le (\lambda^{-1}X_\alpha)^{1/\alpha}
   \qquad\text{with }X_\alpha\text{ from (2.9).}
   \tag{3.5}
   \]
4. Tail as \(t\to\infty\):
   \[
   \rho(t)
    =-\frac{\rho_0}{\lambda|\Gamma(1-\alpha)|}\,t^{-\alpha}
     -\frac{\rho_0\sin(2\pi\alpha)\Gamma(2\alpha)}
            {\pi\lambda^2}\,t^{-2\alpha}
     +O(t^{-3\alpha}).
   \tag{3.6}
   \]
5. **Stopped solution and complementarity.** Define
   \[
   \rho_*(t)=
   \begin{cases}
   \rho(t),&0\le t\le T_*,\\
   0,&t\ge T_* .
   \end{cases}
   \tag{3.7}
   \]
   Then \(\rho_*\in C([0,\infty))\cap AC[0,T]\) for all \(T>0\), is \(C^2\) on \((0,T_*)\) and on \((T_*,\infty)\), has the finite derivative jump \(-\rho'(T_*)\) at \(T_*\), and \(\rho_*\ge0\). With the reaction
   \[
   q(t):={}^{C}D_{0+}^{\alpha}\rho_*(t)+\lambda\rho_*(t)
   \tag{3.8}
   \]
   one has \(q(t)=0\) on \((0,T_*)\) and, for every \(t>T_*\),
   \[
   q(t)={}^{C}D_{0+}^{\alpha}\rho_*(t)
       =\frac{1}{\Gamma(1-\alpha)}
        \int_0^{T_*}(t-s)^{-\alpha}\rho'(s)\,ds>0 .
   \tag{3.9}
   \]
   Thus the \(\rho\ge0\) constraint is viable with a nonnegative (strictly positive after absorption) reaction, and the complementarity \(\rho_*q=0\) holds away from \(t=T_*\).
6. **Energy and stopping distance.** With \(E_*=m\cosh\rho_*\),
   \[
   E_*(0)=m\cosh\rho_0,\qquad E_*(T_*)=m,\qquad
   E_*'(t)=m\sinh\rho_*(t)\,\rho_*'(t)<0\quad(0<t<T_*),
   \tag{3.10}
   \]
   and \(E_*(t)=m\) for \(t\ge T_*\). Hence \(E_*\) is nonincreasing and the total medium-frame energy transfer is exactly
   \[
   Q_{\mathrm{tot}}=E_*(0)-E_*(\infty)=m(\cosh\rho_0-1).
   \tag{3.11}
   \]
   The stopping distance is finite and equals
   \[
   s_*=\int_0^{T_*}\sinh\rho(s)\,ds\le T_*\sinh\rho_0 .
   \tag{3.12}
   \]
   The net four-momentum transferred to the medium is
   \[
   \Delta P^\mu_{\mathrm{med}}
    =m(\cosh\rho_0-1)U^\mu+m\sinh\rho_0\,N^\mu .
   \tag{3.13}
   \]

**Proof.**

*Part 1* is Lemma 1.1, and the jerk expansion is (1.7).

*Part 2.* By (1.10) with \(v_0=0\),
\[
\rho'(t)=-\frac{\lambda}{\Gamma(\alpha-1)}
 \int_0^t(t-s)^{\alpha-2}\rho(s)\,ds .
\tag{3.14}
\]
As long as \(\rho>0\) on \([0,t]\), the integral is strictly positive, so \(\rho'(t)<0\). Together with (1.8) with \(v_0=0\),
\[
\rho(t)=\rho_0-\lambda I_{0+}^{\alpha}\rho(t)\le\rho_0
\]
while \(\rho\ge0\) on \([0,t]\). This proves (3.2) on the interval before the first zero.

It remains to prove \(T_*<\infty\) and (3.3). By Lemma 2.2, \(E_\alpha(-x)<0\) for \(x\ge X_\alpha\); hence \(\rho(t)<0\) whenever \(\lambda t^\alpha\ge X_\alpha\), so \(T_*\le(\lambda^{-1}X_\alpha)^{1/\alpha}<\infty\). By continuity and \(\rho(0)=\rho_0>0\), one has \(\rho(T_*)=0\) and \(\rho>0\) on \([0,T_*)\). Formula (3.14) at \(t=T_*\) is legitimate because \(\rho(s)=O(T_*-s)\) near \(T_*\) (with \(\rho'\) bounded on \([0,T_*]\)) and hence the integrand is \(O((T_*-s)^{\alpha-1})\), integrable; the integral is strictly positive, so \(\rho'(T_*)<0\). Then \(\rho(T_*+\varepsilon)<0\) for small \(\varepsilon>0\), proving the sign change and velocity reversal.

*Part 3.* The lower bound follows from the power series: for \(0\le x\le1/4\),
\[
E_\alpha(-x)=1-\frac{x}{\Gamma(1+\alpha)}
 +\sum_{n\ge2}\frac{(-x)^n}{\Gamma(1+\alpha n)}
 \ge 1-x-\frac{x^2}{(1-x)\Gamma(1+\alpha)}
 \ge 1-x-\frac{x^2}{1-x}\ge\frac23>0,
\tag{3.15}
\]
because \(1+\alpha n\ge1+\alpha>2\) and \(\Gamma\) is increasing on \([2,\infty)\), so \(\Gamma(1+\alpha n)\ge\Gamma(1+\alpha)\ge\Gamma(2)=1\) for \(n\ge1\); this gives \(x_1(\alpha)\ge1/4\). Rescaling \(t\mapsto\lambda^{1/\alpha}t\) gives \(\rho(t;\lambda)=\rho(\lambda^{1/\alpha}t;1)\), hence \(T_*(\lambda)=\lambda^{-1/\alpha}x_1(\alpha)\). The upper bound is (3.5) from Lemma 2.2.

*Part 4* is Lemma 2.2 with \(x=\lambda t^\alpha\); the exponentially small residue term of (2.3) is absorbed into \(O(t^{-3\alpha})\).

*Part 5.* The Caputo derivative of \(\rho_*\) for \(t>T_*\) is computed distributionally from its second derivative: on \((0,T_*)\) it is \(\rho''\), at \(T_*\) there is the jump \([\,\rho_*'\,]_{T_*}=-\rho'(T_*)>0\) in the first derivative, and on \((T_*,\infty)\) it vanishes. Hence, for \(t>T_*\),
\[
{}^{C}D_{0+}^{\alpha}\rho_*(t)
 =\frac{1}{\Gamma(2-\alpha)}
 \left[
  \int_0^{T_*}(t-s)^{1-\alpha}\rho''(s)\,ds
  -\rho'(T_*)(t-T_*)^{1-\alpha}
 \right].
\]
Integration by parts, using \(\rho'(0)=0\), gives
\[
\int_0^{T_*}(t-s)^{1-\alpha}\rho''(s)\,ds
 =(t-T_*)^{1-\alpha}\rho'(T_*)
  +(1-\alpha)\int_0^{T_*}(t-s)^{-\alpha}\rho'(s)\,ds .
\]
The boundary terms at \(t=T_*\) cancel against \(-\rho'(T_*)(t-T_*)^{1-\alpha}\), leaving
\[
{}^{C}D_{0+}^{\alpha}\rho_*(t)
 =\frac{1-\alpha}{\Gamma(2-\alpha)}\int_0^{T_*}(t-s)^{-\alpha}\rho'(s)\,ds
 =\frac{1}{\Gamma(1-\alpha)}\int_0^{T_*}(t-s)^{-\alpha}\rho'(s)\,ds .
\]
Since \(\rho'(s)<0\) on \((0,T_*)\) and \(\Gamma(1-\alpha)<0\) for \(1<\alpha<2\), this is strictly positive; this is (3.9). On \((0,T_*)\), \(\rho_*=\rho\) solves the homogeneous equation, so \(q=0\). Since \(\rho_*=0\) for \(t>T_*\), \(\rho_*q=0\) there.

*Part 6.* On \((0,T_*)\), \(\rho>0\) and \(\rho'<0\), so
\[
\frac{d}{dt}\bigl(m\cosh\rho(t)\bigr)
 =m\sinh\rho(t)\,\rho'(t)<0 .
\]
At \(T_*\), \(u=U\), hence \(E=m\). After \(T_*\), \(\rho_*=0\), so \(E_*=m\) is constant. Integration gives (3.11). The displacement along \(N\) is \(\int_0^{T_*}\sinh\rho(s)\,ds\), finite because \(T_*<\infty\) and \(\sinh\rho\le\sinh\rho_0\); this is (3.12). The initial and final four-momenta are \(p(0)=m(\cosh\rho_0U+\sinh\rho_0N)\) and \(p(T_*)=mU\), so the medium absorbs (3.13). \(\square\)

### Theorem B (negative initial slope \(v_0<0\))

Let \(1<\alpha<2\), \(\lambda>0\), \(\rho_0>0\), \(v_0<0\), and let
\[
\rho(t)=\rho_0E_\alpha(-\lambda t^\alpha)
 +v_0\,t\,E_{\alpha,2}(-\lambda t^\alpha)
\]
be the unique solution of Lemma 1.1. Then:

1. As long as \(\rho(t)\ge0\) on \([0,t]\),
   \[
   0\le\rho(t)\le\rho_0+v_0t<\rho_0,\qquad \rho'(t)\le v_0<0 .
   \tag{3.16}
   \]
2. \(T_*:=\inf\{t>0:\rho(t)\le0\}\) is finite and positive, \(\rho(T_*)=0\), \(\rho'(T_*)<0\), and \(\rho<0\) just after \(T_*\).
3. As \(t\to\infty\),
   \[
   \rho(t)=\frac{v_0}{\lambda\Gamma(2-\alpha)}t^{1-\alpha}
    +\frac{\rho_0}{\lambda\Gamma(1-\alpha)}t^{-\alpha}
    +O(t^{-2\alpha})+O(t^{1-2\alpha}),
   \tag{3.17}
   \]
   whose leading term is negative because \(v_0<0\) and \(1-\alpha>-\alpha\); hence eventual negativity holds.
4. The stopped solution \(\rho_*\) of (3.7) has reaction \(q(t)={}^{C}D_{0+}^{\alpha}\rho_*(t)\) for \(t>T_*\) equal to
   \[
   q(t)=\frac{1}{\Gamma(1-\alpha)}
     \int_0^{T_*}(t-s)^{-\alpha}\rho'(s)\,ds
     -\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha}>0 .
   \tag{3.18}
   \]
   The energy \(m\cosh\rho_*\) is strictly decreasing while \(\rho_*>0\) and equals \(m\) after \(T_*\), with total release \(m(\cosh\rho_0-1)\).

**Proof.** The Volterra equation now reads
\[
\rho(t)=\rho_0+v_0t-\lambda I_{0+}^{\alpha}\rho(t),
\qquad
\rho'(t)=v_0-\lambda I_{0+}^{\alpha-1}\rho(t).
\]
If \(\rho\ge0\) on \([0,t]\), then \(I_{0+}^{\alpha}\rho\ge0\), \(I_{0+}^{\alpha-1}\rho\ge0\), giving (3.16). Finiteness of \(T_*\) and (3.17) follow from Lemma 2.2 and Lemma 2.3 with \(x=\lambda t^\alpha\): the term \(v_0 tE_{\alpha,2}(-\lambda t^\alpha)\) is asymptotic to \(v_0\lambda^{-1/\alpha}x^{1/\alpha}\cdot 1/(\Gamma(2-\alpha)x)=v_0t^{1-\alpha}/(\lambda\Gamma(2-\alpha))\), which dominates the \(t^{-\alpha}\) term and is negative. At \(T_*\), (1.10) gives \(\rho'(T_*)<0\) because \(\rho>0\) on \([0,T_*)\). For the reaction, the same distributional integration by parts as in Theorem A gives, for \(t>T_*\),
\[
{}^{C}D_{0+}^{\alpha}\rho_*(t)
 =\frac{1}{\Gamma(1-\alpha)}\int_0^{T_*}(t-s)^{-\alpha}\rho'(s)\,ds
 -\frac{v_0}{\Gamma(2-\alpha)}t^{1-\alpha}.
\]
Both terms are positive: the first because \(\rho'<0\) and \(\Gamma(1-\alpha)<0\), the second because \(v_0<0\) and \(\Gamma(2-\alpha)>0\). The energy statements follow from \(\rho>0,\rho'<0\) on \((0,T_*)\) exactly as in Theorem A. \(\square\)

---

## 4. Sharpness, scaling, and remarks

1. **Order threshold.** For \(0<\alpha<1\) the archived report proves \(E_\alpha(-\lambda t^\alpha)>0\) for all \(t\ge0\), and for \(\alpha=1\) the solution is \(\rho_0e^{-\lambda t}>0\). The present Theorem A proves a finite first rest time for every \(1<\alpha<2\) with \(v_0=0\). Hence, within the linear Caputo relaxation on proper time with zero initial slope, the threshold for finite stopping is exactly \(\alpha=1\): no finite rest time for \(0<\alpha\le1\), finite rest time for \(1<\alpha<2\) (and at \(\alpha=2\), \(E_2(-x)=\cos\sqrt{x}\) also has a finite first zero).
2. **Initial-jet migration.** For \(0<\alpha<1\) the archived model has \(\rho'(\tau)\sim-\frac{\lambda\rho_0}{\Gamma(\alpha)}\tau^{\alpha-1}\to-\infty\) at the start (singular acceleration). For \(1<\alpha<2\) with \(v_0=0\), \(\rho'(0)=0\) is finite (zero initial acceleration), but the jerk diverges as in (1.7): \(\rho''(t)\sim-\rho_0\lambda t^{\alpha-2}/\Gamma(\alpha-1)\to-\infty\). Thus the short-time singularity moves from the first to the second derivative when the order crosses the integer \(1\).
3. **Non-uniqueness of zeros is not claimed.** Theorem A stops at the first zero. For \(\alpha\) close to \(2\), \(E_\alpha(-x)\) may have several positive zeros; for instance the numerical check in `verify.py` shows two sign changes for \(\alpha=1.9\) (near \(x\approx2.33\) and \(x\approx19.2\)). The stopped solution ignores any later zeros, and the tail (3.6) guarantees eventual negativity but does not exclude oscillations at intermediate large \(x\). No uniqueness of \(x_1(\alpha)\) or global monotonicity of \(E_\alpha(-x)\) is asserted.
4. **No impulsive momentum transfer.** Since \(\rho_*\) is continuous and \(\rho_*(T_*)=0\), the four-velocity and four-momentum are continuous at \(T_*\): \(p(T_*)=mU\). The four-force has a finite jump from \(m\rho'(T_*)N\) to \(0\) but no delta function. Thus the absorbing impact law is a "soft stop" in momentum, while the Caputo memory leaves the positive reaction (3.9) after \(T_*\).
5. **Tail comparison with \(0<\alpha<1\).** In the archived regime the tail was positive and algebraic, \(\rho(\tau)\sim\rho_0\tau^{-\alpha}/(\lambda\Gamma(1-\alpha))>0\), with infinite displacement. In Theorem A the tail has the opposite sign, \(\rho(t)\sim-\rho_0t^{-\alpha}/(\lambda|\Gamma(1-\alpha)|)\) (the formula \(\Gamma(1-\alpha)<0\) for \(\alpha>1\) is the source of the reversal), and the constrained solution stops in finite time with finite displacement.

### Relation to archived work

The archived Part II report `smy3daw2a/m8/report.md` supplies the covariant rapidity model (0.1), the energy and speed interpretation, and the complete \(0<\alpha<1\) analysis (positivity, passivity, no finite stopping, algebraic tail, singular initial acceleration). None of those results is reproved here. The present report treats only the complementary order range \(1<\alpha<2\) listed as item 1 of the archived “What remains open”, adds the two-parameter Mittag–Leffler solution for the required initial derivative, proves the finite first rest time and stopping law, and identifies \(\alpha=1\) as the sharp order threshold between the two regimes. The model limitations (external fixed medium, radial sector) are inherited from the archive; the new complementarity reaction is a kinematic statement about the constrained Caputo equation, not a microscopic reservoir model.

---

## 5. Scope and limitations

* The result is restricted to the scalar radial rapidity model (0.1) with constant \(U^\mu,N^\mu\) inherited from the archived Part II report. It does not treat angular dynamics on the mass hyperboloid, time-dependent or non-inertial media, curved spacetime, or a closed reservoir with recoil.
* Theorem A is complete for the initial slope \(v_0=0\). Theorem B extends it to \(v_0<0\). The threshold in \(v_0\) for positivity on all of \([0,\infty)\) when \(v_0>0\) is not classified here; nor is a general \(0<\alpha<2\) short-time/long-time classification for positive \(v_0\) asserted.
* No assertion is made about the number of positive zeros of \(E_\alpha(-x)\) beyond the existence of the first one, nor about absence of oscillations in the tail region.
* The complementarity reaction \(q\ge0\) is a mathematical viability statement for the constraint \(\rho\ge0\); it is not derived from a microscopic reservoir model.
* No literature-priority claim is made. The classical ingredients are the Hankel representation of \(E_{\alpha,\beta}\), the reflection formula for \(\Gamma\), Watson's lemma and the Caputo calculus identities; these are used as tools, not claimed as new.

---

## 6. Verification

`verify.py` (mpmath, 35 decimal digits, no randomness) performs 18 independent checks:

* contour representation (2.3) against the power series of \(E_\alpha(-x)\) at several \((\alpha,x)\); maximum absolute discrepancy \(9.3\times10^{-36}\);
* companion representation (2.13) against the power series of \(E_{\alpha,2}(-x)\); maximum discrepancy \(2.5\times10^{-20}\);
* the two-term tail (2.8) for \(\alpha=1.3\), positivity of the \(E_{\alpha,2}\) tail (2.14), the negative leading tail for \(\alpha=1.5\), and the explicit threshold \(X_\alpha\) of (2.9)-(2.10) at \(\alpha=1.2,1.5,1.8\);
* Theorem A for \((\alpha,\lambda)=(1.1,1.3),(1.5,1.7),(1.9,0.8)\): first zero, \(\rho(T_*)\approx0\), positivity and strict decrease before \(T_*\), negative crossing slope, negativity just after \(T_*\), and lower bound \(T_*>(4\lambda)^{-1/\alpha}\);
* exact scaling \(T_*(\lambda)=\lambda^{-1/\alpha}x_1(\alpha)\); the series lower bound (3.15); the Volterra identity and derivative formula (1.8)/(1.10); the initial jerk coefficient in (1.7);
* the positive reaction (3.9) at several post-stopping times; strict energy decrease and total release (3.11); the finite stopping-distance bound (3.12);
* Theorem B for \(\alpha=1.5,\lambda=1.7,\rho_0=2,v_0=-0.8\): finite crossing, negative crossing slope, eventual negativity at \(x=400\), and positive reaction (3.18);
* the numerical illustration that \(E_{1.9}(-x)\) has at least two positive zeros.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 7. Summary of new results

* **Lemma 2.1 / 2.2 / 2.3:** exact contour representations for \(E_\alpha(-x)\) and \(E_{\alpha,2}(-x)\) in the sector \(1<\alpha<2\), explicit large-\(x\) asymptotics with a negative first coefficient for \(E_\alpha(-x)\) and a positive first coefficient for \(E_{\alpha,2}(-x)\), explicit negativity threshold \(X_\alpha\).
* **Theorem A:** finite first rest time \(T_*\), positivity and strict monotone decrease up to \(T_*\), negative crossing slope, explicit lower and upper bounds and scaling, tail with reversed sign, stopped solution with nonnegative complementarity reaction, exact energy release \(m(\cosh\rho_0-1)\), finite stopping distance, and singular initial jerk.
* **Theorem B:** extension to arbitrary negative initial slope \(v_0<0\).
* **Sharp order threshold:** finite stopping for \(v_0=0\) occurs exactly when \(\alpha>1\) in the linear Caputo family, completing the archived \(0<\alpha<1\) picture at the open boundary.
