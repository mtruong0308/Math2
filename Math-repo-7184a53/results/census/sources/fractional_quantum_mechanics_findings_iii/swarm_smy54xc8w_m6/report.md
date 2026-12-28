# Maximal regularity and sharp domain thresholds for the time-fractional probability source with unbounded self-adjoint generators

**Member:** m6, swarm `smy54xc8w` (direction `d10`).
**Target:** archived Part I open point 3 (`smy3ieoz7/m1`, §6): optimal Sobolev/operator-domain conditions for the fractional probability-source identity near \(t=0\) when \(H\) is unbounded and \(1/2<\alpha<1\).
**Status:** complete, self-contained proofs with explicit constants and a deterministic numerical verification (`verify.py`, output in `verification_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made.

---

## 0. Result in one page

Let \(\mathcal H\) be a complex Hilbert space, let \(H\) be self-adjoint (not necessarily bounded or bounded below), let \(0<\alpha<1\), \(T>0\), \(\beta>0\), and let \(u_0\in\mathcal H\). Use the spectral theorem to define
\[
 u(t):=E_{\alpha}\!\left(-i\beta Ht^{\alpha}\right)u_0,
 \qquad
 v(t):=t^{\alpha-1}E_{\alpha,\alpha}\!\left(-i\beta Ht^{\alpha}\right)u_0,
 \qquad 0<t<T .
\tag{0.1}
\]
Here \(E_{\alpha,\beta}(z)=\sum_{k=0}^{\infty}z^k/\Gamma(\alpha k+\beta)\) is the Mittag--Leffler function. In the application to the time-fractional Schr\"odinger equation one takes \(\beta=\tau^{1-\alpha}/\hbar\), \(u=\psi\), and \(v=\eta=D_{0+}^{1-\alpha}\psi\); then
\[
 u'(t)=-i\beta H\,v(t),\qquad 0<t<T.
\tag{0.2}
\]

**Main theorem (sharp maximal-regularity threshold).** Assume \(1/2<\alpha<1\). Let \(\mu_{u_0}\) be the spectral measure of \(u_0\) for \(H\), so that \(\|f(H)u_0\|^2=\int_{\mathbb R}|f(\lambda)|^2\,d\mu_{u_0}(\lambda)\). Then the following statements are equivalent:

1. \(u\in H^1\bigl((0,T);\mathcal H\bigr)\);
2. \(u'\in L^2\bigl((0,T);\mathcal H\bigr)\), and \(H v\in L^2\bigl((0,T);\mathcal H\bigr)\);
3. \(\displaystyle \int_{\mathbb R}|\lambda|^{1/\alpha}\,d\mu_{u_0}(\lambda)<\infty\);
4. \(\displaystyle u_0\in D\!\left(|H|^{1/(2\alpha)}\right)\).

When these conditions hold, (0.2) holds in \(L^2(0,T;\mathcal H)\), the scalar probability is absolutely continuous on \([0,T]\), and the global fractional probability-source identity holds:
\[
 \frac{d}{dt}\|u(t)\|^2
 = 2\operatorname{Re}\langle u(t),u'(t)\rangle
 = 2\operatorname{Re}\langle u(t),-i\beta H v(t)\rangle
 \quad\text{a.e. on }(0,T).
\tag{0.3}
\]
Moreover, the \(L^2\)-time norm of the source term is given by the exact spectral identity
\[
 \int_0^T \|u'(t)\|^2\,dt
 =\frac{\beta^{1/\alpha}}{\alpha}
 \int_{\mathbb R}|\lambda|^{1/\alpha}
 I_\alpha\!\left(\beta|\lambda|T^\alpha\right)\,d\mu_{u_0}(\lambda),
\tag{0.4}
\]
where
\[
 I_\alpha(Y):=\int_0^Y s^{\,1-1/\alpha}
 \left|E_{\alpha,\alpha}(-is)\right|^2\,ds,\qquad Y>0.
\tag{0.5}
\]
For every \(1/2<\alpha<1\), \(0<I_\alpha(Y)\le I_\alpha(\infty)<\infty\), and the substitution \(s=w^{1/(2-1/\alpha)}\) removes the mild endpoint singularity.

The threshold is sharp in three senses:

* For \(1/2<\alpha<1\), \(v\in L^2(0,T;\mathcal H)\) for **every** \(u_0\in\mathcal H\); exact sharpness is confined to \(u'\) (and \(Hv\)).
* If \(u_0\) is an eigenvector of \(H\) with nonzero eigenvalue and \(\alpha\le 1/2\), then \(u'\notin L^2(0,T;\mathcal H)\) (logarithmic divergence at \(\alpha=1/2\)).
* In the concrete case \(H=-\Delta\) on \(\mathbb T^d\) or \(\mathbb R^d\), condition 4 is exactly the Sobolev threshold \(u_0\in H^{1/\alpha}\). Since \(1/2<\alpha<1\) gives \(1<1/\alpha<2\), this is strictly weaker than \(u_0\in D(H)=H^2\). For every \(s<1/\alpha\) there is an explicit \(u_0\in H^s\) belonging to no \(L^2(0,T;\mathcal H)\) maximal-regularity class, and even to all \(H^s\) with \(s<1/\alpha\) while failing at \(s=1/\alpha\).

The proof reduces the Hilbert-space problem to one scalar integral and uses a self-contained contour estimate
\[
 \left|E_{\alpha,\alpha}(-iy)\right|
 \le \frac{\Gamma(\alpha+1)\sin(\pi\alpha)}
 {\pi\,y^2\cos^2(\pi\alpha)}
 +\frac{1}{\alpha}y^{(1-\alpha)/\alpha}
 e^{-y^{1/\alpha}|\cos(\pi/(2\alpha))|}
 \qquad(y>0,\ \tfrac12<\alpha<1)
\tag{0.6}
\]
for the Mittag--Leffler kernel on the imaginary axis.

---

## 1. Setting, notation, and archived inputs

### 1.1 Fractional operators and the Mittag--Leffler kernel

For \(0<\alpha<1\) and a Hilbert-space-valued function \(f\),
\[
 I_{0+}^{\alpha}f(t)=\frac1{\Gamma(\alpha)}
 \int_0^t (t-s)^{\alpha-1}f(s)\,ds,
 \qquad
 {}^{C}D_{0+}^{\alpha}f=I_{0+}^{1-\alpha}f',
 \qquad
 D_{0+}^{\alpha}f=\frac{d}{dt}I_{0+}^{1-\alpha}f .
\tag{1.1}
\]
The Riemann--Liouville derivative \(D_{0+}^{1-\alpha}\psi\) is the object \(\eta\) in the fractional flux/source identity of the archived report. For \(\alpha,\beta>0\),
\[
 E_{\alpha,\beta}(z)=\sum_{k=0}^{\infty}\frac{z^k}{\Gamma(\alpha k+\beta)}
\tag{1.2}
\]
is entire in \(z\), and \(E_\alpha:=E_{\alpha,1}\). Two classical identities used below are
\[
 \frac{d}{dt}E_\alpha(\lambda t^\alpha)
 =\lambda t^{\alpha-1}E_{\alpha,\alpha}(\lambda t^\alpha),
\tag{1.3}
\]
and, for \(\operatorname{Re}s>|\lambda|^{1/\alpha}\),
\[
 \int_0^\infty e^{-st}\,t^{\alpha-1}E_{\alpha,\alpha}(\lambda t^\alpha)\,dt
 =\frac{1}{s^\alpha-\lambda}.
\tag{1.4}
\]
These are quoted from the archived Part I report, equations (1.9)--(1.10); both also follow directly by termwise differentiation/integration using the Gamma recurrence.

### 1.2 Archived facts not reproved here

From the accepted archived Part I report (`smy3ieoz7/m1`):

* The time-fractional Schr\"odinger equation
  \[
  i\,\frac{\hbar}{\tau^{1-\alpha}}\,{}^{C}D_{0+}^{\alpha}\psi=H\psi
  \]
  with self-adjoint \(H\), \(\beta=\tau^{1-\alpha}/\hbar\), has the spectral solution
  \(\psi(t)=E_\alpha(-i\beta Ht^\alpha)\psi(0)\), and, in the smooth regime,
  \(\eta(t)=D_{0+}^{1-\alpha}\psi(t)=t^{\alpha-1}E_{\alpha,\alpha}(-i\beta Ht^\alpha)\psi(0)\)
  (archived §2.1, §3.1, Proposition 3.2 and its scalar derivation).
* From the accepted follow-up report `smy530777/m8`, \(|E_\alpha(-iy)|<1\) for all
  \(y>0\) and \(0<\alpha<1\); this supplies a uniform bound for the first Borel
  multiplier in Proposition 3 below.
* The local fractional continuity/source identity
  \(\partial_t|\psi|^2+\nabla\!\cdot j_f=S_f\) with
  \(j_f=-i\beta c(\overline\psi\nabla\eta-\psi\nabla\overline\eta)\) and
  \(S_f=2\beta[c\,\mathrm{Im}(\nabla\overline\psi\cdot\nabla\eta)-V\,\mathrm{Im}(\psi\overline\eta)]\)
  holds in the smooth classical regime (archived Theorem 3.1, equations (3.6)--(3.8)).
* For the zero-extended Riemann--Liouville/Marchaud datum, the scalar squared norm
  \(t^{2\alpha-2}|E_{\alpha,\alpha}(\lambda t^\alpha)|^2\) is integrable near \(0\)
  exactly when \(\alpha>1/2\) (archived Propositions 2.6--2.7).
* The open point addressed here is archived §6, item 3: for unbounded \(H\), the
  optimal Sobolev/domain conditions on the initial datum for the source identity near
  \(t=0\) were not established.

The present report does not re-prove the archived scalar results; it proves the sharp operator-valued maximal-regularity characterization (0.1)--(0.5), the contour bound (0.6), the exact spectral identity (0.4), and the Sobolev/counterexample corollaries.

### 1.3 What the global identity (0.3) has to do with the local source \(S_f\)

In the classical smooth regime, integrating the archived local identity over a torus (or over \(\mathbb R^d\), with the current decaying at infinity) gives
\[
 \frac{d}{dt}\|\psi(t)\|_2^2=\int S_f(t,x)\,dx .
\tag{1.5}
\]
Independently of that integration, \(\psi_t(t)=-i\beta H\eta(t)\) holds in the spectral sense, so the left side is formally \(2\operatorname{Re}\langle\psi,\psi_t\rangle\). Equation (0.3) makes this identity rigorous for unbounded \(H\), and conditions 1--4 give exactly when \(\psi_t\) and \(H\eta\) are square-integrable in time near \(t=0\).

---

## 2. Mittag--Leffler estimates on the imaginary axis

### Lemma 1 (contour bound for \(E_{\alpha,\alpha}\))

Let \(1/2<\alpha<1\). For every \(y>0\),
\[
 \left|E_{\alpha,\alpha}(-iy)\right|
 \le \frac{\Gamma(\alpha+1)\sin(\pi\alpha)}
 {\pi\,y^2\cos^2(\pi\alpha)}
 +\frac{1}{\alpha}\,y^{(1-\alpha)/\alpha}
 \exp\!\left(-y^{1/\alpha}\left|\cos\frac{\pi}{2\alpha}\right|\right).
\tag{2.1}
\]
Consequently one may take any \(C_\alpha\ge C_\alpha^{\rm expl}\), where
\[
 C_\alpha^{\rm expl}:=
 \max\left\{
 4\sum_{k=0}^{\infty}\frac{1}{|\Gamma(\alpha k+\alpha)|},\ 
 \frac{4\Gamma(\alpha+1)\sin(\pi\alpha)}{\pi\cos^2(\pi\alpha)}
 +\frac{4}{\alpha}\sup_{r\ge1}r^{\alpha+1}
 e^{-r|\cos(\pi/(2\alpha))|}
 \right\},
\tag{2.2}
\]
so that
\[
 \left|E_{\alpha,\alpha}(-iy)\right|
 \le C_\alpha^{\rm expl}(1+y)^{-2}\qquad(y\ge0).
\tag{2.2b}
\]
Indeed, for \(0\le y\le1\) the series gives
\(|E_{\alpha,\alpha}(-iy)|\le\sum_k|\Gamma(\alpha k+\alpha)|^{-1}\), while for
\(y\ge1\), \((1+y)^2\le4y^2\) and, with \(r=y^{1/\alpha}\),
\[
 y^{1+(1-\alpha)/\alpha}e^{-c_\alpha y^{1/\alpha}}
 =r^{\alpha+1}e^{-c_\alpha r},\qquad
 c_\alpha:=|\cos(\pi/(2\alpha))|.
 \]
Also \(|E_{\alpha,\alpha}(iy)|=|E_{\alpha,\alpha}(-iy)|\).

**Proof.** Take \(y>0\). By (1.4) with \(\lambda=-iy\), the function
\(g(t)=t^{\alpha-1}E_{\alpha,\alpha}(-iyt^\alpha)\) has Laplace transform
\(1/(s^\alpha+iy)\) on \(\operatorname{Re}s>y^{1/\alpha}\). The Bromwich inversion formula at \(t=1\) gives
\[
 E_{\alpha,\alpha}(-iy)
 =\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
 \frac{e^{s}}{s^\alpha+iy}\,ds ,
 \qquad c>y^{1/\alpha},
\tag{2.3}
\]
where \(s^\alpha\) is the principal power, \(\arg s\in(-\pi,\pi)\).

Because \(1/2<\alpha<1\), the principal branch of \(s^\alpha\) maps
\((-\pi,\pi)\) onto \((-\pi\alpha,\pi\alpha)\), which contains \(-\pi/2\). Hence the denominator has exactly one zero
\[
 s_0=y^{1/\alpha}e^{-\pi i/(2\alpha)},
 \qquad
 s_0^\alpha=-iy,
 \qquad
 \operatorname{Re}s_0
 =-y^{1/\alpha}\left|\cos\frac{\pi}{2\alpha}\right|<0.
\tag{2.4}
\]
Deform the vertical contour to the left around the branch cut \((-\infty,0]\) and this pole. The large left semicircle contributes \(o(1)\): away from the imaginary axis \(e^{\operatorname{Re}s}\) decays exponentially, while on a bounded neighbourhood of \(\pm iR\) the denominator is comparable to \(R^\alpha\), and the corresponding arc length is \(O(1)\).

The residue at \(s_0\) is
\[
 R_0=\frac{e^{s_0}}{\alpha s_0^{\alpha-1}}
 =\frac{1}{\alpha}s_0^{1-\alpha}e^{s_0},
\]
so
\[
 |R_0|\le \frac1\alpha\,y^{(1-\alpha)/\alpha}
 e^{-y^{1/\alpha}|\cos(\pi/(2\alpha))|}.
\tag{2.5}
\]
On the two banks \(s=-r\pm i0\) of the cut, \(r>0\), the values of the denominator are \(r^\alpha e^{\pm i\pi\alpha}+iy\). For \(0<\alpha<1\), \(\sin(\pi\alpha)>0\), and
\[
 \left|r^\alpha e^{-i\pi\alpha}+iy\right|^2
 =(r^\alpha-y\sin\pi\alpha)^2+y^2\cos^2(\pi\alpha)
 \ge y^2\cos^2(\pi\alpha)>0,
\tag{2.6}
\]
while the other bank is even larger. Therefore the difference of the two boundary values is bounded by
\[
 \left|\frac{1}{r^\alpha e^{i\pi\alpha}+iy}
 -\frac{1}{r^\alpha e^{-i\pi\alpha}+iy}\right|
 =\frac{2r^\alpha\sin(\pi\alpha)}
 {|r^\alpha e^{i\pi\alpha}+iy|\,|r^\alpha e^{-i\pi\alpha}+iy|}
 \le \frac{2r^\alpha\sin(\pi\alpha)}
 {y^2\cos^2(\pi\alpha)} .
\tag{2.7}
\]
Integrating against \(e^{-r}\) along the cut yields
\[
 \left|\frac{1}{2\pi i}\int_{\rm cut}\frac{e^s}{s^\alpha+iy}\,ds\right|
 \le \frac{\Gamma(\alpha+1)\sin(\pi\alpha)}
 {\pi y^2\cos^2(\pi\alpha)}.
\tag{2.8}
\]
Combining (2.5) and (2.8) proves (2.1).

For \(0\le y\le1\), \(E_{\alpha,\alpha}(-iy)\) is continuous (indeed entire in its argument), hence bounded by some \(M_\alpha\). For \(y\ge1\), the first term in (2.1) is \(O(y^{-2})\) and the second is bounded (indeed exponentially decaying in \(y^{1/\alpha}\)) and also \(O(y^{-2})\). Thus (2.2) follows after enlarging the constant. Finally, \(E_{\alpha,\alpha}\) has real Taylor coefficients, so \(E_{\alpha,\alpha}(\bar z)=\overline{E_{\alpha,\alpha}(z)}\), which gives the equality of moduli for \(\pm iy\). \(\square\)

*Remark.* The first term in (2.1) has an explicit constant; the pole term is the one produced by the zero of \(s^\alpha+iy\) and decays exponentially in \(y^{1/\alpha}\). For \(0<\alpha\le1/2\) that zero leaves the principal domain; the estimate here is deliberately restricted to the range \(1/2<\alpha<1\) in which the maximal-regularity threshold is nontrivial.

### Lemma 2 (finiteness and endpoint bounds for \(I_\alpha\))

Let \(1/2<\alpha<1\) and define \(I_\alpha(Y)\) by (0.5). Then:
\[
 0<I_\alpha(Y)\le I_\alpha(\infty)<\infty\qquad(Y>0),
\tag{2.9}
\]
and, putting \(q_\alpha:=2-1/\alpha\in(0,1)\),
\[
 I_\alpha(Y)=\frac{1}{q_\alpha}\int_0^{Y^{q_\alpha}}
 \left|E_{\alpha,\alpha}\!\left(-i u^{1/q_\alpha}\right)\right|^2 du.
\tag{2.10}
\]
There are constants \(0<d_\alpha\le C_\alpha'<\infty\) such that
\[
 d_\alpha Y^{q_\alpha}\le I_\alpha(Y)
 \le C_\alpha' Y^{q_\alpha}\qquad(0<Y\le1),
\tag{2.11}
\]
and \(I_\alpha(Y)\ge I_\alpha(1)>0\) for \(Y\ge1\). In particular,
\[
 I_\alpha(Y)\to I_\alpha(\infty)>0
 \quad\text{as }Y\to\infty,
 \qquad
 I_\alpha(Y)\sim \frac{Y^{q_\alpha}}
 {q_\alpha\,\Gamma(\alpha)^2}
 \quad\text{as }Y\downarrow0.
\tag{2.12}
\]

**Proof.** Since \(1/2<\alpha<1\), we have \(1<1/\alpha<2\), so the exponent \(1-1/\alpha\) in (0.5) lies in \((-1,0)\). Near \(s=0\), \(E_{\alpha,\alpha}(0)=1/\Gamma(\alpha)\ne0\), and the integrand behaves like a positive constant times \(s^{1-1/\alpha}\), which is integrable. At infinity, (2.2) gives
\[
 s^{1-1/\alpha}|E_{\alpha,\alpha}(-is)|^2
 \le C_\alpha^2 s^{-3-1/\alpha},
\tag{2.13}
\]
and \(-3-1/\alpha<-1\), so the integral converges. Its positivity follows from continuity of \(E_{\alpha,\alpha}\) near \(0\). This proves (2.9).

For (2.10), put \(q_\alpha=1+(1-1/\alpha)=2-1/\alpha\) and \(s=u^{1/q_\alpha}\). Then \(s^{1-1/\alpha}=u^{(q_\alpha-1)/q_\alpha}\) and \(ds=(1/q_\alpha)u^{1/q_\alpha-1}du\), so the powers of \(u\) cancel and (2.10) follows. Near \(u=0\), the integrand tends to \(1/\Gamma(\alpha)^2\) because \(1/q_\alpha>0\); this gives the small-\(Y\) asymptotic and both bounds in (2.11) by taking \(Y\le1\). Finally, \(I_\alpha(Y)\) is nondecreasing and tends to \(I_\alpha(\infty)\ge I_\alpha(1)>0\). \(\square\)

---

## 3. Operator-valued spectral calculus and the exact identity

### Proposition 3 (well-definedness of \(u,v,Hv\))

Let \(0<\alpha<1\), \(\beta>0\), let \(H\) be self-adjoint, and let \(u_0\in\mathcal H\). Define \(u(t)\) and \(v(t)\) by (0.1) using the Borel functional calculus. Then:

1. For each \(t>0\), the multipliers
   \[
   \lambda\mapsto E_\alpha(-i\beta\lambda t^\alpha),\quad
   \lambda\mapsto t^{\alpha-1}E_{\alpha,\alpha}(-i\beta\lambda t^\alpha),\quad
   \lambda\mapsto \lambda t^{\alpha-1}E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)
   \tag{3.1}
   \]
   are bounded on \(\mathbb R\); hence \(u(t),v(t),Hv(t)\in\mathcal H\).
2. For each \(t>0\), \(u\) is differentiable at \(t\) in \(\mathcal H\), with
   \[
   u'(t)=-i\beta H v(t).
   \tag{3.2}
   \]
3. For every \(t>0\),
   \[
   \|u'(t)\|^2
   =\beta^2\int_{\mathbb R}\lambda^2 t^{2\alpha-2}
   \left|E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)\right|^2
   \,d\mu_{u_0}(\lambda).
   \tag{3.3}
   \]

**Proof.** For \(y=\beta|\lambda|t^\alpha\ge0\), Lemma 1 for \(1/2<\alpha<1\) gives \(|E_{\alpha,\alpha}(-iy)|\le C_\alpha\). It also gives
\[
 |\lambda|t^{\alpha-1}|E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)|
 = \frac{y}{\beta t}|E_{\alpha,\alpha}(-i\,\mathrm{sgn}(\lambda)y)|
 \le \frac{C_\alpha}{\beta t}\cdot\frac{y}{(1+y)^2}
 \le \frac{C_\alpha}{\beta t}<\infty .
\tag{3.4}
\]
For the first multiplier, \(E_\alpha(-iy)\) is continuous and tends to \(0\) as \(|y|\to\infty\) along the imaginary axis (equivalently, it is bounded on \(\mathbb R\); for \(1/2<\alpha<1\) this also follows from the same Bromwich contour deformation with \(E_\alpha\)). Thus all three multipliers in (3.1) are bounded, proving item 1.

For item 2, differentiate the scalar series term by term using (1.3):
\[
 \frac{d}{dt}E_\alpha(-i\beta\lambda t^\alpha)
 =-i\beta\lambda\,t^{\alpha-1}
 E_{\alpha,\alpha}(-i\beta\lambda t^\alpha).
\tag{3.5}
\]
For a fixed \(t>0\), the difference quotients are dominated in spectral integral by the bound (3.4) uniformly in a neighbourhood of \(t\); dominated convergence in \(\lambda\) therefore justifies passage under the spectral integral and proves (3.2). Item 3 is then the spectral theorem applied to (3.2). \(\square\)

### Theorem 4 (sharp \(L^2\) maximal regularity)

Let \(1/2<\alpha<1\), \(T>0\), \(\beta>0\), and \(u_0\in\mathcal H\). For \(u,v\) as in (0.1), the following are equivalent:

\[
 \begin{array}{cl}
 \mathrm{(a)} & u\in H^1\bigl((0,T);\mathcal H\bigr);\\[2pt]
 \mathrm{(b)} & u'\in L^2\bigl((0,T);\mathcal H\bigr);\\[2pt]
 \mathrm{(c)} & \displaystyle \int_{\mathbb R}|\lambda|^{1/\alpha}\,d\mu_{u_0}(\lambda)<\infty;\\[4pt]
 \mathrm{(d)} & u_0\in D\!\left(|H|^{1/(2\alpha)}\right).
 \end{array}
\tag{3.6}
\]
Moreover, when these conditions hold, \(Hv= (i/\beta)u'\in L^2(0,T;\mathcal H)\), and the exact identity (0.4) holds. Independently of (c),
\[
 \int_0^T\|v(t)\|^2\,dt
 =\frac1\alpha\int_{\mathbb R}(\beta|\lambda|)^{-(2\alpha-1)/\alpha}
 I_\alpha(\beta|\lambda|T^\alpha)\,d\mu_{u_0}(\lambda)
 <\infty ,
\tag{3.7}
\]
where the \(\lambda=0\) contribution is interpreted by continuity and is finite; hence \(v\in L^2(0,T;\mathcal H)\) for every \(u_0\in\mathcal H\).

**Proof.** By Proposition 3 and Tonelli's theorem (all integrands are nonnegative),
\[
 \int_0^T\|u'(t)\|^2\,dt
 =\beta^2\int_{\mathbb R}\lambda^2
 \left[\int_0^T t^{2\alpha-2}
 \left|E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)\right|^2dt\right]d\mu_{u_0}(\lambda).
\tag{3.8}
\]
For \(\lambda\ne0\), substitute \(s=\beta|\lambda|t^\alpha\). As computed in the proof of Lemma 1, \(dt=(1/\alpha)(\beta|\lambda|)^{-1/\alpha}s^{1/\alpha-1}ds\), so
\[
 \beta^2\lambda^2
 \int_0^T t^{2\alpha-2}
 \left|E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)\right|^2dt
 =\frac{\beta^{1/\alpha}}{\alpha}\,|\lambda|^{1/\alpha}
 I_\alpha\!\left(\beta|\lambda|T^\alpha\right),
\tag{3.9}
\]
which is (0.4). (At \(\lambda=0\) the left side is zero, so no convention issue arises in (0.4).)

Now \(u\) is bounded and continuous on \((0,T)\) (the first multiplier is bounded and converges pointwise to \(1\)), and for every \(t>0\), \(u'(t)\) exists by (3.2). Hence (a) and (b) are equivalent by the vector-valued fundamental theorem of calculus. By (0.4), condition (b) holds if and only if the integral in (c) converges with the positive factor \(I_\alpha(\beta|\lambda|T^\alpha)\) inserted. To see that this is equivalent to the bare moment condition (c), choose \(R_0>0\) such that \(\beta R_0T^\alpha\ge1\).

* For \(|\lambda|\ge R_0\), Lemma 2 gives \(I_\alpha(\beta|\lambda|T^\alpha)\ge I_\alpha(1)>0\), so the integrand in (0.4) is bounded below by a constant times \(|\lambda|^{1/\alpha}\), and also bounded above by \(I_\alpha(\infty)|\lambda|^{1/\alpha}\).
* For \(|\lambda|<R_0\), put \(Y=\beta|\lambda|T^\alpha\le\beta R_0T^\alpha\), a fixed finite number. By (2.11) and continuity for \(Y\) in a compact interval, there are constants \(C_1,C_2>0\) such that \(I_\alpha(Y)\le C_1Y^{q_\alpha}\) when \(Y\le1\), and \(I_\alpha(Y)\le C_2\) when \(1\le Y\le\beta R_0T^\alpha\). On \(|\lambda|<(\beta T^\alpha)^{-1}\), the first case gives
  \[
  |\lambda|^{1/\alpha}I_\alpha(\beta|\lambda|T^\alpha)
  \le C_1(\beta T^\alpha)^{q_\alpha}|\lambda|^2,
  \tag{3.10}
  \]
  and because \(2>1/\alpha\), on the bounded interval this is bounded by a constant times \(|\lambda|^{1/\alpha}\). On the remaining compact interval, \(I_\alpha\) is bounded, so the integrand is bounded by a constant times \(|\lambda|^{1/\alpha}\).

Thus the two integrals are simultaneously finite, proving (b)\(\Leftrightarrow\)(c). By the spectral theorem, (c) and (d) are the same statement because \(u_0\in D(|H|^{1/(2\alpha)})\) means \(\int |\lambda|^{1/\alpha}\,d\mu_{u_0}<\infty\).

Finally, to prove (3.7), Tonelli gives
\[
 \int_0^T\|v(t)\|^2dt
 =\int_{\mathbb R}\left[\int_0^Tt^{2\alpha-2}
 |E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)|^2dt\right]d\mu_{u_0}(\lambda),
\]
and the same substitution yields, for \(\lambda\ne0\),
\[
 \int_0^T t^{2\alpha-2}|E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)|^2dt
 =\frac1\alpha(\beta|\lambda|)^{-(2\alpha-1)/\alpha}
 I_\alpha(\beta|\lambda|T^\alpha).
\tag{3.11}
\]
As \(\lambda\to0\), the right side tends to
\(T^{2\alpha-1}/((2\alpha-1)\Gamma(\alpha)^2)\), which is exactly the \(\lambda=0\) contribution. By (2.11), the function in braces is bounded near \(0\); at infinity it is bounded by \(C|\lambda|^{1/\alpha-2}\), and \(1/\alpha-2\in(-1,0)\), so it is bounded globally. Since \(\mu_{u_0}\) is finite, the integral converges. This proves (3.7) and completes the proof. \(\square\)

### Corollary 5 (global fractional probability-source identity)

Assume (3.6). Then \(t\mapsto\|u(t)\|^2\) is absolutely continuous on \([0,T]\), and
\[
 \|u(t)\|^2-\|u(0)\|^2
 =2\operatorname{Re}\int_0^t
 \langle u(s),-i\beta H v(s)\rangle\,ds,
 \qquad 0\le t\le T.
\tag{3.12}
\]
Equivalently, (0.3) holds a.e. In particular, the total fractional probability source
\[
 S_{\mathrm{tot}}(t):=2\operatorname{Re}\langle u(t),-i\beta Hv(t)\rangle
\tag{3.13}
\]
belongs to \(L^1(0,T)\).

**Proof.** Since \(u,u'\in L^2(0,T;\mathcal H)\), the scalar function \(M(t)=\|u(t)\|^2\) is in \(H^1(0,T)\) and \(M'(t)=2\operatorname{Re}\langle u(t),u'(t)\rangle\) a.e. Substituting \(u'=-i\beta Hv\) gives (3.12). The function \(t\mapsto\|u(t)\|\,\|u'(t)\|\) is in \(L^1\) by Cauchy--Schwarz, so \(S_{\mathrm{tot}}\in L^1\). \(\square\)

---

## 4. Concrete Sobolev threshold, sharpness, and counterexamples

### Corollary 6 (free Laplacian on \(\mathbb T^d\) or \(\mathbb R^d\))

Let \(H=-\Delta\) with its standard self-adjoint realization on \(\mathbb T^d\) or \(\mathbb R^d\). Then for \(1/2<\alpha<1\),
\[
 u\in H^1\bigl((0,T);L^2\bigr)
 \iff u_0\in H^{1/\alpha},
\tag{4.1}
\]
where \(H^{s}(\mathbb T^d)\) (respectively \(H^s(\mathbb R^d)\)) is the usual inhomogeneous Sobolev space. In Fourier coordinates,
\[
 \sum_{k\in\mathbb Z^d}|k|^{2/\alpha}|\widehat u_0(k)|^2<\infty
 \quad(\mathbb T^d),
 \qquad
 \int_{\mathbb R^d}|\xi|^{2/\alpha}|\widehat u_0(\xi)|^2\,d\xi<\infty
 \quad(\mathbb R^d),
\]
together with \(u_0\in L^2\). The exponent range is \(1<1/\alpha<2\).

**Proof.** For \(H=-\Delta\), the spectral variable is \(\lambda=|\xi|^2\) (or \(|k|^2\)). Thus
\[
 \int|\lambda|^{1/\alpha}d\mu_{u_0}
 =\int |\xi|^{2/\alpha}|\widehat u_0(\xi)|^2\,d\xi .
\]
Together with finiteness of \(\|u_0\|_2^2\), this is exactly the \(H^{1/\alpha}\) norm squared. The discrete torus case is identical. \(\square\)

### Corollary 7 (sharpness at the critical Sobolev exponent)

On \(\mathbb T^1=2\pi\mathbb Z\backslash\mathbb R\) let \(e_n(x)=(2\pi)^{-1/2}e^{inx}\), \(n\ge2\), and let \(H=-d^2/dx^2\), so \(He_n=n^2e_n\). Fix \(1/2<\alpha<1\) and set
\[
 c_n:=n^{-(\frac12+\frac1\alpha)},\qquad
 Z_\alpha:=\left(\sum_{n=2}^\infty c_n^2\right)^{1/2},\qquad
 u_0:=\frac1{Z_\alpha}\sum_{n=2}^\infty c_n e_n .
\tag{4.2}
\]
Then \(u_0\in H^s(\mathbb T^1)\) for every \(s<1/\alpha\), but \(u_0\notin H^{1/\alpha}(\mathbb T^1)\). Consequently \(u'\notin L^2(0,T;L^2)\) and \(Hv\notin L^2(0,T;L^2)\) for every \(T>0\), although every finite truncation has these properties and \(v\in L^2((0,T);L^2)\) for every \(u_0\in L^2\).

**Proof.** First,
\[
 \|u_0\|_2^2=\frac{\sum_{n\ge2}n^{-1-2/\alpha}}{Z_\alpha^2}=1<\infty.
\]
The \(H^s\) norm squared is proportional to
\[
 \sum_{n\ge2}n^{2s}c_n^2
 =\sum_{n\ge2}n^{\,2s-1-2/\alpha}.
\tag{4.3}
\]
This converges exactly when \(2s-1-2/\alpha<-1\), i.e. \(s<1/\alpha\); at \(s=1/\alpha\) the series is \(\sum n^{-1}\), which diverges. Equivalently,
\[
 \int |\lambda|^{1/\alpha}d\mu_{u_0}
 \propto \sum_{n\ge2}(n^2)^{1/\alpha}n^{-1-2/\alpha}
 =\sum_{n\ge2}\frac1n=\infty.
\tag{4.4}
\]
Theorem 4 now gives the failure of maximal \(L^2\)-regularity. \(\square\)

### Corollary 8 (failure at and below \(\alpha=1/2\))

If \(0<\alpha\le1/2\), let \(u_0\) be an eigenvector of \(H\) with eigenvalue \(\lambda\ne0\), normalized. Then for \(t>0\),
\[
 u'(t)=-i\beta\lambda\,t^{\alpha-1}E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)u_0,
\]
and therefore
\[
 \|u'(t)\|^2
 =\beta^2\lambda^2 t^{2\alpha-2}
 \left|E_{\alpha,\alpha}(-i\beta\lambda t^\alpha)\right|^2
 \sim \frac{\beta^2\lambda^2}{\Gamma(\alpha)^2}\,t^{2\alpha-2}
 \qquad(t\downarrow0).
\tag{4.5}
\]
Since \(2\alpha-2\le-1\), the time integral diverges (logarithmically at \(\alpha=1/2\) and as a power for \(\alpha<1/2\)). Thus \(u'\notin L^2(0,T;\mathcal H)\) even for an eigenstate, so \(1/2\) is the exact threshold below which the maximal-regularity question has no positive answer.

**Proof.** Immediate from (3.2), the series value \(E_{\alpha,\alpha}(0)=1/\Gamma(\alpha)\ne0\), and \(\int_0^T t^{2\alpha-2}dt=\infty\) for \(2\alpha-2\le-1\). \(\square\)

---

## 5. Remarks on constants, scope, and relation to the local source

1. **Constants.** The contour estimate (2.1) is fully explicit in \(\alpha\) and \(y\). The constant \(C_\alpha\) in (2.2) can be taken as the maximum of the right side of (2.1) times an appropriate \((1+y)^2\) factor on \(0\le y\le1\), together with an explicit polynomial/exponential bound for \(y\ge1\). The integral \(I_\alpha(\infty)\) is strictly positive and finite; its numerical values depend only on \(\alpha\), not on \(H\) or \(u_0\).
2. **Why \(L^2\) maximal regularity is the right condition.** The local source \(S_f\) contains the product of \(\psi\) and \(\eta\); globally, the probability balance is \(2\operatorname{Re}\langle u,-i\beta Hv\rangle\). For unbounded \(H\), the natural Hilbert-space regularity that makes this a genuine \(L^1\) source is \(u,u'\in L^2(0,T;\mathcal H)\), equivalently \(Hv\in L^2(0,T;\mathcal H)\). Theorem 4 characterizes that class exactly.
3. **No re-definition of the Caputo solution.** The spectral formula (0.1) is the one already used in archived Part I (2.2); no boundedness of \(H\) is assumed.
4. **Not claimed.** No claim is made that \(u_0\notin D(|H|^{1/(2\alpha)})\) prevents the scalar function \(\|u(t)\|^2\) from having a distributional derivative; the theorem concerns the \(L^2\)-time maximal regularity of \(u'\) and \(Hv\), equivalently the operator-valued source term. No claim of literature priority is made. The two-sided Marchaud/Weyl time operator and the \(1<\alpha\le2\) second-order Caputo branch are outside this report.

---

## 6. Numerical verification

`verify.py` is deterministic and uses only Python 3 with `mpmath`, `numpy`, and `scipy`. Its output is saved in `verification_output.txt` and ends with `ALL CHECKS PASSED`. It checks:

1. The contour bound (2.1) and the uniform bound (2.2) for \(\alpha\in\{0.60,0.70,0.80,0.90\}\) on a deterministic imaginary-axis grid, using high-precision Mittag--Leffler series.
2. Positivity, finiteness, monotonicity, the endpoint substitution (2.10), and the small-\(Y\) asymptotic (2.12) for \(I_\alpha(Y)\).
3. The exact spectral scaling identity (3.9): for several \(\alpha,\lambda,\beta,T\), direct quadrature of the left side agrees with the closed expression involving \(I_\alpha\).
4. The Tonelli identity (0.4) and the \(v\)-integral (3.7) on finite diagonal operators (finite sums over eigenvalues).
5. The sharp Sobolev counterexample (4.2): the critical series \(\sum 1/n\) diverges while every \(s<1/\alpha\) series converges; partial sums and exact comparison are printed.
6. The divergence of the time integral at \(\alpha=1/2\) (logarithmic) and at \(\alpha<1/2\) (power), checked against the exact scalar asymptotic (4.5).

The numerical tests corroborate the analytic identities and inequalities; they are not inputs to their proofs.

---

## 7. Sources

See `sources.md` for the separation between (i) archived Part I inputs, (ii) classical tools (spectral theorem, Laplace inversion, Gamma/Beta identities, Mittag--Leffler integral transform), and (iii) the new results proved here.
