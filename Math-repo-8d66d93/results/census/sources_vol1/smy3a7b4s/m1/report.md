# Causality, rate scaling, and memory-state classification of fractional friction laws

**Member:** m1 (swarm `smy3a7b4s`), direction d8.
**Scope.** This is an axis-1 constitutive/taxonomy report. It does not study passivity or storage/loss moduli of linear viscoelastic kernels (reserved to the linear contact direction) or dry-friction differential inclusions. It classifies the possible roles of fractional calculus in a friction constitutive law, the initial data and memory state they force, their exact behaviour under time rescaling, and the obstruction to finite-dimensional Markov realization. All statements below are proved from the definitions; standard classical inputs (fractional calculus formulas and Mittag–Leffler asymptotics) are identified in `references.md`.

---

## 1. Constitutive classes and causality

Throughout, \(T>0\), \(t\in[0,T]\), and histories are defined on \([0,T]\) with **zero prehistory**: \(v(s)=0\) for \(s<0\) (except for the Riemann–Liouville initial mode discussed in §2). Write
\[
  h_\beta(t):=\frac{t^{\beta-1}}{\Gamma(\beta)}\quad(\beta>0,\ t>0),
  \qquad
  (f*g)(t):=\int_0^t f(t-s)g(s)\,ds .
\]
For \(0<\alpha<1\), let
\[
  I^\beta f:=h_\beta*f,\qquad
  D_C^\alpha x:=I^{1-\alpha}x',\qquad
  D_{\rm RL}^\alpha x:=\frac{d}{dt}I^{1-\alpha}x ,
\]
on the natural domains: \(I^\beta\) on \(L^1(0,T)\), \(D_C^\alpha x\) on absolutely continuous \(x\), and \(D_{\rm RL}^\alpha x\) where \(I^{1-\alpha}x\) is absolutely continuous. These are the standard left-sided operators with base point \(0\).

### Definition 1.1 (causal friction constitutive operator)
Let \(\mathcal V\) be a set of velocity histories on intervals \([0,T]\). A map \(\mathcal F:\mathcal V\to L^1_{\rm loc}(0,\infty)\) (a.e. classes) is **causal** if for every \(T>0\), every \(t\in(0,T]\), and all \(v_1,v_2\in\mathcal V\),
\[
  v_1=v_2\ \text{a.e. on }(0,t)\quad\Longrightarrow\quad
  \mathcal F(v_1)=\mathcal F(v_2)\ \text{a.e. on }(0,t).
\]
A **pointwise algebraic friction law** is \(F(t)=\sigma(v(t))\) or a set-valued graph \(F(t)\in\sigma(v(t))\). A **regular linear hereditary law** is
\[
  F(t)=a\,v(t)+(k*v)(t),\qquad a\ge0,\quad k\in L^1_{\rm loc}(0,\infty),
\]
where \(a>0\) is an instantaneous term and \(a=0\) is purely hereditary. All laws in this report are causal on the indicated domains; the convolution laws depend on \(v|_{[0,t]}\), and Caputo/RL laws depend on \(x|_{[0,t]}\).

The four genuinely different placements of fractional calculus are:

| role | formula | causal? | memory kernel / state |
|---|---|---|---|
| (R1) pointwise algebraic friction | \(\sigma(v(t))\), e.g. Coulomb \(-μ\,\mathrm{Sgn}(v)\) | yes | none |
| (R2) hereditary velocity law | \(a v(t)+(k*v)(t)\) | yes | kernel \(k\) |
| (R3) Caputo/RL derivative of displacement | \(D_C^\alpha x=I^{1-\alpha}v\) or \(D_{\rm RL}^\alpha x\) | yes | \(h_{1-\alpha}\) plus initial mode |
| (R4) fractional internal-state relaxation | \(D_C^\alpha F+\lambda F=c\,v\) | yes | Mittag–Leffler kernel, infinite-dimensional |
| (R5) Caputo derivative of velocity | \(D_C^\beta v=I^{1-\beta}v'\) | yes (for \(v\in AC\)) | requires derivative of \(v\), not an \(L^1\) kernel on \(v\) |

The distinctions are not cosmetic: (R3) is a special case of (R2) with kernel \(h_{1-\alpha}\), whereas (R4) and (R5) are not, and the RL version of (R3) carries an extra initial-displacement mode.

---

## 2. Caputo versus Riemann–Liouville initial data

### Theorem 2.1 (Caputo–Riemann–Liouville dictionary)
Let \(x\in AC[0,T]\), \(x(0)=x_0\), and \(v=x'\) a.e. Then for a.e. \(t\in(0,T)\),
\[
  D_C^\alpha x(t)=(h_{1-\alpha}*v)(t),
  \qquad
  D_{\rm RL}^\alpha x(t)=(h_{1-\alpha}*v)(t)+x_0\,h_{1-\alpha}(t).
  \tag{2.1}
\]
In particular \(D_{\rm RL}^\alpha x=D_C^\alpha x+x_0\,t^{-\alpha}/\Gamma(1-\alpha)\).

#### Proof
Write \(x=x_0+y\), where \(y(0)=0\) and \(y(t)=\int_0^t v(s)\,ds\). By definition \(D_C^\alpha x=I^{1-\alpha}v=h_{1-\alpha}*v\). Also
\[
  I^{1-\alpha}x=x_0I^{1-\alpha}1+I^{1-\alpha}y.
\]
Since \(I^{1-\alpha}1=t^{1-\alpha}/\Gamma(2-\alpha)\), its derivative is
\((1-\alpha)t^{-\alpha}/\Gamma(2-\alpha)=t^{-\alpha}/\Gamma(1-\alpha)=h_{1-\alpha}(t)\).
Moreover \(I^{1-\alpha}y=I^{1-\alpha}I^1v=I^{2-\alpha}v\) by the integral semigroup; differentiating a fractional integral of order \(2-\alpha\in(1,2)\) gives \(I^{1-\alpha}v\). Thus (2.1) follows. \(\square\)

### Corollary 2.2 (initial-data consequences)
1. On \(AC[0,T]\) with \(x(0)=0\), the Caputo and Riemann–Liouville derivatives coincide. With \(x_0\ne0\) they differ by the singular but \(L^1(0,T)\)-integrable mode \(x_0t^{-\alpha}/\Gamma(1-\alpha)\).
2. For the constant rest trajectory \(x(t)\equiv x_0\ne0\), \(v=0\), one has
   \[
     D_C^\alpha x=0,\qquad D_{\rm RL}^\alpha x=x_0\,h_{1-\alpha}(t)\longrightarrow+\infty\quad(t\downarrow0).
   \]
   No causal convolution in \(v\) alone can reproduce the RL output on rest trajectories: every convolution \((k*v)\) vanishes when \(v=0\), whereas the RL output depends on \(x_0\).
3. The Caputo kernel \(h_{1-\alpha}=t^{-\alpha}/\Gamma(1-\alpha)\) is not integrable at infinity: \(\int_1^\infty h_{1-\alpha}(t)\,dt=\infty\). Under a constant velocity \(v(t)\equiv v_0\),
   \[
     D_C^\alpha x(t)=\frac{v_0\,t^{1-\alpha}}{\Gamma(2-\alpha)}\longrightarrow\infty ,
   \]
   while the RL law has the additional \(x_0\)-mode above.
Hence the Caputo law on \([0,T]\) encodes zero velocity prehistory before \(0\) plus the initial position only as a recovered state; the RL law requires an additional fractional initial value and cannot be reduced to a velocity convolution when \(x_0\ne0\).

#### Proof
Part 1 is (2.1). Part 2 is immediate since \(h_{1-\alpha}(t)=t^{-\alpha}/\Gamma(1-\alpha)\). Part 3: \(h_{1-\alpha}*v_0=v_0\int_0^t (t-s)^{-\alpha}/\Gamma(1-\alpha)\,ds=v_0t^{1-\alpha}/\Gamma(2-\alpha)\), which diverges as \(t\to\infty\) because \(1-\alpha>0\). \(\square\)

**Remark 2.3 (memory data).** For the Caputo law, the force at time \(t\) is determined by \(v|_{[0,t]}\); \(x_0\) enters only through the kinematics \(x=x_0+\int v\), not through the force. For the RL law, \(x_0\) is itself a memory datum producing a \(t^{-\alpha}\) force at rest. For the fractional internal-state law of §4, the initial internal stress \(F(0)\) is an additional independent memory datum.

---

## 3. Time rescaling and scale degrees

We isolate the two elementary rescalings that separate rate-independent from rate-dependent fractional laws.

### Definition 3.1 (scale degrees)
For a velocity history \(v\), \(c>0\), and \(\tau>0\), put
\[
  (A_cv)(t):=c\,v(t),\qquad (T_\tau v)(t):=v(t/\tau)
  \]
(extended by the natural interval change; zero prehistory is preserved). A causal map \(\mathcal F\) is **amplitude homogeneous of degree \(m\)** if \(\mathcal F(A_cv)=c^m\mathcal F(v)\) for all \(c>0\), and **time-scale homogeneous of degree \(d\)** if
\[
  \mathcal F(T_\tau v)(t)=\tau^d\,\mathcal F(v)(t/\tau)
  \qquad\text{for all }\tau>0,\ t\in(0,T).
  \tag{3.1}
\]
We write bidegree \((m,d)\) when both hold. In this language Coulomb friction \(\sigma(v)=-\mu\,\mathrm{Sgn}(v)\) has bidegree \((0,0)\); viscous drag \(\sigma(v)=-cv\) has \((1,0)\); a Stribeck law is time-degree \(0\) but is not amplitude homogeneous when its static/dynamic scale is fixed.

### Lemma 3.2 (scaling of fractional operators)
Let \(\beta>0\), \(v\in L^1(0,T)\) and \(v_\tau(t)=v(t/\tau)\). Then, whenever both sides are defined,
\[
  (I^\beta v_\tau)(t)=\tau^\beta\,(I^\beta v)(t/\tau).
  \tag{3.2}
\]
If \(x\in AC\), \(x'=v\), and \(x_\tau(t):=\tau x(t/\tau)\) (so \(x_\tau'=v_\tau\)), then
\[
  D_C^\alpha x_\tau(t)=\tau^{1-\alpha}(D_C^\alpha x)(t/\tau).
  \tag{3.3}
\]
If \(v\in AC\) and \(v(0)=0\), then
\[
  D_C^\beta v_\tau(t)=\tau^{-\beta}(D_C^\beta v)(t/\tau).
  \tag{3.4}
\]

#### Proof
For (3.2), substitute \(s=\tau r\):
\[
  (I^\beta v_\tau)(t)=\frac1{\Gamma(\beta)}\int_0^t(t-s)^{\beta-1}v(s/\tau)\,ds
  =\frac{\tau^\beta}{\Gamma(\beta)}\int_0^{t/\tau}(t/\tau-r)^{\beta-1}v(r)\,dr .
\]
For (3.3), choose a primitive \(x\) of \(v\) and put \(x_\tau(t):=\tau x(t/\tau)\); then \(x_\tau'=v_\tau\), so applying (3.2) with \(\beta=1-\alpha\) to \(v_\tau\) gives \(D_C^\alpha x_\tau=I^{1-\alpha}v_\tau=\tau^{1-\alpha}I^{1-\alpha}v(\cdot/\tau)=\tau^{1-\alpha}(D_C^\alpha x)(\cdot/\tau)\). For (3.4), write \(w=v_\tau\), so \(w'(t)=\tau^{-1}v'(t/\tau)=\tau^{-1}(v')_\tau(t)\). Then
\(D_C^\beta w=I^{1-\beta}w'=\tau^{-1}I^{1-\beta}(v')_\tau=\tau^{-1}\tau^{1-\beta}I^{1-\beta}v'(\cdot/\tau)=\tau^{-\beta}(D_C^\beta v)(\cdot/\tau)\) by (3.2). \(\square\)

### Theorem 3.3 (bidegree table for the basic linear laws)
On zero-prehistory histories where the operators are defined, with \(k=\kappa\,h_\gamma\), \(\gamma>0\), \(\kappa\ne0\):
1. A pointwise homogeneous law \(\sigma(cv)=c^m\sigma(v)\) has bidegree \((m,0)\).
2. The hereditary power law \(K_\gamma(v):=\kappa(h_\gamma*v)\) has bidegree \((1,\gamma)\):
   \[
     K_\gamma(A_av)=a\,K_\gamma(v),\qquad
     K_\gamma(T_\tau v)(t)=\tau^\gamma K_\gamma(v)(t/\tau).
   \tag{3.5}
   \]
3. In particular \(D_C^\alpha x=(h_{1-\alpha}*v)\) has bidegree \((1,1-\alpha)\), and \(I^\alpha v=(h_\alpha*v)\) has \((1,\alpha)\).
4. \(D_C^\beta v\) has amplitude degree \(1\) and time degree \(-\beta\) on \(AC\) histories with \(v(0)=0\).
5. A nonlinear Stribeck law which is not amplitude homogeneous still has time degree \(0\); in particular amplitude homogeneity is an independent constitutive choice from time-scale invariance.

#### Proof
The pointwise statements are immediate. For (3.5), use (3.2) with \(\beta=\gamma\); linearity gives amplitude degree \(1\) (with amplitude factor \(a\)), and \(\kappa h_\gamma\) has no other normalisation. Items 3 and 4 are the same identities with \(\gamma=1-\alpha\), \(\gamma=\alpha\) and (3.4). \(\square\)

**Remark 3.4 (uniqueness of power kernels).** The accepted prior investigation of dilation covariance in the project's Open Problem 7.3 inputs proves that among nonzero locally integrable causal additive kernels, the only nonzero kernel satisfying a nontrivial time-dilation covariance of the form \(T_kD_\lambda=\lambda^{-\gamma}D_\lambda T_k\) is \(k(t)=C t^{\gamma-1}\) (with \(C=1/\Gamma(\gamma)\) for the normalised fractional integral). Thus the power kernels in Theorem 3.3 are the unique scale-covariant linear hereditary laws; the role of Theorem 3.3 here is to place them in the bidegree taxonomy and to compare them with internal-state laws.

---

## 4. Fractional internal-state relaxation (R4)

The third placement of fractional calculus is an internal variable whose own relaxation is fractional. Let \(\alpha\in(0,1)\), \(\lambda>0\), \(c>0\), and consider
\[
  D_C^\alpha F(t)+\lambda F(t)=c\,v(t),\qquad F(0)=F_0 .
  \tag{4.1}
\]
This is a fractional Maxwell/fractional internal stress law: the input is velocity, the output is friction force, but the memory is generated by solving a fractional relaxation equation for \(F\), not by convolving \(v\) with a power kernel. We solve (4.1) completely.

### Theorem 4.1 (representation and kernel)
For every \(v\in C[0,T]\) and \(F_0\in\mathbb R\), the integral (Volterra) form of (4.1) has a unique continuous solution; when \(v\in AC[0,T]\) (in particular for piecewise \(C^1\) inputs and for constant or polynomial inputs) it lies in \(AC[0,T]\) and satisfies (4.1) a.e. It is given by
\[
  F(t)=F_0 E_\alpha(-\lambda t^\alpha)+c\,(k_{\alpha,\lambda}*v)(t),
  \qquad
  k_{\alpha,\lambda}(t):=t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha),
  \tag{4.2}
\]
where \(E_{\alpha,\beta}(z)=\sum_{n=0}^\infty z^n/\Gamma(\alpha n+\beta)\). Moreover \(k_{\alpha,\lambda}\in L^1_{\rm loc}(0,\infty)\); in fact \(k_{\alpha,\lambda}\) is nonnegative, \(k_{\alpha,\lambda}\in L^1(0,\infty)\), and
\[
  \int_0^\infty k_{\alpha,\lambda}(t)\,dt=\frac1\lambda .
  \tag{4.3}
\]
The standard Laplace symbols (for zero initial data) are
\[
  \mathcal L\{h_\gamma\}(s)=s^{-\gamma},\qquad
  \mathcal L\{k_{\alpha,\lambda}\}(s)=\frac1{s^\alpha+\lambda}\quad(\Re s>0).
  \tag{4.4}
\]

#### Proof
Applying \(I^\alpha\) to (4.1) and using the second fundamental theorem for Caputo derivatives on \(AC\) functions, \(I^\alpha D_C^\alpha F=F-F(0)=F-F_0\), gives the Volterra equation of the second kind
\[
  F=F_0\,\mathbf 1+c\,I^\alpha v-\lambda I^\alpha F .
  \]
The operator \(\lambda I^\alpha\) has norm at most \(\lambda T^\alpha/\Gamma(\alpha+1)\) on \(C[0,T]\), and iterating gives \(\|(\lambda I^\alpha)^n\|_\infty\le \lambda^nT^{\alpha n}/\Gamma(\alpha n+1)\to0\), so the Neumann series converges and the solution is unique. Writing \(I^{\alpha(n+1)}v=h_{\alpha(n+1)}*v\) gives the convolution series
\[
  F(t)=F_0\sum_{n=0}^\infty(-\lambda)^n h_{\alpha n+1}(t)
      +c\sum_{n=0}^\infty(-\lambda)^n(h_{\alpha(n+1)}*v)(t).
\]
The homogeneous series is exactly \(F_0E_\alpha(-\lambda t^\alpha)\); the convolution kernel series is
\(t^{\alpha-1}\sum_{n\ge0}(-\lambda t^\alpha)^n/\Gamma(\alpha(n+1))=k_{\alpha,\lambda}(t)\).
This proves (4.2) and local integrability near \(0\). The Laplace identity (4.4) is the standard Mittag–Leffler transform; positivity and \(L^1\)-integrability with total mass \(1/\lambda\) are standard consequences of the Bernstein–Widder/subordination representation of \(1/(s^\alpha+\lambda)\) (see `references.md`). \(\square\)

### Theorem 4.2 (step response, limits, and exact boundary layer)
Let \(v(t)\equiv v_0\) on \((0,T)\) and \(F_0=0\). Then
\[
  F_{\lambda,c,v_0}(t)=\frac{c v_0}{\lambda}\left(1-E_\alpha(-\lambda t^\alpha)\right).
  \tag{4.5}
\]
Consequently:
1. **Short time:** as \(t\downarrow0\),
   \[
     F(t)=\frac{c v_0\,t^\alpha}{\Gamma(\alpha+1)}
       -\frac{c v_0\lambda\,t^{2\alpha}}{\Gamma(2\alpha+1)}+O(t^{3\alpha}).
   \tag{4.6}
   \]
2. **Long time / saturation:** as \(t\to\infty\),
   \[
     F(t)=\frac{c v_0}{\lambda}
       -\frac{c v_0}{\lambda^2\Gamma(1-\alpha)}\,\frac1{t^\alpha}
       +O(t^{-2\alpha}).
   \tag{4.7}
   \]
   In particular \(F\) stays bounded, in contrast with the pure Caputo displacement law, whose constant-velocity response grows like \(t^{1-\alpha}\).
3. **Fast/weak relaxation limit:** for fixed \(t>0\) and \(T_0<\infty\),
   \[
     \lim_{\lambda\downarrow0}F_{\lambda,c,v_0}(t)
       =\frac{c v_0\,t^\alpha}{\Gamma(\alpha+1)}
   \tag{4.8}
   \]
   uniformly for \(t\in[0,T_0]\); the limit is \(c I^\alpha v_0\), the fractional integral law.
4. **Slow/strong relaxation limit:** for fixed \(t>0\), \(F\sim c v_0/\lambda\), and the exact boundary layer is
   \[
     F_{\lambda,c,v_0}(\lambda^{-1/\alpha}s)
       =\frac{c v_0}{\lambda}\bigl(1-E_\alpha(-s^\alpha)\bigr),
   \qquad s>0.
   \tag{4.9}
   \]
   Thus the memory time is \(\lambda^{-1/\alpha}\) and the plateau is \(c v_0/\lambda\), i.e. the quasi-static viscous value.

#### Proof
The Volterra representation gives \(F=c v_0\int_0^t s^{\alpha-1}E_{\alpha,\alpha}(-\lambda s^\alpha)\,ds\). The termwise identity
\[
  \frac{d}{dt}E_\alpha(-\lambda t^\alpha)
   =-\lambda\,t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)
\]
follows from differentiating the defining series; hence the integral equals \((1-E_\alpha(-\lambda t^\alpha))/\lambda\), giving (4.5). Formula (4.6) is the Taylor series \(E_\alpha(-x)=1-x/\Gamma(1+\alpha)+O(x^2)\) with \(x=\lambda t^\alpha\). Formula (4.7) is the standard algebraic asymptotic \(E_\alpha(-x)=1/(x\Gamma(1-\alpha))+O(x^{-2})\) for \(0<\alpha<1\). Formula (4.8) follows from the same series, uniformly on bounded \(t\). Formula (4.9) is just replacing \(t\) by \(\lambda^{-1/\alpha}s\) in (4.5). \(\square\)

### Theorem 4.3 (exact time-rescaling law of R4 and non-homogeneity)
For the solution operator \(\mathcal F_{\lambda,c}\) of (4.1) with \(F_0=0\),
\[
  \mathcal F_{\lambda,c}(T_\tau v)(t)
   =\tau^\alpha\,\mathcal F_{\lambda\tau^\alpha,c}(v)(t/\tau),
  \qquad \tau>0.
  \tag{4.10}
\]
Consequently, for \(\alpha\in(0,1)\), \(\lambda>0\), \(c>0\), the R4 law is amplitude homogeneous of degree \(1\) but has **no** time-scale degree \(d\) in the sense of (3.1).

#### Proof
Let \(G(s):=\mathcal F_{\lambda,c}(T_\tau v)(\tau s)\). Since \(T_\tau v(s)=v(s/\tau)\), the equation for \(G\) is obtained from \(D_C^\alpha[G(t/\tau)]=\tau^{-\alpha}(D_C^\alpha G)(t/\tau)\):
\[
  \tau^{-\alpha}D_C^\alpha G(s)+\lambda G(s)=c\,v(s),
  \qquad G(0)=0.
\]
Multiplying by \(\tau^\alpha\), \(H:=G/\tau^\alpha\) solves
\[
  D_C^\alpha H+\lambda\tau^\alpha H=c\,v,\qquad H(0)=0,
\]
so \(H=\mathcal F_{\lambda\tau^\alpha,c}(v)\), which is (4.10). To see that no fixed degree \(d\) works, take \(v\equiv1\). Then \(T_\tau v=v\), so (3.1) would give \(F_{\lambda,c}(t)=\tau^dF_{\lambda,c}(t/\tau)\) for all \(\tau\). Letting \(t\downarrow0\) and using (4.6) gives \(d=\alpha\); letting \(t\to\infty\) and using (4.7) gives \(1=\tau^\alpha\) for all \(\tau\), a contradiction. \(\square\)

### Theorem 4.4 (non-equivalence with power laws)
For \(\alpha,\beta,\gamma\in(0,1)\), none of the following linear laws can coincide for all smooth zero-history inputs, up to a nonzero scalar multiple, except for the tautological identity \(D_C^\alpha x=I^{1-\alpha}v\):
\[
  D_C^\alpha x,\qquad I^\gamma v,\qquad D_C^\beta v,\qquad
  \text{the R4 law }(D_C^\alpha F+\lambda F=c\,v).
\]
Moreover no R4 law with \(\alpha\in(0,1)\) is a finite sum of exponential kernels \(t\mapsto\sum a_je^{-\mu_jt}\).

#### Proof
On exponential-order inputs their Laplace symbols in \(\Re s>0\) are respectively
\[
  s^{\alpha-1},\qquad s^{-\gamma},\qquad s^\beta,\qquad
  \frac{c}{s^\alpha+\lambda}.
\]
As \(s\to0^+\) and \(s\to\infty\):
\[
\begin{array}{c|cc}
 & s\to0^+ & s\to\infty\\ \hline
s^{\alpha-1} & \infty & 0\\
s^{-\gamma} & \infty & 0\\
s^\beta & 0 & \infty\\
c/(s^\alpha+\lambda) & c/\lambda\in(0,\infty) & 0
\end{array}
\]
The first two have identical endpoint exponents only if \(\gamma=1-\alpha\), exactly the identity \(D_C^\alpha x=I^{1-\alpha}v\); if \(\gamma\ne1-\alpha\), their power exponents differ and they are unequal. The third has a different zero/infinity pattern from all the others. The fourth has a finite nonzero \(s\to0^+\) limit, which excludes the first three. Equality with a finite sum of exponentials would require a rational symbol; \(c/(s^\alpha+\lambda)\) is not rational for \(\alpha\in(0,1)\), as shown in Theorem 5.2 below. \(\square\)

**Remark 4.5 (summable versus non-summable memory).** Theorem 4.1 shows that R4 has a **summable** infinite memory kernel: \(k_{\alpha,\lambda}\in L^1(0,\infty)\) with total mass \(1/\lambda\). This is an exact qualitative separator from the pure Caputo displacement law (R3), whose kernel \(h_{1-\alpha}\notin L^1(0,\infty)\) gives unbounded response to constant velocity. Both are infinite-memory laws, but only R3 has non-integrable memory; R4 has a characteristic relaxation time \(\lambda^{-1/\alpha}\).

---

## 5. Memory-state dimension: when can a hereditary friction law have finite state?

A recurrent modelling claim is that a fractional friction law can be represented by a finite set of internal variables (generalised Maxwell/Prony elements, finite state-space). We make the claim precise and prove an exact obstruction.

### Definition 5.1 (finite-dimensional linear Markov realization)
A causal linear time-invariant law \(v\mapsto F\) has a **finite-dimensional Markov realization** if there exist \(d\in\mathbb N_0\), matrices \(A\in\mathbb R^{d\times d}\), \(B\in\mathbb R^{d\times1}\), \(C\in\mathbb R^{1\times d}\), \(D\in\mathbb R\), and a state \(z(t)\in\mathbb R^d\) satisfying
\[
  z'(t)=Az(t)+Bv(t),\qquad z(0)=z_0,\qquad F(t)=Cz(t)+Dv(t)
  \tag{5.1}
\]
a.e. on \(0<t<T\).

### Theorem 5.2 (rational-transfer criterion and fractional obstruction)
1. If a law satisfies (5.1), then its zero-initial-state transfer function is rational:
   \[
     \mathcal L\{F\}(s)=\left(D+C(sI-A)^{-1}B\right)\mathcal L\{v\}(s)
     \qquad(\Re s\ \text{large}).
     \tag{5.2}
   \]
2. Conversely, every scalar proper rational function \(R(s)\) is the transfer function of a finite-dimensional realization (5.1). Thus, among regular LTI hereditary laws with real kernels, finite-state realizable kernels are exactly finite real polynomial–exponential sums (real parts of finite sums \(\sum c_{j\ell}t^{\ell-1}e^{-\mu_jt}\))
   \[
     k(t)=\sum_{j}\sum_{\ell=1}^{m_j} t^{\ell-1}
        \bigl(A_{j\ell}\cos(\nu_jt)+B_{j\ell}\sin(\nu_jt)\bigr)e^{-\eta_jt}
     \quad(t>0),
   \tag{5.3}
   \]
   with real \(\eta_j,\nu_j,A_{j\ell},B_{j\ell}\), together with a possible instantaneous term \(D\,v(t)\) (a delta atom).
3. Neither the power-law law \(K_\gamma(v)=h_\gamma*v\) with \(\gamma\in(0,1)\) nor the R4 law with \(\alpha\in(0,1)\) has a finite-dimensional linear Markov realization.

#### Proof
For (1), solve the linear ODE in (5.1) with \(z_0=0\); Laplace transformation gives (5.2). For (2), partial fraction decomposition of a proper rational \(R(s)\) gives a finite sum of terms \(D+\sum c_{j\ell}(s+\mu_j)^{-\ell}\); each term is realised by a Jordan block companion matrix, and complex conjugate poles are combined into real \(2\times2\) blocks. Conversely the inverse Laplace transform of such a rational proper function is a finite sum of polynomial–exponential terms (plus a delta for \(D\)). Thus (5.3).
For (3), suppose \(K_\gamma(s)=s^{-\gamma}\) were rational. Then \(s^\gamma=1/K_\gamma(s)\) would be rational, say \(R(s)\). Along \(s\downarrow0\), \(s^\gamma\to0\), so \(R(s)\to0\). Write \(R(s)=s^mR_0(s)\) with \(m\in\mathbb Z\) and \(R_0(0)\) finite nonzero. Since \(R(s)\to0\), \(m\ge1\). Then \(s^{\gamma-m}\to R_0(0)\) would be required, which is impossible because \(\gamma\in(0,1)\) and \(m\ge1\) give \(\gamma-m<0\), so \(s^{\gamma-m}\to+\infty\). The same argument applies to \(s^\beta\) and to \(K_{\mathrm{R4}}(s)=c/(s^\alpha+\lambda)\): if this were rational \(R\), then \(s^\alpha=c/R(s)-\lambda\) would be rational with a zero of noninteger order \(\alpha\) at \(0\), the same contradiction. Therefore no finite state-space (5.1) can reproduce either law exactly for all inputs. \(\square\)

**Remark 5.3.** The theorem does not say that nonlinear or time-varying finite-state models can be excluded (their transfer functions need not be rational). It does say that **linear autonomous finite-state memory** is exactly finite exponential–polynomial memory, and that a power-law or Mittag–Leffler friction memory requires an infinite-dimensional history state. This is the state-space meaning of “fractional memory cannot be compressed to finitely many Maxwell elements”.

---

## 6. Nonlinear Stribeck friction: pointwise dissipation does not imply monotonicity or unique sliding

The friction class in axis 1 also contains smooth Stribeck laws. The following exact counterexample separates pointwise dissipativity from maximal monotonicity (subdifferential form) and from uniqueness of steady sliding.

### Proposition 6.1 (a dissipative, non-monotone Stribeck law)
Let \(g(r):=e^{-r}+r/4\) for \(r\ge0\), and define the **dissipative drag map** (the mechanical friction force on the body is its negative)
\[
  d(0):=0,\qquad
  d(v):=\operatorname{sign}(v)\,g(|v|)\quad(v\ne0).
  \tag{6.1}
\]
Then:
1. **Pointwise dissipative:** \(v\,d(v)=|v|\,g(|v|)>0\) for all \(v\ne0\).
2. **Not monotone:** \(g'(r)=-e^{-r}+1/4\) is negative for \(0<r<\ln4\), zero at \(r=\ln4\), and positive for \(r>\ln4\). Hence \(g\) decreases from \(1\) to \(g_{\min}=(1+\ln4)/4\approx0.59657\) on \((0,\ln4)\) and then increases to \(\infty\). For example, with \(v_1=0.1<v_2=0.5\), \(d(v_1)=g(0.1)\approx0.92984>d(v_2)=g(0.5)\approx0.73153\), so \((d(v_2)-d(v_1))(v_2-v_1)<0\). Thus \(d\) is not monotone and hence is not a maximal monotone graph on \(\mathbb R\), nor a subdifferential of a convex dissipation potential.
3. **Multiple steady sliding velocities:** for every applied force \(F\in(g_{\min},1)\), the steady balance \(F=d(v)\) has two distinct positive solutions \(v_1\in(0,\ln4)\), \(v_2\in(\ln4,\infty)\) (the physical force is \(-d(v)\), so \(F-d(v)=0\)). For \(F=0.8\), numerical roots are \(v_1=0.333043\ldots\) and \(v_2=3.001063\ldots\).

#### Proof
Part 1 is immediate. For part 2, \(g'(r)\) has exactly the stated sign; the product test uses \(0.1<0.5\). For part 3, \(g(0+)=1\), \(g(\ln4)=g_{\min}\), \(g\) is strictly decreasing on \((0,\ln4)\) and strictly increasing on \((\ln4,\infty)\) with \(g(r)\to\infty\); the intermediate value theorem gives exactly one solution in each interval for every \(F\in(g_{\min},1)\). \(\square\)

**Remark 6.2.** For Coulomb friction the dissipative drag map is \(d(v)=\mu\,\mathrm{Sgn}(v)=\partial(\mu|v|)\), which is maximal monotone; monotone Stribeck laws (nondecreasing \(d\)) are maximal monotone in one dimension when continuous and filled at \(0\) appropriately. Proposition 6.1 shows that pointwise positivity of dissipated power does not imply either property; it also gives two admissible steady speeds at the same applied force. This is a constitutive separation, independent of the oscillator/bifurcation analysis.

---

## 7. Failure of inheritance under fractional filtering

A natural claim is that composing a rate-independent dry-friction law with a fractional memory filter preserves rate-independence. The following exact example refutes it.

### Proposition 7.1 (fractional filtering of Coulomb friction breaks rate-independence)
Let \(\mu>0\), \(\alpha\in(0,1)\), \(\phi(v):=\mu\,\operatorname{sign}(v)\) (with \(\phi(0)=0\)), and define
\[
  \mathcal G_\alpha(v)(t):=(h_\alpha*\phi(v))(t)
   =\frac1{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}\mu\,\operatorname{sign}(v(s))\,ds .
  \tag{7.1}
\]
Then \(\mathcal G_\alpha\) is causal, amplitude homogeneous of degree \(0\) (for positive amplitude scalings), and satisfies
\[
  \mathcal G_\alpha(T_\tau v)(t)
   =\tau^\alpha\,\mathcal G_\alpha(v)(t/\tau).
  \tag{7.2}
\]
Hence its time-scale degree is \(\alpha\ne0\); it is not rate-independent in the sense of Definition 3.1.

#### Proof
Causality is clear. Since \(\operatorname{sign}(cv)=\operatorname{sign}(v)\) for \(c>0\), amplitude degree is \(0\). For (7.2), substitute \(s=\tau r\):
\[
  \mathcal G_\alpha(T_\tau v)(t)
  =\frac{\mu}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}\operatorname{sign}v(s/\tau)\,ds
  =\frac{\mu\,\tau^\alpha}{\Gamma(\alpha)}\int_0^{t/\tau}(t/\tau-r)^{\alpha-1}\operatorname{sign}v(r)\,dr
  =\tau^\alpha\mathcal G_\alpha(v)(t/\tau).
\]
To see it is not degree \(0\), take \(v\equiv1\). Then \(\mathcal G_\alpha(v)(t)=\mu t^\alpha/\Gamma(\alpha+1)\); the relation with \(d=0\) would give \(\mu t^\alpha/\Gamma(\alpha+1)=\mu(t/\tau)^\alpha/\Gamma(\alpha+1)\), false for \(\tau\ne1\). \(\square\)

**Remark 7.2.** The same calculation with \(I^\alpha\) shows that a fractional integral adds time degree \(+\alpha\), while a Caputo derivative of velocity adds \(-\beta\) (Theorem 3.3). Thus fractional operators change the rate-scaling degree by their order; they cannot be inserted into a rate-independent law without breaking exact time-rescaling invariance, unless the order is zero. This is the precise sense in which the common phrase “fractional damping preserves rate-independent friction” is false at the constitutive level.

---

## 8. Taxonomy summary and exact separations

The proved results give the following classification on zero-history smooth histories (with the indicated \(\alpha,\beta,\gamma\in(0,1)\), \(\lambda,c,\mu>0\)).

| class | representative | transfer symbol / kernel | amplitude degree \(m\) | time degree \(d\) | finite-state linear? | memory summability |
|---|---|---|---|---|---|---|
| local Coulomb | \(-\mu\,\mathrm{Sgn}(v)\) | none (algebraic) | \(0\) | \(0\) | yes (dim \(0\)) | none |
| local viscous | \(-cv\) | constant | \(1\) | \(0\) | yes | none |
| Stribeck (nonhomogeneous) | Prop. 6.1 | none | not homogeneous | \(0\) | yes (algebraic) | none |
| Caputo displacement | \(D_C^\alpha x\) | \(s^{\alpha-1}\), kernel \(h_{1-\alpha}\) | \(1\) | \(1-\alpha\) | no | \(\notin L^1(\infty)\) |
| fractional integral of velocity | \(I^\gamma v\) | \(s^{-\gamma}\), kernel \(h_\gamma\) | \(1\) | \(\gamma\) | no | \(\notin L^1(\infty)\) |
| Caputo velocity | \(D_C^\beta v\) | \(s^\beta\) | \(1\) | \(-\beta\) | no | derivative, not a kernel on \(v\) |
| RL displacement | \(D_{\rm RL}^\alpha x\) | \(s^{\alpha-1}\) plus \(x_0h_{1-\alpha}\) | \(1\) only if \(x_0=0\) | nonhomogeneous if \(x_0\ne0\) | no | non-summable plus initial mode |
| fractional internal relaxation | \(D_C^\alpha F+\lambda F=cv\) | \(c/(s^\alpha+\lambda)\), kernel \(k_{\alpha,\lambda}\) | \(1\) | none; exact \(\lambda\mapsto\lambda\tau^\alpha\) law (4.10) | no | \(k_{\alpha,\lambda}\in L^1\), mass \(c/\lambda\) |

Exact separations established:
1. **Initial-data separation** (Theorem 2.1/Corollary 2.2): Caputo and RL agree exactly on zero-position AC trajectories, and differ on rest trajectories with \(x_0\ne0\) by the singular mode \(x_0h_{1-\alpha}\). RL cannot be a convolution in \(v\) alone.
2. **Rate-scaling separation** (Theorem 3.3): pointwise algebraic laws have time degree \(0\); power hereditary laws have nonzero time degree equal to their kernel order; Caputo on velocity has negative degree; fractional internal relaxation has no fixed time degree but the exact parameter scaling (4.10). Thus the four placements of fractional calculus are pairwise distinguishable by scale degree, singularity or parameter law.
3. **Non-equivalence** (Theorem 4.4): no R4 law equals a pure Caputo displacement/velocity law or fractional integral law for any orders and nonzero scale; in particular the slow/fast limits (4.8)–(4.9) are genuine limits between different classes, not identities.
4. **State dimension** (Theorem 5.2): finite-dimensional linear Markov realization is equivalent to rational transfer (finite exponential–polynomial kernels); power laws and R4 are nonrational, hence require infinite-dimensional memory.
5. **Nonlinear monotonicity separation** (Proposition 6.1): pointwise dissipation does not imply monotonicity or a convex dissipation potential, and non-monotone Stribeck allows two steady speeds at one force.
6. **Non-inheritance** (Proposition 7.1): fractional filtering of Coulomb friction has time degree \(\alpha\ne0\), so rate-independence is not inherited.

---

## 9. What remains open

1. **Nonlinear finite-state realizations.** Theorem 5.2 is an exact no-go only for linear autonomous state-space realizations. Characterize which nonlinear finite-dimensional state models can reproduce the input–output map of R4 exactly; the linear obstruction does not by itself exclude nonlinear realizations.
2. **General Sonine kernels.** The power-kernel classification uses scale covariance. For a general Sonine pair \((k,\kappa)\) with \(k\not\sim t^{-\alpha}\), the time-rescaling degree is absent; a complete classification of their scale/limit behavior and of possible finite-state approximations is open (and overlaps the project's accepted Sonine program).
3. **Stribeck taxonomy in higher dimensions.** Monotonicity failure in \(\mathbb R\) is elementary; a complete two- or three-dimensional classification of maximal monotone friction graphs, normal cones, and uniqueness of steady sliding with non-monotone anisotropic Stribeck laws remains open.
4. **Full rate-independent hysteresis with fractional memory.** We have treated pointwise Coulomb and its fractional filtering. The classification of nonlinear play/stop or rate-state hysteresis operators composed with fractional kernels, including whether any nonlinear composition can restore bidegree \((0,0)\), is open (some rate-and-state aspects belong to the dedicated rate-and-state direction).
5. **Initial-data thermodynamics.** We characterized the initial modes algebraically (Caputo \(x_0\), RL fractional initial value, R4 \(F_0\)) but did not impose free-energy inequalities; the admissible subset of these initial data under a thermodynamic storage functional is the subject of separate contact/passivity work.
6. **Sharp kernel positivity.** We used standard Mittag–Leffler positivity/integrability for \(k_{\alpha,\lambda}\); analogous sharp criteria for general signed Sonine kernels remain part of the project's Open Problem 7.2/7.3 inputs.

---

## 10. Verification

The script `verify_taxonomy.py` (output in `verify_output.txt`, 40-digit mpmath) checks:
- formula (2.1) on a quadratic \(x(t)=a+bt+ct^2\), including numerical differentiation of \(I^{1-\alpha}x\);
- the time-rescaling degree of \(h_\gamma*v\) and of \(D_C^\alpha v\);
- the FIRE scaling law (4.10) for three polynomial velocity histories, the step formula (4.5), the short-time/long-time limits, the \(\lambda\downarrow0\) limit and the boundary layer (4.9);
- the non-monotone Stribeck roots and monotonicity failure;
- positivity and the explicit integral identity for \(k_{\alpha,\lambda}\) on finite intervals.

All numerical identities agree to at least \(10^{-6}\) (most to \(10^{-25}\) or better); the exact symbolic identities are proved in the text. No committed project files were modified.
