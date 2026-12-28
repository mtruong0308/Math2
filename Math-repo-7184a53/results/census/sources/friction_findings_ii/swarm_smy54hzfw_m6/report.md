# No finite-dimensional nonlinear state realization of the R4 fractional relaxation element

**Member:** m6 (swarm `smy54hzfw`), direction `d2` (target FR1).  
**Status:** complete no-go theorem, explicit sharpness examples, deterministic verification script.

**Scope and relation to the prior volume.** In `.ultramath/smy3a7b4s/m1/report.md` (Part I of the verified friction volume), Theorem 5.2 excludes only *linear* finite-dimensional Markov realizations of the R4 law; Remark 5.3 explicitly leaves nonlinear finite-dimensional realizations open. The present report settles that question for several natural classes of nonlinear autonomous finite-dimensional models. It uses the prior R4 kernel and step-response formulas as classical/accepted inputs and does not reprove the archived linear obstruction. No literature-priority claim is made.

---

## 1. The R4 element and its elementary properties

Let \(0<\alpha<1\), \(\lambda>0\), \(c>0\), and let
\[
  h_\beta(t):=\frac{t^{\beta-1}}{\Gamma(\beta)}\quad(\beta>0,\ t>0),
  \qquad
  (f*g)(t):=\int_0^t f(t-s)g(s)\,ds .
\]
The Caputo derivative based at \(0\) is \(D_C^\alpha x=I^{1-\alpha}x'=h_{1-\alpha}*x'\) on absolutely continuous \(x\). The R4 law is
\[
  D_C^\alpha F+\lambda F=c\,v,\qquad F(0)=0,\qquad t>0,
  \tag{1.1}
\]
where \(v\) is the input (velocity) and \(F\) the output (internal friction force). We consider zero initial internal state; the linear input-output map is denoted \(\mathcal R_{\alpha,\lambda,c}:v\mapsto F\).

### Lemma 1.1 (Volterra solution and kernel)
For every \(v\in C[0,T]\) there is a unique continuous solution \(F\in C[0,T]\) of the integral form of (1.1):
\[
  F=c\,I^\alpha v-\lambda\,I^\alpha F,\qquad I^\alpha f=h_\alpha*f .
  \tag{1.2}
\]
It is
\[
  F(t)=c\,(k_{\alpha,\lambda}*v)(t),\qquad
  k_{\alpha,\lambda}(t):=t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha),
  \tag{1.3}
\]
where \(E_{\alpha,\beta}(z)=\sum_{n\ge0}z^n/\Gamma(\alpha n+\beta)\) is the Mittag-Leffler function.

**Proof.** The operator \(\lambda I^\alpha\) on \(C[0,T]\) has norm at most \(\lambda T^\alpha/\Gamma(\alpha+1)\), and \((I^\alpha)^n=I^{\alpha n}\) has norm at most \(T^{\alpha n}/\Gamma(\alpha n+1)\). Thus the Neumann series
\[
  F=\sum_{n=0}^\infty(-\lambda I^\alpha)^n(cI^\alpha v)
   =c\sum_{n=0}^\infty(-\lambda)^n h_{\alpha(n+1)}*v
\]
converges uniformly and gives the unique fixed point. Since
\[
  k_{\alpha,\lambda}(t)=\sum_{n=0}^\infty(-\lambda)^n
  \frac{t^{\alpha(n+1)-1}}{\Gamma(\alpha(n+1))},
\]
this is exactly (1.3). \(\square\)

### Lemma 1.2 (step response, short-time bound, explicit constants)
For the constant input \(v(t)\equiv v_0\ne0\) and zero initial state,
\[
  F_{v_0}(t)=\frac{c v_0}{\lambda}\bigl(1-E_\alpha(-\lambda t^\alpha)\bigr)
  =\frac{c v_0}{\lambda}\sum_{m=1}^\infty
    \frac{(-\lambda t^\alpha)^m}{\Gamma(\alpha m+1)} .
  \tag{1.4}
\]
Moreover
\[
  F_{v_0}'(t)=c v_0\,t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)
  \sim \frac{c v_0}{\Gamma(\alpha)}\,t^{\alpha-1}\qquad(t\downarrow0),
  \tag{1.5}
\]
so \(F_{v_0}\) is not Lipschitz at \(0\). Explicitly, put
\[
  g_*:=e^{-1}-e^{-2}>\frac15,\qquad
  B_*:=\frac1{g_*}=\frac{e^2}{e-1}<4.31 .
  \tag{1.6}
\]
For every \(s\ge1\), \(\Gamma(s)\ge g_*\) because
\(\Gamma(s)\ge\int_1^2 e^{-t}\,dt=g_*\). Consequently, for
\(0\le x\le\tfrac12\),
\[
  \left|1-E_\alpha(-x)-\frac{x}{\Gamma(\alpha+1)}\right|
  \le \sum_{n\ge2}\frac{x^n}{\Gamma(\alpha n+1)}
  \le \frac{B_*x^2}{1-x}\le 2B_*x^2<9x^2 .
  \tag{1.7}
\]
Therefore, whenever
\[
  0<t\le T,\qquad
  t^\alpha\le\frac{1}{18\,\lambda\,\Gamma(\alpha+1)},
  \tag{1.8}
\]
one has
\[
  \bigl|F_{v_0}(t)\bigr|
  \ge \frac{c|v_0|}{2\Gamma(\alpha+1)}\,t^\alpha,
  \qquad
  \frac{|F_{v_0}(t)|}{t}
  \ge \frac{c|v_0|}{2\Gamma(\alpha+1)}\,t^{\alpha-1}\longrightarrow+\infty .
  \tag{1.9}
\]
**Proof.** Formula (1.4) follows from Lemma 1.1 by summing the Neumann series for \(v\equiv v_0\). Differentiation termwise gives (1.5). For (1.7), the series for \(E_\alpha\) gives
\(1-E_\alpha(-x)-x/\Gamma(\alpha+1)=-\sum_{n\ge2}(-x)^n/\Gamma(\alpha n+1)\). The estimate follows from \(1/\Gamma(\alpha n+1)\le B_*\) for \(n\ge2\) and \(\sum_{n\ge2}x^n\le x^2/(1-x)\). Under (1.8), \(x=\lambda t^\alpha\le 1/(18\Gamma(\alpha+1))\le 1/(18g_*)<1/2\). Also
\(9\lambda t^{2\alpha}=9x\,t^\alpha\le t^\alpha/(2\Gamma(\alpha+1))\). Hence
\[
  \bigl|F_{v_0}(t)-\frac{c v_0 t^\alpha}{\Gamma(\alpha+1)}\bigr|
  =\frac{c|v_0|}{\lambda}
   \left|1-E_\alpha(-x)-\frac{x}{\Gamma(\alpha+1)}\right|
  \le 9c|v_0|\lambda t^{2\alpha}
  \le \frac{c|v_0|t^\alpha}{2\Gamma(\alpha+1)},
\]
which gives (1.9). \(\square\)

### Lemma 1.3 (transfer function and non-rationality)
The kernel \(k_{\alpha,\lambda}\) belongs to \(L^1_{\rm loc}(0,\infty)\), and for \(\Re s>0\),
\[
  \widehat k_{\alpha,\lambda}(s)
  =\int_0^\infty e^{-st}k_{\alpha,\lambda}(t)\,dt
  =\frac1{s^\alpha+\lambda}.
  \tag{1.10}
\]
Thus the zero-state R4 transfer function is
\[
  K_{\rm R4}(s)=\frac{c}{s^\alpha+\lambda}
  \qquad(\Re s>0),
  \tag{1.11}
\]
and it is not rational. More precisely, no rational function \(R(s)\) can satisfy \(R(s)=K_{\rm R4}(s)\) for all sufficiently large positive \(s\).

**Proof.** The Neumann series of Lemma 1.1 has Laplace transform
\[
  \sum_{n=0}^\infty(-\lambda)^n s^{-\alpha(n+1)}
  =\frac1{s^\alpha+\lambda}
  \qquad(|s|>\lambda^{1/\alpha}),
\]
and analytic continuation gives (1.10). If a rational function \(R\) equals \(K_{\rm R4}\), then as \(s\to+\infty\) one has \(R(s)\to0\), so its Laurent expansion at infinity is \(R(s)=\sum_{j=m}^{M}r_js^{-j}\) with integer \(m\ge1\) and \(r_m\ne0\). But \(K_{\rm R4}(s)=c s^{-\alpha}(1+O(s^{-\alpha}))\) has leading exponent \(-\alpha\), and \(\alpha\in(0,1)\) is not an integer. This is impossible. \(\square\)

### Lemma 1.4 (future-tail injectivity)
Let \(0<T_0<T_1\), \(v\in C[0,T_0]\), and extend \(v\) by \(0\) outside \([0,T_0]\). Put
\[
  y(t):=c\int_0^{T_0}k_{\alpha,\lambda}(t-r)v(r)\,dr
  =c\,(k_{\alpha,\lambda}*v)(t)\qquad(t\ge0).
  \tag{1.12}
\]
If \(y(t)=0\) for all \(t\in(T_0,T_1)\), then \(v\equiv0\) on \([0,T_0]\).

**Proof.** The function \(k_{\alpha,\lambda}\) is real analytic on \((0,\infty)\) (its convergent series is a power series in \(t^\alpha\) multiplied by \(t^{\alpha-1}\)). Since \(t-r\ge t-T_0>0\) for \(t>T_0\) and \(r\in[0,T_0]\), differentiation under the integral shows that \(y\) is real analytic on \((T_0,\infty)\). Vanishing on the nonempty open interval \((T_0,T_1)\) forces \(y\equiv0\) on \((T_0,\infty)\). Hence \(y\) is supported in \([0,T_0]\).

Let \(Y(s)=\int_0^{T_0}e^{-st}y(t)\,dt\) and \(V(s)=\int_0^{T_0}e^{-st}v(t)\,dt\). Both are entire functions of \(s\). For \(\Re s>0\), the convolution theorem and (1.10) give
\[
  Y(s)=\frac{c\,V(s)}{s^\alpha+\lambda},
  \qquad\text{hence}\qquad
  s^\alpha Y(s)=cV(s)-\lambda Y(s).
  \tag{1.13}
\]
The right side is entire. Suppose \(Y\not\equiv0\), and let \(m\ge0\) be the order of its zero at \(0\): \(Y(s)=a_m s^m+O(s^{m+1})\), \(a_m\ne0\). Then with the principal branch on \(\mathbb C\setminus(-\infty,0]\),
\[
  s^\alpha Y(s)=a_m s^{m+\alpha}+O(s^{m+\alpha+1}),
  \qquad a_m\ne0 .
\]
Since \(m+\alpha\notin\mathbb Z\), the function \(s^\alpha Y(s)\) has nontrivial monodromy around \(0\) and cannot coincide on a slit neighborhood of \(0\) with an entire function. This is a contradiction. Thus \(Y\equiv0\), and (1.13) gives \(V\equiv0\). By uniqueness of the Laplace transform, \(v=0\) a.e.; since \(v\) is continuous, \(v\equiv0\). \(\square\)

---

## 2. Finite-dimensional autonomous models and the no-go theorems

A finite-dimensional autonomous state model of dimension \(d\ge1\) is
\[
  x'(t)=f(x(t),u(t)),\qquad x(0)=x_0,\qquad
  y(t)=h(x(t),u(t)),
  \tag{2.1}
\]
where \(\Omega\subset\mathbb R^d\) is open, \(x_0\in\Omega\), \(U\subset\mathbb R\) is an open interval containing \(0\), \(f:\Omega\times U\to\mathbb R^d\), and \(h:\Omega\times U\to\mathbb R\). (The case of vector inputs is analogous; scalar input suffices here.) We do not require linearity.

### Theorem 2.1 (topological memory-state obstruction)
Let \(d\ge1\), let \(f\) be locally Lipschitz on \(\Omega\times U\), and let \(h\) be arbitrary. Suppose there exists \(T_1>0\) such that for every continuous input \(u:[0,T_1]\to U\) with sufficiently small \(\|u\|_\infty\), the solution of (2.1) exists on \([0,T_1]\) and
\[
  h(x(t),u(t))
  =c\int_0^t k_{\alpha,\lambda}(t-r)u(r)\,dr
  \qquad(0\le t\le T_1).
  \tag{2.2}
\]
Then this is impossible, for every \(d<\infty\). In particular, no polynomial or rational autonomous state model can reproduce the R4 input-output map on an open neighborhood of zero input.

**Proof.** Fix \(0<T_0<T_1\), for instance \(T_0=T_1/2\). Choose \(d+1\) continuous functions \(\psi_0,\dots,\psi_d\) supported in \([0,T_0]\) that are linearly independent on \([0,T_0]\) (for example \(\psi_j(t)=t^j(1-t/T_0)_+\)). For \(a=(a_0,\dots,a_d)\in\mathbb R^{d+1}\) with \(\|a\|\) small, define
\[
  u_a(t)=\sum_{j=0}^d a_j\psi_j(t)\quad(0\le t\le T_0),
  \qquad u_a(t)=0\quad(T_0<t\le T_1).
  \tag{2.3}
\]
Then \(u_a\in C[0,T_1]\) and takes values in \(U\) for \(\|a\|\) small. Define
\[
  \Phi(a):=x_{u_a}(T_0)\in\Omega .
  \]
Local Lipschitz continuity of \(f\) gives continuous dependence of the solution on the input, so \(\Phi\) is continuous on a small ball \(B_\varepsilon\subset\mathbb R^{d+1}\).

We claim \(\Phi\) is injective. If \(\Phi(a)=\Phi(b)\), then the two solutions have the same state at time \(T_0\) and the same future input \(u(t)=0\) for \(t>T_0\); by uniqueness they coincide on \([T_0,T_1]\). Therefore their outputs coincide on \([T_0,T_1]\). Put \(v=u_a-u_b\), supported in \([0,T_0]\). By linearity of the R4 map and (2.2), the output difference is exactly
\[
  y_v(t)=c\int_0^{T_0}k_{\alpha,\lambda}(t-r)v(r)\,dr,
\]
which vanishes for \(t\in(T_0,T_1)\). Lemma 1.4 gives \(v\equiv0\) on \([0,T_0]\). Since \(\psi_0,\dots,\psi_d\) are linearly independent, \(a=b\). Thus \(\Phi:B_\varepsilon\to\mathbb R^d\) is continuous and injective.

But an open ball in \(\mathbb R^{d+1}\) cannot admit a continuous injective map into \(\mathbb R^d\) (this is the standard codimension form of Brouwer's invariance of domain: compose with the inclusion \(\mathbb R^d\hookrightarrow\mathbb R^{d+1}\) into a hyperplane). Contradiction. \(\square\)

**Remark 2.1a.** The proof uses the full richness of the input space only through the \((d+1)\)-parameter family (2.3). No regularity of the readout \(h\) is assumed; in particular \(h\) may be discontinuous or depend directly on \(u\).

### Theorem 2.2 (short-time Lipschitz obstruction; polynomial/rational no-go without equilibrium)
Let \(d\ge1\), let \(f:\Omega\times U\to\mathbb R^d\) be continuous, and let \(h:\Omega\times U\to\mathbb R\) be continuous and locally Lipschitz in its first variable on compact subsets of \(\Omega\times U\). Fix \(v_0\in U\setminus\{0\}\). Then no solution of (2.1) with the constant input \(u(t)\equiv v_0\) on \((0,T]\) can satisfy
\[
  h(x(t),v_0)=F_{v_0}(t)\qquad(0<t\le T),
  \tag{2.4}
\]
where \(F_{v_0}\) is the R4 step response (1.4). Consequently, no finite-dimensional autonomous state model with polynomial or rational \(f,h\) (on any domain on which the trajectory exists and denominators do not vanish) can reproduce the R4 step response, even if zero input is not an equilibrium and even if solutions are not unique.

**Proof.** Let \(K=x([0,T])\subset\Omega\); it is compact. Since \(f\) is continuous, \(M:=\sup_{K}|f(z,v_0)|<\infty\). From \(x(t)=x_0+\int_0^t f(x(s),v_0)\,ds\) we get
\[
  |x(t)-x(s)|\le M|t-s|\qquad(0\le s<t\le T).
  \tag{2.5}
\]
Let \(L\) be a Lipschitz constant for \(h(\cdot,v_0)\) on \(K\). Then for \(0<s<t\le T\),
\[
  |h(x(t),v_0)-h(x(s),v_0)|\le LM(t-s).
  \tag{2.6}
\]
Using \(F_{v_0}(t)\to0\) as \(t\downarrow0\) and \(x(t)\to x_0\), we obtain \(h(x_0,v_0)=0\), hence by (2.6)
\[
  |F_{v_0}(t)|=|h(x(t),v_0)|\le LM\,t\qquad(0<t\le T).
  \tag{2.7}
\]
If \(LM=0\), then \(F_{v_0}\equiv0\) on \((0,T]\), contradicting (1.9). If \(LM>0\), set
\[
  t_*:=\min\left\{
    \frac{T}{2},\
    \left(\frac{1}{18\lambda\Gamma(\alpha+1)}\right)^{1/\alpha},\
    \left(\frac{c|v_0|}{4\Gamma(\alpha+1)LM}\right)^{1/(1-\alpha)}
  \right\}>0 .
  \tag{2.8}
\]
Then \(t_*\le T/2<T\), condition (1.8) holds, and \(t_*^{\alpha-1}\ge 4\Gamma(\alpha+1)LM/(c|v_0|)\). By (1.9),
\[
  |F_{v_0}(t_*)|
  \ge \frac{c|v_0|}{2\Gamma(\alpha+1)}t_*^\alpha
   =\frac{c|v_0|}{2\Gamma(\alpha+1)}t_*^{\alpha-1}t_*
  \ge 2LM\,t_* > LM\,t_* ,
\]
contradicting (2.7). \(\square\)

**Corollary 2.2a (polynomial/rational state spaces).** Polynomial and rational vector fields \(f\) are continuous; polynomial and rational readouts \(h\) are locally Lipschitz on every compact set where denominators are nonzero. Hence Theorem 2.2 excludes all of them at once. Their nonlinearity cannot generate the \(t^\alpha\) singular short-time response of R4.

### Theorem 2.3 (linearization rigidity and rational transfer)
Let \(f,h\) be \(C^1\) on \(\Omega\times U\), let \(x_0\in\Omega\) be an equilibrium for zero input, \(f(x_0,0)=0\), and let \(h(x_0,0)=0\). Suppose (2.1) reproduces R4 on every finite horizon: for every \(T>0\), every \(\varphi\in C_c^\infty(0,T)\) with \(\|\varphi\|_\infty\) small enough, and all \(|\varepsilon|\le\varepsilon_0\),
\[
  h(x(t),\varepsilon\varphi(t))
  =\mathcal R_{\alpha,\lambda,c}(\varepsilon\varphi)(t)
  \qquad(0\le t\le T).
  \tag{2.9}
\]
Then the transfer function of \(\mathcal R_{\alpha,\lambda,c}\) must be proper rational. For the R4 operator this is impossible by Lemma 1.3. Hence no \(C^1\) finite-dimensional autonomous model at rest can reproduce R4 even on all small smooth inputs.

**Proof.** Fix a nonzero \(\varphi\in C_c^\infty(0,\infty)\) with small norm, and let \(T\) exceed its support. For \(u_\varepsilon=\varepsilon\varphi\), the solution exists for \(|\varepsilon|\le\varepsilon_0\) by continuous dependence and stays in a compact tube around the equilibrium trajectory \(x\equiv x_0\). Standard \(C^1\) dependence on the parameter \(\varepsilon\) gives
\[
  x_\varepsilon(t)=x_0+\varepsilon\eta(t)+o(\varepsilon)\quad\text{in }C[0,T],
\]
where
\[
  \eta'(t)=A\eta(t)+B\varphi(t),\qquad \eta(0)=0,
  \tag{2.10}
\]
with \(A=D_xf(x_0,0)\), \(B=D_uf(x_0,0)\). Differentiating the output at \(\varepsilon=0\) gives
\[
  \frac{d}{d\varepsilon}\Big|_{\varepsilon=0}h(x_\varepsilon(t),\varepsilon\varphi(t))
  =C\eta(t)+D\varphi(t),
  \qquad C=D_xh(x_0,0),\ D=D_uh(x_0,0).
  \tag{2.11}
\]
On the other hand, the target is linear in \(\varepsilon\), so the same derivative equals \(\mathcal R_{\alpha,\lambda,c}(\varphi)(t)\). Thus for all \(\varphi\in C_c^\infty(0,\infty)\) with small norm, and since \(T\) exceeding its support is arbitrary, equality holds for all \(t\ge0\):
\[
  \mathcal R_{\alpha,\lambda,c}(\varphi)(t)
  =D\varphi(t)+\int_0^t C e^{A(t-s)}B\,\varphi(s)\,ds .
  \tag{2.12}
\]
By linearity of both sides in \(\varphi\), (2.12) extends to all \(\varphi\in C_c^\infty(0,\infty)\). Taking Laplace transforms yields
\[
  K_{\rm R4}(s)=D+C(sI-A)^{-1}B
  \tag{2.13}
\]
on \(\Re s\) large. The right side is a proper rational function, contradicting Lemma 1.3. \(\square\)

**Remark 2.3a.** Theorem 2.3 is the nonlinear analogue of the archived linear rational-transfer obstruction: nonlinear terms cannot affect the first variation, and exact linearity of the target forces the first variation to equal the whole input-output map. It is weaker than Theorem 2.1 (which allows arbitrary readout) but shows algebraically why no finite exponential-polynomial kernel can match the Mittag-Leffler kernel.

---

## 3. Sharpness examples: where the hypotheses are needed

### Proposition 3.1 (continuous non-Lipschitz readout matches all constant R4 inputs)
Let \(0<\alpha<1\), \(\lambda>0\), \(c>0\), and put
\[
  \varphi(t):=\frac{c}{\lambda}\bigl(1-E_\alpha(-\lambda t^\alpha)\bigr)\quad(t\ge0),
  \qquad
  \Phi(t):=\begin{cases}\varphi(t),&t\ge0,\\ 0,&t<0.\end{cases}
  \tag{3.1}
\]
Then the one-dimensional autonomous model
\[
  x'(t)=u(t),\qquad x(0)=0,\qquad
  h(x,u):=\begin{cases}u\,\Phi(x/u),&u\ne0,\\ 0,&u=0,\end{cases}
  \tag{3.2}
\]
has the following properties:
1. \(h:\mathbb R^2\to\mathbb R\) is continuous and positively homogeneous of degree \(1\).
2. \(h\) is not locally Lipschitz at \((0,0)\).
3. For every constant input \(u(t)\equiv v_0\in\mathbb R\), the output \(y(t)=h(x(t),v_0)\) equals the R4 step response \(F_{v_0}(t)\) for all \(t\ge0\).

**Proof.** The kernel \(k_{\alpha,\lambda}\) is nonnegative (classical Bernstein representation of \(1/(s^\alpha+\lambda)\); explicitly \(\varphi'(t)=c\,k_{\alpha,\lambda}(t)>0\) for \(t>0\)), and \(\varphi(0)=0\), so \(\Phi\) is continuous and \(0\le\Phi\le c/\lambda\). For \(u\ne0\),
\[
  |h(x,u)|=|u|\,\Phi(x/u)\le \frac{c}{\lambda}|u|,
  \tag{3.3}
\]
so \(h(x,u)\to0=h(x,0)\) as \(u\to0\), uniformly in \(x\); continuity away from \(u=0\) is immediate. Homogeneity \(h(\mu x,\mu u)=\mu h(x,u)\) for \(\mu>0\) is immediate from the formula. To prove failure of local Lipschitzness at \((0,0)\), take two distinct points tending to the origin:
\[
  p_s=(s^2,s),\qquad q_s=(2s^2,s)\qquad(s>0).
\]
Then \(p_s\to0\), \(q_s\to0\), and, since \(x/u>0\) at both points,
\[
  h(p_s)=s\,\varphi(s),\qquad h(q_s)=s\,\varphi(2s),
  \qquad |p_s-q_s|=s^2 .
\]
Using the short-time asymptotic \(\varphi(t)\sim c\,t^\alpha/\Gamma(\alpha+1)\) from (1.4) and (1.6),
\[
  \frac{|h(p_s)-h(q_s)|}{|p_s-q_s|}
  =\frac{|\varphi(2s)-\varphi(s)|}{s}
  \sim\frac{c(2^\alpha-1)}{\Gamma(\alpha+1)}\,s^{\alpha-1}
  \longrightarrow+\infty\qquad(s\downarrow0),
\]
because \(\alpha<1\) and \(2^\alpha-1>0\). Hence \(h\) is not locally Lipschitz at \((0,0)\). (The same computation at fixed \(u=1\) would only show failure of Lipschitzness at a point \((0,1)\), not at the origin; the two-point sequence above fixes this.) Finally, for constant \(v_0\), \(x(t)=v_0t\), so \(x/u=t\ge0\) (also for \(v_0<0\), since both numerator and denominator are negative), and
\[
  y(t)=h(v_0t,v_0)=v_0\varphi(t)=\frac{c v_0}{\lambda}\bigl(1-E_\alpha(-\lambda t^\alpha)\bigr)=F_{v_0}(t).
\]
For \(v_0=0\) both sides are \(0\). \(\square\)

**Remark 3.1a.** Model (3.2) does not reproduce R4 for time-varying inputs. For example, with \(u(t)=t\) one has \(x(t)=t^2/2\) and \(y(t)=t\varphi(t/2)\) for \(t>0\), while the R4 response to \(v(t)=t\) is \(c\,t^{\alpha+1}E_{\alpha,\alpha+2}(-\lambda t^\alpha)\); the short-time leading terms are respectively \(c\,2^{-\alpha}t^{\alpha+1}/\Gamma(\alpha+1)\) and \(c\,t^{\alpha+1}/\Gamma(\alpha+2)\), whose ratio is \(2^\alpha/(\alpha+1)\ne1\). Thus Proposition 3.1 shows exactly why a locally Lipschitz readout is needed in Theorem 2.2, and why matching a one-parameter family of constant inputs is much weaker than matching the full R4 map of Theorem 2.1.

### Proposition 3.2 (singular autonomous dynamics with linear readout)
Let \(\psi:(0,c/\lambda)\to(0,\infty)\) be the inverse of the strictly increasing \(\varphi\) in (3.1). On the open state interval \(\Omega=(0,c/\lambda)\) with entry boundary \(x(0+)=0\), define
\[
  f(x,u):=u\,\varphi'\!\bigl(\psi(x/u)\bigr)\quad(u\ne0,\ 0<x/u<c/\lambda),
  \qquad h(x):=x .
  \tag{3.4}
\]
Then for every \(v_0>0\), the trajectory \(x(t)=F_{v_0}(t)=v_0\varphi(t)\) satisfies \(x'(t)=f(x(t),v_0)\) on \(t>0\) and realizes the exact R4 constant-input response with the smooth readout \(h(x)=x\). However \(f(x,v_0)\to+\infty\) as \(x\downarrow0\):
\[
  f(x,v_0)\sim \text{const}\cdot x^{-(1-\alpha)/\alpha},
  \tag{3.5}
\]
so \(f\) is not continuous at the initial boundary point \(x=0\). This shows that continuity of the vector field in Theorem 2.2 cannot simply be dropped; a scalar autonomous model with a smooth readout can match all constant R4 inputs only by using a singular vector field at the origin.

**Proof.** By (1.5), \(\varphi'(t)=c\,t^{\alpha-1}E_{\alpha,\alpha}(-\lambda t^\alpha)\sim c t^{\alpha-1}/\Gamma(\alpha)\) as \(t\downarrow0\), and \(\varphi'(t)>0\). For \(x=v_0\varphi(t)\) with \(t>0\), \(\psi(x/v_0)=t\), hence
\[
  x'(t)=v_0\varphi'(t)=f(v_0\varphi(t),v_0).
\]
The asymptotic (3.5) follows from \(\varphi(t)\sim c t^\alpha/\Gamma(\alpha+1)\), hence \(t=\psi(y)\sim(\Gamma(\alpha+1)y/c)^{1/\alpha}\), and \(\varphi'(t)\sim (c/\Gamma(\alpha))(\Gamma(\alpha+1)x/(cv_0))^{-(1-\alpha)/\alpha}\to\infty\). \(\square\)

**Remark 3.3 (what is genuinely used).**
- *Finite-dimensionality* is essential for Theorem 2.1; the faithful R4 state is the infinite-dimensional Volterra history (Lemma 1.1), and no finite-dimensional continuous state can encode it injectively and continuously.
- *Full input richness* is essential for Theorem 2.1; Proposition 3.1 matches all constant inputs with a one-dimensional continuous model.
- *Readout Lipschitz regularity* is essential for Theorem 2.2; Proposition 3.1 shows this even with linear state dynamics.
- *Continuity of the vector field* is essential for Theorem 2.2; Proposition 3.2 shows this even with linear readout.
- The results concern exact realization. They make no claim about approximate realization by finite-dimensional nonlinear or rational models; many such approximations exist.

---

## 4. Verification materials

The deterministic script `verify.py` (Python 3 with `mpmath`, `sympy`, `numpy`, `scipy`) checks the following symbolic and high-precision numerical identities; its saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

1. Mittag-Leffler step response (1.4), derivative (1.5), the explicit bound \(1/\Gamma(s)\le B_*\) and (1.7), and the short-time lower bound (1.9) for several \(\alpha,\lambda,c,v_0\).
2. The Laplace transform identity (1.10), nonintegrality/monodromy obstruction for rational \(\alpha=p/q\), and numerical full-rank separation of future-tail values for polynomial histories (supporting Lemma 1.4).
3. The first-variation formula (2.11)--(2.12) on a concrete nonlinear polynomial system, by comparing \((\text{output for }\varepsilon\varphi-\text{base})/\varepsilon\) with the linearized solution as \(\varepsilon\downarrow0\).
4. Both sharpness constructions: exact constant-input matching of (3.2), its continuity, homogeneity, failure of local Lipschitzness, and its failure on the time-varying input \(u(t)=t\); and the singular relation (3.4)--(3.5).

---

## 5. Provenance

See `sources.md` for the separation of classical tools, archived prior results, and results proved here. All numerical checks are reproducible by running `python3 verify.py`; no project files outside this member directory are modified. No literature-priority claim is made.
