# Fractional-jump calculus of the Riemann–Siegel argument and the exact finite part of the radial zero zeta at \(s=1\)

**Member:** m4, swarm `smy59z6f0`  
**Direction (board d7):** fractional calculus of \(S(T)=\pi^{-1}\arg\zeta(\frac12+iT)\) and of \(\log\zeta\) on the critical line.

**Status.** The Riemann Hypothesis (RH) is neither assumed nor proved. Every theorem below is unconditional. RH appears only in the explicitly labelled interpretation of the jump multiplicities. No literature-priority claim is made. The complete proof is in this file; `sources.md` separates archived inputs from new results; `verify.py` gives deterministic symbolic and numerical corroboration and its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 0. The open point addressed

The accepted follow-up report `results/riemann_hypothesis_findings_iii/swarm_smy58ipnt_m7/report.md` (swarm `smy58ipnt`, member m7) proves the meromorphic continuation of the radial zero zeta
\[
A_{\mathbb C}(s):=\sum_{\rho\in\mathcal Z_\xi}|\rho|^{-s}
   =\sum_{\rho\in\mathcal Z_\xi}(\rho\bar\rho)^{-s/2}
   \qquad(\Re s>1)
\tag{0.1}
\]
to \(\Re s>-1\), with a double pole at \(s=1\), and evaluates \(A_{\mathbb C}(0)=7/4\). Its Section 6 item 4 explicitly states:

> “We do not continue \(A_{\mathbb C}(s)\) beyond \(\Re s=-1\); we do not evaluate the finite part at \(s=1\) (it depends on \(S\) and on \(D\), unlike the value at \(s=0\)); and we do not address any other open point of archived Part III.”

The present report **evaluates the finite part at \(s=1\) exactly** (Theorem 2 and Corollary 2.2), together with the full Taylor jet of the regular part at \(s=1\) (Theorem 2.1). It also proves a self-contained fractional-calculus theorem for the argument function \(S(T)\) itself (Theorem 1): the exact one-sided Marchaud–jump law at every zero ordinate and the sharp local fractional Sobolev threshold. This is the fractional-calculus object named by direction d7 and is the device that makes the \(S\)-dependence in m7 explicit.

---

## 1. Conventions and quoted archived facts

Let \(\mathcal Z_\xi\) be the multiset of nontrivial zeros \(\rho=\beta+i\gamma\) of \(\zeta\) in \(0<\Re\rho<1\), counted with multiplicity \(m_\rho\). Put \(\gamma_\rho:=\Im\rho\). We write \(|\rho|=(\beta^2+\gamma^2)^{1/2}\). For \(T>1\),
\[
N(T):=\#\{\rho\in\mathcal Z_\xi:\ 0<\Im\rho\le T\},
\tag{1.1}
\]
counted with multiplicity.

### 1.1 The zero-counting normalisation of \(S(T)\)

We use the standard Titchmarsh normalisation of the argument function: \(S(T)\) is determined by continuous variation of \(\arg\zeta(\sigma+iT)\) along the polygonal path from \(2\) to \(2+iT\) and then to \(\frac12+iT\). With this convention the Riemann–von Mangoldt formula is
\[
N(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+\frac78
      +S(T)+E(T),
\tag{1.2}
\]
where
\[
E(T)=\frac{\vartheta(T)}{\pi}+1-\frac{T}{2\pi}\log\frac{T}{2\pi}
      +\frac{T}{2\pi}-\frac78,\qquad
\vartheta(T):=\Im\log\Gamma\!\left(\frac14+\frac{iT}{2}\right)-\frac T2\log\pi,
\tag{1.3}
\]
is smooth on \((1,\infty)\) and \(|E(T)|\le C_E/T\). This is exactly Classical Lemma 3.1 of `smy58ipnt/m7` (reproduced from Titchmarsh, *The Theory of the Riemann Zeta-Function*, Ch. IX). The same lemma supplies
\[
|S(T)|\le C_S\log(e+T),\qquad
F(T):=\int_1^T S(u)\,du,\quad |F(T)|\le C_1\log(e+T),
\tag{1.4}
\]
and \(N(T)\le C_N T\log(e+T)\).

Notice that (1.2) determines the jumps of \(S\): \(M(T):=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+\frac78\) and \(E(T)\) are \(C^\infty\), while \(N\) jumps at ordinates of zeros.

### 1.2 The archived continuation formula

Let
\[
D(s):=\sum_{\rho\in\mathcal Z_\xi}\bigl(|\rho|^{-s}-|\gamma_\rho|^{-s}\bigr).
\tag{1.5}
\]
By Claim 5.1 of `smy58ipnt/m7`, \(D(s)\) is holomorphic on \(\Re s>-1\), and by (5.9) of the same report, for \(\Re s>-1\), \(s\ne1\),
\[
\begin{aligned}
A_{\mathbb C}(s)
={}&\frac{s}{\pi}
\left[\frac{1}{(s-1)^2}-\frac{1+\log(2\pi)}{s-1}\right]
+\frac74
+2s(s+1)\int_1^\infty F(T)T^{-s-2}\,dT\\
&+2s\int_1^\infty E(T)T^{-s-1}\,dT
+D(s).
\end{aligned}
\tag{1.6}
\]
This formula, its holomorphy assertions and the estimates (1.4) are prior archived material; (1.6) is quoted verbatim from `smy58ipnt/m7` and is not reproved as new.

---

## 2. Main results

### Theorem 1 (exact fractional jump law and Sobolev threshold for \(S\))

Let \(S\) be the zero-counting argument function of Section 1.1. For \(T>1\) let
\[
m(T):=\sum_{\substack{\rho\in\mathcal Z_\xi\\ \Im\rho=T}} m_\rho
\tag{2.1}
\]
(nonzero only at the discrete set of zero ordinates), so that under RH \(m(T)\) is the multiplicity of the critical-line zero \(\frac12+iT\), while unconditionally it is the total multiplicity of all nontrivial zeros lying on the horizontal line \(\Im z=T\).

1. **Jumps.** \(S\) is \(C^\infty\) on every interval containing no zero ordinate, and at every zero ordinate \(\gamma\) (>1) its right and left limits satisfy
   \[
   S(\gamma+0)-S(\gamma-0)=m(\gamma).
   \tag{2.2}
   \]

2. **Marchaud derivative.** Let \(0<\alpha<1\) and extend \(S\) arbitrarily as a bounded locally integrable function on \((-\infty,1]\). Define
   \[
   \mathcal D_{+,0}^{\alpha}f(x)
   :=\frac{\alpha}{\Gamma(1-\alpha)}
     \int_0^\infty \frac{f(x)-f(x-u)}{u^{1+\alpha}}\,du
   \tag{2.3}
   \]
   (the right-sided Marchaud derivative; for \(S\) the integral converges locally uniformly away from the zero ordinates, and also for \(x=\gamma+\varepsilon\) below). At every zero ordinate \(\gamma\) and every \(0<\alpha<1\),
   \[
   \mathcal D_{+,0}^{\alpha}S(\gamma+\varepsilon)
   =\frac{m(\gamma)}{\Gamma(1-\alpha)}\,\varepsilon^{-\alpha}
    +O_{\gamma,\alpha}(1)
   \qquad(\varepsilon\downarrow0),
   \tag{2.4}
   \]
   while
   \[
   \mathcal D_{+,0}^{\alpha}S(\gamma-\varepsilon)=O_{\gamma,\alpha}(1)
   \qquad(\varepsilon\downarrow0).
   \tag{2.5}
   \]
   Thus the exact singular exponent is \(-\alpha\), with coefficient \(m(\gamma)/\Gamma(1-\alpha)\), and the singularity is one-sided in this convention.

3. **Sharp local Sobolev threshold.** Fix \(1\le p<\infty\), \(0<s<1\), and an interval \(J=(\gamma-\delta,\gamma+\delta)\) containing exactly one zero ordinate \(\gamma\) and no other zero ordinate. Then
   \[
   S\in W^{s,p}(J)
   \quad\Longleftrightarrow\quad
   s p<1.
   \tag{2.6}
   \]
   At the endpoint \(sp=1\) the Gagliardo seminorm always diverges logarithmically; if \(sp>1\) it diverges as a negative power of the localisation radius. If \(J\) contains no zero ordinate, then \(S\in C^\infty(J)\subset W^{s,p}(J)\) for every \(s>0,p\ge1\).

4. In particular, for every \(0<s<1\), \(1\le p<\infty\) and every zero ordinate \(\gamma\), the membership threshold is exactly \(s<1/p\). For \(s\ge1\), \(S\notin W^{s,p}(J)\) at any zero ordinate because \(S\) is not in \(W^{1,p}(J)\).

5. **Distributional jump formula.** For every \(\varphi\in C_c^\infty((1,\infty))\),
   \[
   \langle S',\varphi\rangle
   =\sum_{\gamma>1}m(\gamma)\varphi(\gamma)
    -\int_1^\infty\bigl(M'(T)+E'(T)\bigr)\varphi(T)\,dT,
   \tag{2.6b}
   \]
   where the sum is over distinct zero ordinates and is finite on the support of \(\varphi\). In particular \(S'\) is the sum of the atomic jump measure \(\sum_\gamma m(\gamma)\delta_\gamma\) and the smooth density \(-(M'+E')\) on \((1,\infty)\). For \(0<\alpha<1\), the one-sided Riemann–Liouville fractional integral \(I_{1+}^\alpha S(T)=\Gamma(\alpha)^{-1}\int_1^T(T-u)^{\alpha-1}S(u)\,du\) has, at every zero ordinate \(\gamma\), the exact jump cusp
   \[
   I_{1+}^{\alpha}S(T)
   =R_\gamma(T)
    +\frac{m(\gamma)}{\Gamma(\alpha+1)}(T-\gamma)_+^{\alpha},
   \tag{2.6c}
   \]
   where \(R_\gamma\) is bounded on a neighbourhood of \(\gamma\) (indeed in \(C^{0,\alpha}\) there).

The proof is given in Section 3.

### Theorem 2 (exact finite part and Taylor jet at \(s=1\))

Let \(A_{\mathbb C}\) be continued to \(\Re s>-1\) by (1.6), and let
\[
\mathrm{FP}_{s=1}A_{\mathbb C}(s)
:= \lim_{s\to1}\left(A_{\mathbb C}(s)
  -\frac{1}{\pi(s-1)^2}+\frac{\log(2\pi)}{\pi(s-1)}\right)
\tag{2.7}
\]
be its finite part at the double pole. Then, with \(M(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+\frac78\) and \(N,D\) as in (1.1), (1.5),
\[
\boxed{\;
\begin{aligned}
\mathrm{FP}_{s=1}A_{\mathbb C}(s)
={}&\frac74-\frac{1+\log(2\pi)}{\pi}
 +2\int_1^\infty\frac{N(T)-M(T)}{T^2}\,dT\\
&+\sum_{\rho\in\mathcal Z_\xi}
  \left(\frac1{|\rho|}-\frac1{|\gamma_\rho|}\right).
\end{aligned}}
\tag{2.8}
\]
Every term on the right is absolutely convergent: \(N(T)-M(T)=S(T)+E(T)=O(\log(e+T))\), and
\[
\left|\frac1{|\rho|}-\frac1{|\gamma_\rho|}\right|
\le \frac{1}{|\gamma_\rho|^3}
\tag{2.9}
\]
for \(|\gamma_\rho|\) sufficiently large (uniformly since \(0<\beta<1\)), so the zero sum converges absolutely against the zero-density bound.

More generally, for \(h=s-1\) and \(|h|\) sufficiently small,
\[
A_{\mathbb C}(s)
=\frac{1}{\pi h^2}-\frac{\log(2\pi)}{\pi h}
 +\sum_{k=0}^{\infty} c_k h^k,
\tag{2.10}
\]
where
\[
c_k=\frac{1}{k!}J^{(k)}(1),\qquad
J(s):=2s(s+1)\int_1^\infty F(T)T^{-s-2}\,dT
       +2s\int_1^\infty E(T)T^{-s-1}\,dT+D(s).
\tag{2.11}
\]
The coefficients can be written explicitly as
\[
\begin{aligned}
c_{S,k}
&=2\sum_{j=0}^{\min(2,k)}
   \frac{a_j\,(-1)^{k-j}}{(k-j)!}
   \int_1^\infty F(T)T^{-3}(\log T)^{k-j}\,dT,
\qquad (a_0,a_1,a_2)=(2,3,1),\\
c_{E,k}
&=2\sum_{\ell=0}^{\min(1,k)}
   \frac{b_\ell\,(-1)^{k-\ell}}{(k-\ell)!}
   \int_1^\infty E(T)T^{-2}(\log T)^{k-\ell}\,dT,
\qquad (b_0,b_1)=(1,1),\\
c_{D,k}
&=\frac1{k!}\sum_{\rho\in\mathcal Z_\xi}
 \left((-\log|\rho|)^k|\rho|^{-1}
      -(-\log|\gamma_\rho|)^k|\gamma_\rho|^{-1}\right),
\end{aligned}
\tag{2.12}
\]
and \(c_k=c_{S,k}+c_{E,k}+c_{D,k}\); in particular \(c_0\) is (2.8) (using \(I_S(1)=2\int_1^\infty S(T)T^{-2}\,dT\) and \(S+E=N-M\)). All three series/integrals in (2.12) converge absolutely for every \(k\ge0\).

### Corollary 2.1 (zero-sum limit form of the finite part)

For \(R\to\infty\) through values not equal to zero ordinates,
\[
\boxed{\;
\mathrm{FP}_{s=1}A_{\mathbb C}(s)
=\frac74-\frac{1+\log(2\pi)}{\pi}
+\lim_{R\to\infty}
\left\{
2\sum_{\substack{\rho\in\mathcal Z_\xi\\0<\Im\rho\le R}}\frac1{|\rho|}
-2\int_1^R\frac{M(T)}{T^2}\,dT
-\frac{2N(R)}{R}
\right\}.}
\tag{2.13}
\]
Equivalently, if one integrates \(N\) first and writes \(N=\sum_{\gamma\le T}1\),
\(2\int_1^R(N(T)-M(T))T^{-2}dT
=2\sum_{\gamma_\rho\le R}(1/|\gamma_\rho|-1/R)-2\int_1^R M(T)T^{-2}dT\).
The \(M\)-integral is elementary:
\[
\int_1^R\frac{M(T)}{T^2}\,dT
=\frac{u_R^2-u_0^2}{4\pi}-\frac{u_R-u_0}{2\pi}
 +\frac78\left(1-\frac1R\right),
\qquad u_R:=\log\frac{R}{2\pi},\quad u_0:=-\log(2\pi).
\tag{2.13b}
\]

### Corollary 2.2 (what is new relative to `smy58ipnt/m7`)

The finite part left unevaluated in Section 6 item 4 of `smy58ipnt/m7` is given exactly by (2.8) and equivalently by the zero-sum limit (2.13); the full jet \(c_0,c_1,\ldots\) of the regular part is given by (2.12). In particular the finite part is not a universal constant: its last term depends on the horizontal positions of the zeros through \(1/|\rho|\), and the \(N-M\) term depends on their ordinate distribution. This is the precise content of the archived statement that the finite part “depends on \(S\) and on \(D\)”.

---

## 3. Proofs

### 3.1 Proof of Theorem 1

#### 3.1.1 Jumps of \(S\)

Let \(M(T)=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+\frac78\). It is \(C^\infty\) on \((1,\infty)\). The function \(\vartheta(T)=\Im\log\Gamma(\frac14+\frac{iT}{2})-\frac T2\log\pi\) is \(C^\infty\) on \((1,\infty)\) (the argument of the gamma factor stays in \(\Re z=\frac14>0\)), hence
\[
E(T)=\frac{\vartheta(T)}{\pi}+1-M(T)
\tag{3.1}
\]
is \(C^\infty\) there. By (1.2), \(S=N-M-E\).

The counting function \(N(T)\) is a step function, constant on each interval between consecutive zero ordinates and right-continuous with jump \(m(\gamma)\) at a zero ordinate \(\gamma\). Since \(M+E\) is continuous (indeed \(C^\infty\)), \(S\) is \(C^\infty\) between zero ordinates and
\[
S(\gamma+0)-S(\gamma-0)=m(\gamma).
\]
This proves (2.2). Notice that this argument uses only the classical Riemann–von Mangoldt identity; no RH input is used. Under RH every zero has \(\Re\rho=\frac12\), so the zeros at ordinate \(\gamma\) are precisely those on the critical line; without RH both a zero \(\rho=\beta+i\gamma\) and its functional-equation partner \(1-\rho=1-\beta-i\gamma\) (and their conjugates) contribute to \(m(\gamma)\).

#### 3.1.2 The Marchaud jump law

We isolate the local jump. Fix a zero ordinate \(\gamma>1\), choose \(0<\delta<\frac12\operatorname{dist}(\gamma,\{\text{other zero ordinates}\})\), and let \(H_\gamma(T):=\mathbf 1_{[T\ge\gamma]}\) (right-continuous Heaviside step). Put
\[
g(T):=S(T)-m(\gamma)H_\gamma(T)\qquad (|T-\gamma|<\delta).
\tag{3.2}
\]
Then \(g\in C^1([\gamma-\delta,\gamma+\delta])\) and \(g(\gamma+0)=g(\gamma-0)\): the only jump of \(S\) at \(\gamma\) is removed. Extend \(g\) smoothly and boundedly outside this interval (for instance multiply by a smooth cutoff equal to \(1\) near \(\gamma\)); the Marchaud integral below differs from the local one by a bounded contribution because the tail kernel is integrable at infinity and \(S\) is locally bounded.

For the step \(H=H_\gamma\), at \(x=\gamma+\varepsilon\) with \(0<\varepsilon<\delta\), and \(u>0\),
\[
H(\gamma+\varepsilon)-H(\gamma+\varepsilon-u)=
\begin{cases}
0,&0<u<\varepsilon,\\
1,&u>\varepsilon
\end{cases}
\]
(because \(\gamma+\varepsilon-u<\gamma\) exactly when \(u>\varepsilon\)). Therefore
\[
\begin{aligned}
\mathcal D_{+,0}^{\alpha}H(\gamma+\varepsilon)
&=\frac{\alpha}{\Gamma(1-\alpha)}
  \int_\varepsilon^\infty u^{-1-\alpha}\,du\\
&=\frac{\alpha}{\Gamma(1-\alpha)}
  \frac{\varepsilon^{-\alpha}}{\alpha}
 =\frac{\varepsilon^{-\alpha}}{\Gamma(1-\alpha)}.
\end{aligned}
\tag{3.3}
\]
For \(x=\gamma-\varepsilon\), both \(x\) and \(x-u\) stay strictly below \(\gamma\) for all \(u>0\), so \(H(\gamma-\varepsilon)-H(\gamma-\varepsilon-u)=0\) and
\[
\mathcal D_{+,0}^{\alpha}H(\gamma-\varepsilon)=0.
\tag{3.4}
\]
For the residual \(g\in C^1\) near \(\gamma\), write
\[
\mathcal D_{+,0}^{\alpha}g(\gamma+\varepsilon)
=\frac{\alpha}{\Gamma(1-\alpha)}
 \int_0^\infty\frac{g(\gamma+\varepsilon)-g(\gamma+\varepsilon-u)}
 {u^{1+\alpha}}\,du .
\]
Split \(u\in(0,1)\) and \(u\ge1\). On \(0<u<1\) the mean value theorem gives
\(|g(\gamma+\varepsilon)-g(\gamma+\varepsilon-u)|\le C u\), and
\(\int_0^1 u^{-\alpha}\,du<\infty\) (since \(0<\alpha<1\)). On \(u\ge1\), the difference is bounded uniformly in \(\varepsilon\) near \(\gamma\) by a constant (using boundedness of the global extension), and \(\int_1^\infty u^{-1-\alpha}du<\infty\). Thus the integral is \(O_{\gamma,\alpha}(1)\), uniformly in \(\varepsilon\in(0,\delta/2)\), and the same estimate holds on the left. Combining with (3.3)–(3.4) and linearity of the Marchaud operator gives (2.4)–(2.5). Notice that the coefficient and exponent are exact, not asymptotic up to a constant.

#### 3.1.3 Sharp local Sobolev threshold

Let \(1\le p<\infty\) and \(0<s<1\). For a function \(f\) on an interval \(J\), the Gagliardo \(W^{s,p}(J)\)-seminorm is
\[
[f]_{s,p;J}^p
:=\int_J\int_J\frac{|f(x)-f(y)|^p}{|x-y|^{1+sp}}\,dx\,dy .
\tag{3.5}
\]
Fix \(\gamma\) and choose \(\delta\) as above; replace \(J\) by \((\gamma-\delta,\gamma+\delta)\) with \(\delta\) smaller than the distance to the nearest other zero ordinate. By (3.2),
\(S=m(\gamma)H_\gamma+g\) on \(J\), with \(g\in C^1(\bar J)\).

**Upper bound for \(sp<1\).** For \(x,y\) on the same side of \(\gamma\) (both \(>\gamma\) or both \(<\gamma\)), \(H_\gamma(x)-H_\gamma(y)=0\), so
\[
|S(x)-S(y)|\le C|x-y|
\]
with \(C=\|g'\|_{L^\infty(J)}\). For \(x>\gamma>y\), write \(x=\gamma+a\), \(y=\gamma-b\), \(a,b>0\), so \(|S(x)-S(y)|\le m+C(a+b)\le (m+C\delta)\le C'\). Consequently,
\[
\begin{aligned}
[S]_{s,p;J}^p
&\le C^p\int_J\int_J |x-y|^{p-1-sp}\,dx\,dy
 + (C')^p\int_0^\delta\int_0^\delta (a+b)^{-1-sp}\,da\,db .
\end{aligned}
\tag{3.6}
\]
On a bounded interval \(J\), the first double integral is finite for every \(0<s<1\) and \(p\ge1\), since \(p-1-sp>-1\) is equivalent to \(p(1-s)>0\); the second is evaluated exactly. Put \(\theta:=sp\). For \(0<\theta<1\),
\[
\begin{aligned}
\int_0^\delta\int_0^\delta (a+b)^{-1-\theta}\,da\,db
&=\frac{1}{\theta}\int_0^\delta
   \bigl(a^{-\theta}-(a+\delta)^{-\theta}\bigr)\,da\\
&=\frac{\delta^{1-\theta}}{\theta(1-\theta)}
   \bigl(2-2^{\,1-\theta}\bigr)
   \qquad(\theta\ne1).
\end{aligned}
\tag{3.7}
\]
For \(0<\theta<1\) this is finite; hence \(S\in W^{s,p}(J)\). If \(\theta\ge1\), the integral in (3.7) is \(+\infty\): indeed for \(\theta>1\) the already integrated expression contains \(\theta^{-1}a^{-\theta}\), which is not integrable at \(a=0\); at \(\theta=1\) the integrand is \((a+b)^{-2}\) and direct integration over \(\eta<a,b<\varepsilon\) gives
\[
\int_\eta^\varepsilon\int_\eta^\varepsilon\frac{da\,db}{(a+b)^2}
=\log\frac{(\eta+\varepsilon)^2}{4\varepsilon\eta}\longrightarrow+\infty
\qquad(\eta\downarrow0).
\tag{3.7b}
\]
Thus for \(\theta\ge1\) the local Gagliardo double integral is \(+\infty\).

**Lower bound for \(sp\ge1\).** If \(\theta=sp\ge1\), use the rectangle \((x,y)\in(\gamma,\gamma+\delta/2)\times(\gamma-\delta/2,\gamma)\). For \(x=\gamma+a\), \(y=\gamma-b\) with \(0<a,b<\delta/2\), formula (3.2) gives
\[
|S(x)-S(y)|
=|m(\gamma)+g(\gamma+a)-g(\gamma-b)|
\ge m(\gamma)-2\|g'\|_\infty(a+b)\ge \frac{m(\gamma)}2
\tag{3.8}
\]
after reducing \(\delta\) if necessary. Therefore
\[
[S]_{s,p;J}^p
\ge \left(\frac{m(\gamma)}2\right)^p
 \int_0^{\delta/2}\int_0^{\delta/2}(a+b)^{-1-\theta}\,da\,db .
\tag{3.9}
\]
The integral on the right of (3.9) is \(+\infty\) for \(\theta\ge1\) by the computation following (3.7) (at \(\theta=1\), formula (3.7b); at \(\theta>1\), the divergence of \(\int_0^{\delta/2}a^{-\theta}da\)). Hence \(S\notin W^{s,p}(J)\). This proves (2.6).

If \(J\) contains no zero ordinate, \(S\) is \(C^\infty\) on \(J\) by (2.2), hence in every \(W^{s,p}(J)\). For \(s\ge1\) and a zero ordinate \(\gamma\), if \(S\in W^{s,p}(J)\) then \(S\in W^{1,p}(J)\) (for \(s>1\) this is the standard embedding \(W^{s,p}\hookrightarrow W^{1,p}\); at \(s=1\) it is immediate), which is impossible because \(S\) has a non-zero jump at \(\gamma\).

#### 3.1.4 Distributional jump formula

Let \(\varphi\in C_c^\infty((1,\infty))\). Between zero ordinates \(S=N-M-E\) is \(C^\infty\) with derivative \(S'=-(M'+E')\) (since \(N\) is locally constant there), and at a zero ordinate \(\gamma\) the right-continuous step contributes a jump \(m(\gamma)\). Splitting the support of \(\varphi\) into finitely many intervals separated by the finitely many zero ordinates it contains and integrating by parts on each interval gives
\[
\langle S',\varphi\rangle
=\sum_{\gamma>1}m(\gamma)\varphi(\gamma)
 -\int_1^\infty(M'(T)+E'(T))\varphi(T)\,dT,
\]
which is (2.6b). For (2.6c), write \(S=m(\gamma)H_\gamma+g\) near \(\gamma\) as in (3.2), with \(H_\gamma=\mathbf 1_{[\gamma,\infty)}\) and \(g\) bounded and continuous near \(\gamma\). The contribution of \(m(\gamma)H_\gamma\) to \(I_{1+}^{\alpha}S(T)\) for \(T>\gamma\) is
\[
\frac{m(\gamma)}{\Gamma(\alpha)}
  \int_\gamma^T(T-u)^{\alpha-1}\,du
=\frac{m(\gamma)}{\Gamma(\alpha+1)}(T-\gamma)^{\alpha},
\]
while for \(T<\gamma\) it is zero; the contribution of \(g\) is locally bounded on a neighbourhood of \(\gamma\) (indeed \(I_{1+}^{\alpha}\) maps \(L^\infty\) into \(C^{0,\alpha}\), and \(g\) is bounded). This proves (2.6c) and completes Theorem 1. \(\square\)

### 3.2 Proof of Theorem 2

Start from (1.6). Write \(h=s-1\). The first term expands as
\[
\begin{aligned}
\frac{s}{\pi}\left[\frac{1}{(s-1)^2}
-\frac{1+\log(2\pi)}{s-1}\right]+\frac74
&=\frac{1+h}{\pi}\left(\frac1{h^2}-\frac{1+L}{h}\right)+\frac74\\
&=\frac1{\pi h^2}-\frac{L}{\pi h}
 +\left(\frac74-\frac{1+L}{\pi}\right),
\end{aligned}
\tag{3.12}
\]
where \(L=\log(2\pi)\). There are no further powers of \(h\) in this term.

The remainder
\[
J(s):=2s(s+1)\int_1^\infty F(T)T^{-s-2}\,dT
      +2s\int_1^\infty E(T)T^{-s-1}\,dT+D(s)
\tag{3.13}
\]
is holomorphic on \(\Re s>-1\): for \(F\) we use \(|F(T)|\le C_1\log(e+T)\) and the absolute convergence of
\(\int_1^\infty \log(e+T)T^{-\sigma-2}dT\) for \(\sigma>-1\); for \(E\) we use \(|E(T)|\le C_E/T\); for \(D\) the estimate
\[
\bigl||\rho|^{-s}-|\gamma_\rho|^{-s}\bigr|
\le C_s|\gamma_\rho|^{-\Re s-2}
\tag{3.14}
\]
for \(|\gamma_\rho|\ge4\), obtained from
\(|\rho|^{-s}=\gamma_\rho^{-s}(1+\beta^2/\gamma_\rho^2)^{-s/2}\) and the mean-value bound \(|(1+u)^{-s/2}-1|\le C_s|u|\) for \(u=\beta^2/\gamma_\rho^2\le\gamma_\rho^{-2}\), together with the zero-density estimate \(N(T)=O(T\log T)\). This reproduces and uses Claim 5.1 of `smy58ipnt/m7`.

Evaluating \(J\) at \(s=1\):
\[
J(1)=4\int_1^\infty F(T)T^{-3}\,dT
     +2\int_1^\infty E(T)T^{-2}\,dT+D(1).
\tag{3.15}
\]
Since \(F'=S\) and \(F(1)=0\), integration by parts gives
\[
4\int_1^\infty F(T)T^{-3}\,dT
=2\int_1^\infty S(T)T^{-2}\,dT,
\tag{3.16}
\]
because \(\frac{d}{dT}\!\left(-\frac{F(T)}{2T^2}\right)
=-\frac{S(T)}{2T^2}+\frac{F(T)}{T^3}\), and \(F(T)/T^2\to0\) by (1.4). Using \(S+E=N-M\) from (1.2) (indeed \(E\) is defined by (1.3) so that (1.2) gives \(S+E=N-M\)), we obtain
\[
J(1)=2\int_1^\infty\frac{N(T)-M(T)}{T^2}\,dT+D(1).
\tag{3.17}
\]
Adding the constant in (3.12) gives (2.8). Absolute convergence was checked in (2.9): for \(|\gamma_\rho|\ge2\), \(0<\beta<1\),
\[
\left|\frac1{|\rho|}-\frac1{|\gamma_\rho|}\right|
=\frac{\gamma_\rho-|\rho|}{\gamma_\rho|\rho|}
=\frac{\beta^2}{\gamma_\rho|\rho|(\gamma_\rho+|\rho|)}
\le \frac{1}{\gamma_\rho^3}
\tag{3.18}
\]
(up to an absolute constant; indeed \(\beta^2\le1\) and \(|\rho|\ge\gamma_\rho/2\) for \(\gamma_\rho\ge2\)). Since \(\sum_{\rho}|\gamma_\rho|^{-3}<\infty\) by the zero-density bound and partial summation, the zero sum converges absolutely. The integral converges because \(N(T)-M(T)=S(T)+E(T)=O(\log(e+T))\).

For \(k\ge0\), analyticity of \(J\) at \(s=1\) gives \(J(1+h)=\sum_{k\ge0}\frac{J^{(k)}(1)}{k!}h^k\). Differentiation under the integral and sum is justified by the absolute convergence of the differentiated integrals/series:
for \(I_S(s)=2s(s+1)\int F T^{-s-2}\), write \(s=1+h\):
\[
I_S(1+h)=2(1+h)(2+h)\int_1^\infty F(T)T^{-3}e^{-h\log T}\,dT
=2(2+3h+h^2)\sum_{m=0}^\infty\frac{(-h)^m}{m!}
  \int_1^\infty F(T)T^{-3}(\log T)^m\,dT.
\tag{3.19}
\]
Each integral converges absolutely since \(F=O(\log)\). Extracting the coefficient of \(h^k\) gives the formula for \(c_{S,k}\) in (2.12) with \((a_0,a_1,a_2)=(2,3,1)\). Similarly
\[
I_E(1+h)=2(1+h)\int_1^\infty E(T)T^{-2}e^{-h\log T}\,dT
=2(1+h)\sum_{m=0}^\infty\frac{(-h)^m}{m!}
 \int_1^\infty E(T)T^{-2}(\log T)^m\,dT,
\tag{3.20}
\]
giving \(c_{E,k}\) with \((b_0,b_1)=(1,1)\). Finally
\[
D^{(k)}(1)=\sum_{\rho\in\mathcal Z_\xi}
\left((-\log|\rho|)^k|\rho|^{-1}
 -(-\log|\gamma_\rho|)^k|\gamma_\rho|^{-1}\right),
\tag{3.21}
\]
whose series converges absolutely by the same expansion as (3.14): the difference is \(O_k(|\gamma_\rho|^{-3}\log^k|\gamma_\rho|)\). This proves (2.10)–(2.12). \(\square\)

### 3.3 Proof of Corollary 2.1

Let \(R>1\) not be a zero ordinate. Since \(N(T)=\sum_{\rho:\,0<\Im\rho\le T}1\),
\[
\int_1^R N(T)T^{-2}\,dT
=\sum_{0<\Im\rho\le R}\int_{\Im\rho}^R T^{-2}\,dT
=\sum_{0<\Im\rho\le R}\left(\frac1{\Im\rho}-\frac1R\right)
=\sum_{0<\Im\rho\le R}\frac1{|\gamma_\rho|}-\frac{N(R)}{R}.
\tag{3.22}
\]
Multiply by 2 and add the zero sum in (2.8), grouped into conjugate pairs. If \(\rho=\beta+i\gamma\) with \(\gamma>0\) and its conjugate \(\bar\rho=\beta-i\gamma\) both occur, the contribution of the pair to \(D(1)\) is \(2(1/|\rho|-1/\gamma)\), while the term \(-2\sum 1/\gamma\) in (3.22) cancels the \(-1/\gamma\) part. More explicitly, for \(R\) avoiding ordinates, the part of the right side of (2.8) coming from zeros with \(0<\Im\rho\le R\) together with (3.22) is
\[
2\sum_{0<\Im\rho\le R}\frac1{|\rho|}
-2\int_1^R\frac{M(T)}{T^2}\,dT-\frac{2N(R)}{R}.
\tag{3.23}
\]
Since the omitted tails converge (the integral by \(N-M=O(\log)\) and the zero sum by (2.9)), letting \(R\to\infty\) gives (2.13). \(\square\)

---

## 4. Deterministic verification

`verify.py` runs without randomness and performs the following checks (full output in `verify_output.txt`):

1. **Symbolic checks with SymPy.** It verifies the exact step Marchaud integral
   \(\frac{\alpha}{\Gamma(1-\alpha)}\int_\varepsilon^\infty u^{-1-\alpha}du
   =\varepsilon^{-\alpha}/\Gamma(1-\alpha)\) for \(0<\alpha<1\), the double-integral formula (3.7), the divergence at \(\theta=1\), the Taylor expansion (3.12) of the principal term at \(s=1\), the integration-by-parts identity (3.16) on a symbolic test, and the pairing factor \(2\) in the zero-sum limit (3.23).
2. **High-precision numerical corroboration.** With `mpmath` it evaluates the step Marchaud derivative by quadrature at sample \(\alpha,\varepsilon\), checks the exact power law; evaluates the double integral (3.7) for \(\theta=1/2\) against the exact formula; and computes the partial finite-part expression (2.13) from the first 80 zeros returned by `mpmath.zetazero`, checking its stability as the number of zeros increases and its agreement with (2.8) truncated at the same height \(R\). It also verifies the asymptotic \(T E(T)\to1/(48\pi)\) and the elementary bound (3.18).
3. **Recorded output.** The saved run ends with `ALL CHECKS PASSED`. Numerical evaluations are corroborative only; they are not used as substitutes for the proofs of Theorems 1–2.

---

## 5. Scope, limitations, and what is not claimed

- **RH is not proved or disproved.** All theorems are unconditional; the only RH-related sentence is the interpretation of \(m(\gamma)\) in Theorem 1: under RH all zeros at ordinate \(\gamma\) are the critical-line zeros \(\frac12\pm i\gamma\), while without RH off-critical zeros can contribute. No statement about the truth of RH or about the de Bruijn–Newman constant is made.
- **Real part of zeros is not evaluated.** The finite part formula (2.8) determines the constant term of the radial zero zeta at \(s=1\) but does not make it a universal constant; it retains the zero-dependent term \(\sum_\rho(|\rho|^{-1}-|\gamma_\rho|^{-1})\) and the integral of \(N(T)-M(T)\). No closed evaluation in terms of elementary constants is claimed or possible from these inputs alone.
- **Continuation beyond \(\Re s=-1\)** is not claimed. The archived report `smy58ipnt/m7` left it open, and the present report retains the same restriction; the results here concern the finite part and jet at \(s=1\) and the fractional regularity of \(S(T)\), not continuation further left. (Under RH, classical Littlewood bounds on iterates of \(S\) would permit a conditional continuation further left, but no such conditional result is used or claimed here.)
- **Global \(W^{s,p}(\mathbb R)\) membership of \(S\)** is not decided: Theorem 1 is local around each zero ordinate (and away from ordinates). It asserts the sharp local threshold \(sp<1\) and that intervals avoiding zero ordinates are smooth.
- **Convention dependence.** Theorem 1 uses the Titchmarsh normalization of \(S\) fixed by the Riemann–von Mangoldt identity (1.2); if a different argument convention is used, the jump set changes by the corresponding step function. This is stated explicitly to avoid ambiguity.
- **Numerical checks are finite.** The verification uses finitely many zeros and finite quadratures; it corroborates the exact formulas but does not certify any infinite statement.
- **No literature-priority claim.** The classical ingredients (Riemann–von Mangoldt, Littlewood's lemma, Stirling expansion, standard fractional Sobolev spaces, Marchaud derivative) are standard; the archive inputs are quoted by exact path and formula; the new results are Theorems 1–2 and Corollary 2.1.

---

## 6. Exact archived inputs (for `sources.md` separation)

- `results/riemann_hypothesis_findings_iii/swarm_smy58ipnt_m7/report.md`: Theorem 1.1(2), formula (5.9), Classical Lemma 3.1, Claim 5.1, and Section 6 item 4 (the open point addressed here).
- Titchmarsh, *The Theory of the Riemann Zeta-Function*, Ch. IX (Riemann–von Mangoldt formula, Littlewood's bound).
- Archived Part III (`results/riemann_hypothesis_findings.tex`, Part III / `smy3fiw8o/m2`): definition (0.1) and the radial zero-moment transform \(A_{\mathbb C}\).
