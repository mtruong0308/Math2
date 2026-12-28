# Renormalized and cutoff-dependent Hadamard calculus for theta kernels: exact boundary terms and critical-strip Mellin representations

**Member:** `m8`, swarm `smy55x32g`  
**Target:** Part II (theta kernels and Mellin representations), open point 4 of the archived report: cutoff-dependent/renormalized Hadamard calculus and its exact boundary terms.  
**Status:** self-contained investigation. The Riemann Hypothesis (RH) is an open hypothesis throughout; it is never asserted or proved here. Every RH statement below is an explicitly labelled equivalence or zero-set reformulation.

---

## 0. Scope and summary

Let

\[
\varphi(t)=\sum_{n=1}^{\infty}(-1)^{n-1}e^{-\pi n^2t},\qquad
\psi(t)=\sum_{n=1}^{\infty}e^{-\pi n^2t}\qquad(t>0).
\]

The archived Part II report (`m4` of swarm `smy3fiw8o`) proved that the ordinary global left-sided Hadamard fractional integral

\[
(I_{0+}^{\alpha;H}f)(t)
 =\frac1{\Gamma(\alpha)}\int_0^t
 \left(\log\frac tu\right)^{\alpha-1}f(u)\,\frac{du}{u}
\tag{0.1}
\]

diverges for every \(\alpha>0\) and every \(t>0\) when \(f=\varphi\) or \(f=\psi\), because \(\varphi(0+)=\frac12\) and \(\psi(u)\sim \frac12u^{-1/2}\) as \(u\downarrow0\). The same report listed a cutoff-dependent or renormalized Hadamard calculus as an open problem. This report constructs that calculus and computes its boundary terms exactly.

The main results are:

1. **Finite-cutoff Mellin theorem.** For \(f\in\{\varphi,\psi\}\), \(\alpha>0\), \(\varepsilon>0\),
   \[
   I_\varepsilon^{\alpha,H}f(t)
      =\frac1{\Gamma(\alpha)}\int_\varepsilon^t
       \left(\log\frac tu\right)^{\alpha-1}f(u)\,\frac{du}{u}
       \qquad(t>\varepsilon),
   \]
   extended by \(0\) for \(0<t\le\varepsilon\), has its absolutely convergent Mellin integral exactly in the half-plane \(\Re s<0\):
   \[
   \mathscr M[I_\varepsilon^{\alpha,H}f](s)
     =\left(-\frac s2\right)^{-\alpha}\int_\varepsilon^\infty
        u^{s/2-1}f(u)\,du,
   \qquad \Re s<0,
   \tag{0.2}
   \]
   where \(\mathscr M g(s)=\int_0^\infty t^{s/2-1}g(t)\,dt\).

2. **Exact cutoff boundary terms.** With
   \[
   \Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad
   \Lambda_\eta(s)=\pi^{-s/2}\Gamma(s/2)\eta(s)
   =(1-2^{1-s})\Lambda(s),
   \]
   and entire remainder functions \(Q_\varepsilon^\varphi,Q_\varepsilon^\psi\) given explicitly below,
   \[
   \mathscr M[I_\varepsilon^{\alpha,H}\varphi](s)
    =\left(-\frac s2\right)^{-\alpha}
      \left[
        \Lambda_\eta(s)-\frac{\varepsilon^{s/2}}{s}
        -Q_\varepsilon^\varphi(s/2)
      \right],
   \qquad \Re s<0,
   \tag{0.3}
   \]
   \[
   \mathscr M[I_\varepsilon^{\alpha,H}\psi](s)
    =\left(-\frac s2\right)^{-\alpha}
      \left[
        \Lambda(s)-\frac{\varepsilon^{(s-1)/2}}{s-1}
        +\frac{\varepsilon^{s/2}}{s}
        -Q_\varepsilon^\psi(s/2)
      \right],
   \qquad \Re s<0.
   \tag{0.4}
   \]
   The right sides provide the unique analytic continuation to the slit plane
   \(\mathbb C\setminus[0,\infty)\), with the principal branch of \((-s/2)^{-\alpha}\).

3. **Finite-part operators.** Define the renormalized Hadamard operators by subtracting exactly the boundary terms produced by the two theta kernels:
   \[
   \mathcal R_\alpha^\varphi(t)
    :=\operatorname*{FP}_{\varepsilon\downarrow0}
      \left[
        I_\varepsilon^{\alpha,H}\varphi(t)
        -\frac{(\log(t/\varepsilon))^\alpha}{2\Gamma(\alpha+1)}
      \right],
   \tag{0.5}
   \]
   \[
   \mathcal R_\alpha^\psi(t)
    :=\operatorname*{FP}_{\varepsilon\downarrow0}
      \left[
        I_\varepsilon^{\alpha,H}\psi(t)
        -\frac{E_\alpha(\log(t/\varepsilon))}{2\sqrt t\,\Gamma(\alpha)}
        +\frac{(\log(t/\varepsilon))^\alpha}{2\Gamma(\alpha+1)}
      \right],
   \tag{0.6}
   \]
   where
   \[
   E_\alpha(W):=\int_0^W w^{\alpha-1}e^{w/2}\,dw
    =W^\alpha\sum_{k=0}^{\infty}\frac{(W/2)^k}{k!(\alpha+k)}.
   \tag{0.7}
   \]
   Both limits exist for every \(t>0\) and define smooth functions. Their Mellin transforms in the convergence half-plane are
   \[
   \mathscr M[\mathcal R_\alpha^\varphi](s)
     =\left(-\frac s2\right)^{-\alpha}\Lambda_\eta(s),
   \qquad
   \mathscr M[\mathcal R_\alpha^\psi](s)
     =\left(-\frac s2\right)^{-\alpha}\Lambda(s),
   \qquad \Re s<0.
   \tag{0.8}
   \]
   The time-domain counterterms have exact Mellin transforms that cancel the cutoff boundary terms of (0.3)--(0.4); this is checked algebraically in Lemma 3.4.

4. **Critical-strip continuation and monodromy boundary.** Set
   \[
   F_{\alpha,\varphi}(s)=\left(-\frac s2\right)^{-\alpha}\Lambda_\eta(s),
   \qquad
   F_{\alpha,\psi}(s)=\left(-\frac s2\right)^{-\alpha}\Lambda(s).
   \tag{0.9}
   \]
   These are the meromorphic continuations of the Mellin transforms in (0.8) to
   \(\Omega=\mathbb C\setminus[0,\infty)\). In the critical strip
   \(0<\Re s<1\),
   - the zero sets of \(F_{\alpha,\varphi}\) and \(F_{\alpha,\psi}\), away from the cut, are exactly the nontrivial zeros of \(\zeta\), with multiplicity, for every \(\alpha>0\);
   - the boundary values on the positive real axis satisfy
     \[
     F_{\alpha,\varphi}(x\pm i0)
       =\left(\frac2x\right)^\alpha e^{\pm i\pi\alpha}\Lambda_\eta(x),
     \qquad
     F_{\alpha,\psi}(x\pm i0)
       =\left(\frac2x\right)^\alpha e^{\pm i\pi\alpha}\Lambda(x),
     \qquad 0<x<1,
     \tag{0.10}
     \]
     so the monodromy jump is explicit and nonzero whenever \(\alpha\notin\mathbb Z\);
   - at \(s=0\), along every sector inside \(\Omega\),
     \[
     \lim_{s\to0}s\left(-\frac s2\right)^\alpha F_{\alpha,\varphi}(s)=1,
     \qquad
     \lim_{s\to0}s\left(-\frac s2\right)^\alpha F_{\alpha,\psi}(s)=-1.
     \tag{0.11}
     \]
   Consequently, for every fixed \(\alpha>0\),
   \[
   \mathrm{RH}\iff
   \{s:\,0<\Re s<1,\ s\notin[0,\infty),\ F_{\alpha,\varphi}(s)=0\}
     \subseteq\{s:\Re s=1/2\},
   \tag{0.12}
   \]
   and the same equivalence holds with \(F_{\alpha,\psi}\). This is a zero-set reformulation of RH, not a proof.

5. **Renormalized Hadamard derivative.** For \(0<\alpha<1\), define
   \[
   (\mathcal D_\alpha^{H,R}\varphi)(t)
      :=t\frac{d}{dt}\mathcal R_{1-\alpha}^\varphi(t),
   \qquad
   (\mathcal D_\alpha^{H,R}\psi)(t)
      :=t\frac{d}{dt}\mathcal R_{1-\alpha}^\psi(t).
   \tag{0.13}
   \]
   Then
   \[
   \mathscr M[\mathcal D_\alpha^{H,R}\varphi](s)
      =\left(-\frac s2\right)^{\alpha}\Lambda_\eta(s),
   \qquad
   \mathscr M[\mathcal D_\alpha^{H,R}\psi](s)
      =\left(-\frac s2\right)^{\alpha}\Lambda(s),
   \qquad \Re s<0,
   \tag{0.14}
   \]
   with the same zero-set interpretation in \(0<\Re s<1\).

No positivity, sign, or zero-free-region information about \(\zeta\) is produced: the prefactors are explicit and nonvanishing in the critical strip. The contribution is the exact renormalized operator calculus and its boundary data, which the archived report explicitly left open.

---

## 1. Conventions and elementary theta identities

### 1.1 Mellin conventions and the branch of \((-s/2)^{-\alpha}\)

For a measurable function \(g\) on \((0,\infty)\),

\[
\mathcal M g(z)=\int_0^\infty t^{z-1}g(t)\,dt,\qquad
\mathscr M g(s):=\mathcal M g(s/2)=\int_0^\infty t^{s/2-1}g(t)\,dt,
\tag{1.1}
\]

whenever the integral converges. All vertical strips below refer to absolute convergence unless stated otherwise.

For \(s\in\Omega:=\mathbb C\setminus[0,\infty)\) we use the principal logarithm
\(\Log\) with \(-\pi<\arg z<\pi\) and set

\[
\left(-\frac s2\right)^{-\alpha}
 :=\exp\!\left[-\alpha\,\Log\!\left(-\frac s2\right)\right],
\qquad
\left(-\frac s2\right)^{\alpha}
 :=\exp\!\left[\alpha\,\Log\!\left(-\frac s2\right)\right].
\tag{1.2}
\]

On \(\Re s<0\) one has \(-s/2>0\), so the branch value is the ordinary positive power. On the upper and lower half-planes the branch is analytic; across \((0,\infty)\) the two boundary values differ by \(e^{\pm i\pi\alpha}\) as computed in (0.10).

### 1.2 Theta kernels and canonical flat remainders

Recall the classical modular identities (Jacobi/Poisson summation)

\[
\theta_3(t):=1+2\psi(t)=t^{-1/2}\theta_3(1/t),
\tag{1.3}
\]
\[
\theta_4(t):=1-2\varphi(t)=t^{-1/2}\theta_2(1/t),
\qquad
\theta_2(u)=2\sum_{m=0}^{\infty}e^{-\pi(m+\frac12)^2u}.
\tag{1.4}
\]

They give

\[
\psi(t)=t^{-1/2}\psi(1/t)+\frac12\bigl(t^{-1/2}-1\bigr),
\tag{1.5}
\]
\[
\varphi(t)=\frac12-t^{-1/2}\sum_{m=0}^{\infty}e^{-\pi(m+\frac12)^2/t}.
\tag{1.6}
\]

Define the two canonical remainders

\[
q(t):=\varphi(t)-\frac12
   =-t^{-1/2}\sum_{m=0}^{\infty}e^{-\pi(m+\frac12)^2/t},
\tag{1.7}
\]
\[
r(t):=\psi(t)-\frac{1}{2\sqrt t}+\frac12
   =t^{-1/2}\psi(1/t).
\tag{1.8}
\]

### Lemma 1.1 (flatness and boundedness)

The functions \(q,r\) are smooth on \((0,\infty)\), and for every \(N\ge0\) there are constants \(C_N,D_N\) such that

\[
|q(t)|\le C_N t^N,\qquad |r(t)|\le D_N t^N
\qquad(0<t\le1).
\tag{1.9}
\]

Moreover,

\[
\lim_{t\to\infty}q(t)=-\frac12,\qquad
\lim_{t\to\infty}r(t)=\frac12,
\qquad q(0+)=r(0+)=0.
\tag{1.10}
\]

In particular \(q,r\) are bounded on \((0,\infty)\).

**Proof.** Formula (1.7) gives for \(0<t\le1\)

\[
|q(t)|\le t^{-1/2}e^{-\pi/(4t)}\sum_{m=1}^{\infty}e^{-c(m+\frac12)^2/t},
\]

which is \(O(t^N)\) for every \(N\) because of the factor \(e^{-\pi/(4t)}\) and the super-polynomial decay of the sum as \(t\downarrow0\). For \(r\), (1.8) and (1.6)--(1.7) give, as \(u:=1/t\to\infty\),

\[
r(t)=t^{-1/2}\psi(1/t)=t^{-1/2}\left(\frac{\sqrt t}{2}-\frac12+O(e^{-\pi/t})\right)
      =\frac12-\frac1{2\sqrt t}+O(t^{-1/2}e^{-\pi/t}),
\]

and for \(t\le1\) the same exponential estimate $e^{-\pi/t}$ proves (1.9) for \(r\). The first limit in (1.10) follows from \(\varphi(t)=e^{-\pi t}+\cdots\to0\), and the second from \(r(t)=t^{-1/2}\psi(1/t)\to\frac12\) as \(t\to\infty\) because \(\psi(u)\sim\frac{1}{2\sqrt u}\) as \(u\downarrow0\). \(\square\)

### Lemma 1.2 (Mellin transforms in their half-planes)

The ordinary Mellin transforms satisfy

\[
\mathcal M\varphi(z)=\pi^{-z}\Gamma(z)\eta(2z),\qquad \Re z>0,
\tag{1.11}
\]
\[
\mathcal M\psi(z)=\pi^{-z}\Gamma(z)\zeta(2z),\qquad \Re z>\frac12.
\tag{1.12}
\]

For \(q=\varphi-\frac12\) and \(r=\psi-\frac1{2\sqrt t}+\frac12\),

\[
\mathcal M q(z)=\pi^{-z}\Gamma(z)\eta(2z),\qquad \Re z<0,
\tag{1.13}
\]
\[
\mathcal M r(z)=\pi^{z-1/2}\Gamma\!\left(\frac12-z\right)\zeta(1-2z),
\qquad \Re z<0.
\tag{1.14}
\]

The right side of (1.13) is the analytic continuation of the right side of (1.11); the right side of (1.14) equals the analytic continuation of \(\pi^{-z}\Gamma(z)\zeta(2z)\) by the functional equation.

**Proof.** Formulas (1.11)--(1.12) are standard termwise Mellin integrals (as in the archived report; absolute convergence requires \(\Re(2z)>0\), respectively \(\Re(2z)>1\)).

For (1.13): \(q(t)\to0\) flat at \(0\) and \(q(t)\to-\frac12\) at \(\infty\), so the integral converges absolutely for \(\Re z<0\). Integration by parts, with the boundary terms vanishing because \(t^zq(t)\to0\) at both ends, gives

\[
\mathcal M q(z)
 =-\frac1z\int_0^\infty t^z\varphi'(t)\,dt.
\]

The derivative \(\varphi'\) is flat at \(0\) and exponentially decaying at \(\infty\); moreover, for \(\Re w>3/2\) termwise differentiation of the alternating theta series gives

\[
\mathcal M(\varphi')(w)
 =-\pi^{1-w}\Gamma(w)\eta(2w-2),
\tag{1.15}
\]

and both sides are entire in \(w\): the integral is entire because \(\varphi'\) is flat at \(0\) and exponentially decaying, while at \(w=-k\) (\(k\ge0\)) the pole of \(\Gamma\) cancels the trivial zero of \(\eta(2w-2)\). Evaluating (1.15) at \(w=z+1\) gives

\[
\mathcal M q(z)
 =-\frac1z\left(-\pi^{-z}\Gamma(z+1)\eta(2z)\right)
 =\pi^{-z}\Gamma(z)\eta(2z).
\]

For (1.14): from \(r(t)=t^{-1/2}\psi(1/t)\), the substitution \(v=1/t\) gives, for \(\Re z<0\),

\[
\begin{aligned}
\mathcal M r(z)
 &=\int_0^\infty t^{z-1}t^{-1/2}\psi(1/t)\,dt \\
 &=\int_0^\infty v^{-z-1/2}\psi(v)\,dv
  =\mathcal M\psi\!\left(\frac12-z\right).
\end{aligned}
\]

Since \(\Re(\frac12-z)>\frac12\) for \(\Re z<0\), (1.12) yields (1.14). \(\square\)

---

## 2. Cutoff-dependent Hadamard integrals

### Definition 2.1 (truncated Hadamard integral)

For \(\alpha>0\), \(\varepsilon>0\), and measurable \(f\) on \([\varepsilon,\infty)\), set

\[
I_\varepsilon^{\alpha,H}f(t)
 :=\frac1{\Gamma(\alpha)}\int_\varepsilon^t
   \left(\log\frac tu\right)^{\alpha-1}f(u)\,\frac{du}{u},
   \qquad t>\varepsilon,
\tag{2.1}
\]

and \(I_\varepsilon^{\alpha,H}f(t):=0\) for \(0<t\le\varepsilon\).

### Lemma 2.2 (finite-cutoff Mellin identity)

Let \(f\in\{\varphi,\psi\}\), \(\alpha>0\), \(\varepsilon>0\). Then the integral

\[
\mathscr M[I_\varepsilon^{\alpha,H}f](s)
 =\int_0^\infty t^{s/2-1}I_\varepsilon^{\alpha,H}f(t)\,dt
\]

converges absolutely exactly in the half-plane \(\Re s<0\), and there

\[
\boxed{\ 
\mathscr M[I_\varepsilon^{\alpha,H}f](s)
 =\left(-\frac s2\right)^{-\alpha}
   \int_\varepsilon^\infty u^{s/2-1}f(u)\,du.
\ }
\tag{2.2}
\]

The truncated integral \(\int_\varepsilon^\infty u^{s/2-1}f(u)\,du\) is entire in \(s\).

**Proof.** Put \(z=s/2\). For \(t>\varepsilon\), substitute \(u=te^{-w}\); then \(W=\log(t/\varepsilon)\) and

\[
I_\varepsilon^{\alpha,H}f(t)
 =\frac1{\Gamma(\alpha)}
   \int_0^W w^{\alpha-1}f(te^{-w})\,dw.
\tag{2.3}
\]

Since \(f\) is smooth on \((0,\infty)\) and tends to \(0\) at \(\infty\), it is bounded on \([\varepsilon,\infty)\). From (2.3) and \(0\le w\le W=\log(t/\varepsilon)\) we obtain
\[
|I_\varepsilon^{\alpha,H}f(t)|\le
 \frac{\sup_{u\ge\varepsilon}|f(u)|}{\Gamma(\alpha)}
 \int_0^W w^{\alpha-1}\,dw
 =O\bigl((1+\log t)^\alpha\bigr),\qquad t\to\infty.
\]
Hence \(t^{z-1}I_\varepsilon^{\alpha,H}f(t)\) is absolutely integrable at \(\infty\) for \(\Re z<0\). Near \(t=\varepsilon\), unwinding the definition gives \(I_\varepsilon^{\alpha,H}f(t)=O((\log(t/\varepsilon))^\alpha)\to0\), so there is no lower obstruction. To see that the half-plane \(\Re z<0\) is sharp for absolute convergence, note that \(f(t)>0\) for \(t>0\) for both kernels and choose \(0<c\le f(u)\le C\) on the fixed interval \([\varepsilon,2\varepsilon]\). The range \(u=te^{-w}\in[\varepsilon,2\varepsilon]\) corresponds to
\(w\in[\log(t/(2\varepsilon)),\log(t/\varepsilon)]\). Hence, for large
\(t\) and some constant \(c'>0\),
\[
I_\varepsilon^{\alpha,H}f(t)\ge
 \frac{c}{\Gamma(\alpha)}
 \int_{\log(t/(2\varepsilon))}^{\log(t/\varepsilon)}
 w^{\alpha-1}\,dw
 \ge c'(1+\log t)^{\alpha-1}.
\]
On the boundary line \(\Re z=0\) (and on \(\Re z>0\)) this lower bound
against \(|t^{z-1}|=t^{\Re z-1}\) is not integrable at \(\infty\): at
\(\Re z=0\) it behaves like \(t^{-1}(1+\log t)^{\alpha-1}\), whose
integral \(\int^\infty dw\,w^{\alpha-1}\) diverges for every
\(\alpha>0\), and for \(\Re z>0\) it decays even more slowly. Thus
absolute convergence holds exactly for \(\Re z<0\).

For \(\Re z<0\), Fubini's theorem is justified by the following absolute majorant. Interchanging \(t\) and \(u\), and writing \(t=ue^w\), one obtains

\[
\begin{aligned}
\int_\varepsilon^\infty t^{z-1}I_\varepsilon^{\alpha,H}f(t)\,dt
 &=\frac1{\Gamma(\alpha)}
   \int_\varepsilon^\infty f(u)\frac{du}{u}
   \int_{t=u}^\infty t^{z-1}
       \left(\log\frac tu\right)^{\alpha-1}dt \\
 &=\frac1{\Gamma(\alpha)}
   \int_\varepsilon^\infty f(u)u^{z-1}\,du
   \int_0^\infty w^{\alpha-1}e^{zw}\,dw.
\end{aligned}
\]

The inner integral equals \(\Gamma(\alpha)(-z)^{-\alpha}\) for \(\Re z<0\). Absolute convergence of the double integral follows because

\[
\int_0^\infty |w|^{\alpha-1}e^{\Re z\,w}\,dw
  =\Gamma(\alpha)(-\Re z)^{-\alpha}<\infty
\]

and \(\int_\varepsilon^\infty |f(u)|u^{\Re z-1}du<\infty\); here we use that \(|f(u)|\le C\) for large \(u\) and \(u^{\Re z-1}\) is integrable at \(\infty\) for \(\Re z<0\). This proves (2.2). Finally, entire dependence of \(\int_\varepsilon^\infty u^{z-1}f(u)\,du\) on \(z\) follows from local uniform domination: for \(z\) in a compact set, \(|u^{z-1}|\le C u^{A-1}\), and \(f\) is exponentially decaying for \(\psi\) and \(\varphi\), and integrable near \(\varepsilon\). \(\square\)

### Lemma 2.3 (boundary decompositions of the truncated ordinary Mellin integrals)

For \(\varepsilon>0\), define

\[
Q_\varepsilon^\varphi(z):=\int_0^\varepsilon u^{z-1}q(u)\,du,
\qquad
Q_\varepsilon^\psi(z):=\int_0^\varepsilon u^{z-1}r(u)\,du.
\tag{2.4}
\]

Both \(Q_\varepsilon^\varphi,Q_\varepsilon^\psi\) are entire functions of \(z\) (by (1.9)). For every \(z\in\mathbb C\),

\[
\int_\varepsilon^\infty u^{z-1}\varphi(u)\,du
 =\pi^{-z}\Gamma(z)\eta(2z)-\frac{\varepsilon^z}{2z}
   -Q_\varepsilon^\varphi(z),
\tag{2.5}
\]
\[
\int_\varepsilon^\infty u^{z-1}\psi(u)\,du
 =\pi^{-z}\Gamma(z)\zeta(2z)
   -\frac{\varepsilon^{z-1/2}}{2(z-\frac12)}
   +\frac{\varepsilon^z}{2z}
   -Q_\varepsilon^\psi(z).
\tag{2.6}
\]

Here the right sides are entire as well; the apparent poles at \(z=0\) (and at \(z=\frac12\) in (2.6)) cancel.

**Proof.** The integrals on the left are entire: for \(u\ge\varepsilon\), \(u^{z-1}\) is locally uniformly dominated by \(C u^{A-1}\), and \(\varphi,\psi\) decay exponentially at \(\infty\).

For \(\Re z>0\), \(\varphi(u)=\frac12+q(u)\) gives

\[
\int_\varepsilon^\infty u^{z-1}\varphi(u)\,du
 =\mathcal M\varphi(z)-\int_0^\varepsilon u^{z-1}\!\left(\frac12+q(u)\right)du
 =\pi^{-z}\Gamma(z)\eta(2z)-\frac{\varepsilon^z}{2z}
  -Q_\varepsilon^\varphi(z),
\]

which is exactly (2.5). Both sides are entire in \(z\), so equality extends to all \(z\in\mathbb C\) (at \(z=0\) the pole \(1/(2z)\) of \(\Gamma(z)\eta(2z)\) is canceled by \(-\varepsilon^z/(2z)\)).

For \(\Re z>\frac12\), write \(\psi(u)=r(u)+\frac{1}{2\sqrt u}-\frac12\). Then

\[
\begin{aligned}
\int_\varepsilon^\infty u^{z-1}\psi(u)\,du
 &=\mathcal M\psi(z)-\int_0^\varepsilon u^{z-1}r(u)\,du
   -\int_0^\varepsilon \frac{u^{z-3/2}}2\,du
   +\int_0^\varepsilon\frac{u^{z-1}}2\,du \\
 &=\pi^{-z}\Gamma(z)\zeta(2z)-Q_\varepsilon^\psi(z)
   -\frac{\varepsilon^{z-1/2}}{2(z-\frac12)}
   +\frac{\varepsilon^z}{2z},
\end{aligned}
\]

which is (2.6). Again the left side is entire and the poles on the right at \(z=\frac12\) and \(z=0\) cancel. \(\square\)

### Theorem 2.4 (cutoff-dependent Hadamard Mellin theorem with exact boundary terms)

For every \(\alpha>0\), \(\varepsilon>0\), and \(f\in\{\varphi,\psi\}\), formula (2.2) holds for \(\Re s<0\) and extends uniquely by analytic continuation to a function holomorphic on \(\Omega=\mathbb C\setminus[0,\infty)\) except for the branch point at \(s=0\) (and, for \(\psi\), an explicit meromorphic factor). Explicitly, for \(\Re s<0\),

\[
\boxed{\ 
\mathscr M[I_\varepsilon^{\alpha,H}\varphi](s)
 =\left(-\frac s2\right)^{-\alpha}
  \left[
    \Lambda_\eta(s)-\frac{\varepsilon^{s/2}}{s}
    -Q_\varepsilon^\varphi(s/2)
  \right],
\ }
\tag{2.7}
\]
\[
\boxed{\ 
\mathscr M[I_\varepsilon^{\alpha,H}\psi](s)
 =\left(-\frac s2\right)^{-\alpha}
  \left[
    \Lambda(s)-\frac{\varepsilon^{(s-1)/2}}{s-1}
    +\frac{\varepsilon^{s/2}}{s}
    -Q_\varepsilon^\psi(s/2)
  \right],
\ }
\tag{2.8}
\]
where
\[
\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s),\qquad
\Lambda_\eta(s)=\pi^{-s/2}\Gamma(s/2)\eta(s).
\]
The right sides are the meromorphic continuations of the left sides to
\(\Omega\) (respectively their restrictions to the upper and lower half-planes).

**Proof.** Combine Lemma 2.2 with Lemma 2.3, replacing \(z=s/2\). Notice that
\(\varepsilon^z/(2z)=\varepsilon^{s/2}/s\) and
\(\varepsilon^{z-1/2}/[2(z-\frac12)]=\varepsilon^{(s-1)/2}/(s-1)\). Both right sides are holomorphic in \(\Omega\) except at \(s=0\) (branch point), because the entire remainder terms cancel all poles at the origin; for \(\psi\), \(\Lambda(s)\) has the usual meromorphic continuation. \(\square\)

### Remark 2.5 (exact critical-strip boundary terms)

For \(0<\Re s<1\), the analytic continuations in (2.7)--(2.8) have the following behavior as \(\varepsilon\downarrow0\):

- For \(\varphi\), the cutoff boundary term is
  \[
  \mathcal B_\varepsilon^{\varphi}(s)
   =-\left(-\frac s2\right)^{-\alpha}
     \left(\frac{\varepsilon^{s/2}}{s}
       +Q_\varepsilon^\varphi(s/2)\right).
  \]
  Since \(\Re s>0\), \(\varepsilon^{s/2}/s\to0\); and since \(q\) is flat at \(0\), \(Q_\varepsilon^\varphi(s/2)=O(\varepsilon^{\Re(s)/2+N})\) for every \(N>0\). Thus
  \(\mathcal B_\varepsilon^{\varphi}(s)\to0\) locally uniformly in
  \(0<\Re s<1\). Hence the raw cutoff analytic continuation converges to
  \(F_{\alpha,\varphi}(s)\).

- For \(\psi\), the cutoff boundary term contains
  \[
  \left(-\frac s2\right)^{-\alpha}
    \left(-\frac{\varepsilon^{(s-1)/2}}{s-1}\right),
  \]
  which is the genuine singular boundary term: since
  \(\Re((s-1)/2)<0\) in \(0<\Re s<1\), this term diverges as
  \(\varepsilon\downarrow0\). The remaining terms
  \(\varepsilon^{s/2}/s\) and \(Q_\varepsilon^\psi(s/2)\) vanish because
  \(\Re s>0\) and \(r\) is flat at \(0\). Removing the single displayed
  divergent term (which is exactly what the time-domain counterterm in
  (0.6) does at the Mellin level, see Lemma 3.4) leaves
  \(\left(-s/2\right)^{-\alpha}\Lambda(s)=F_{\alpha,\psi}(s)\).

This is the precise sense in which the renormalized Hadamard calculus in the critical strip requires the lower-cutoff boundary term for \(\psi\), while for \(\varphi\) the raw truncated transform already has a finite analytic continuation.

---

## 3. Renormalized finite-part Hadamard calculus

### Definition 3.1 (finite-part operators)

For \(\alpha>0\), \(t>0\), and \(\varepsilon>0\) with \(\varepsilon<t\), set

\[
W_\varepsilon(t):=\log\frac t\varepsilon.
\tag{3.1}
\]

Define

\[
\mathcal R_\alpha^\varphi(t)
 :=\lim_{\varepsilon\downarrow0}
   \left[
     I_\varepsilon^{\alpha,H}\varphi(t)
     -\frac{W_\varepsilon(t)^\alpha}{2\Gamma(\alpha+1)}
   \right],
\tag{3.2}
\]
\[
\mathcal R_\alpha^\psi(t)
 :=\lim_{\varepsilon\downarrow0}
   \left[
     I_\varepsilon^{\alpha,H}\psi(t)
     -\frac{E_\alpha(W_\varepsilon(t))}{2\sqrt t\,\Gamma(\alpha)}
     +\frac{W_\varepsilon(t)^\alpha}{2\Gamma(\alpha+1)}
   \right],
\tag{3.3}
\]
with \(E_\alpha\) as in (0.7):
\[
E_\alpha(W)=\int_0^W w^{\alpha-1}e^{w/2}\,dw.
\]

### Theorem 3.2 (existence and canonical integral representations)

For every \(\alpha>0\) and \(t>0\), both limits (3.2)--(3.3) exist and equal

\[
\boxed{\ 
\mathcal R_\alpha^\varphi(t)
 =\frac1{\Gamma(\alpha)}
   \int_0^\infty w^{\alpha-1}
     q(te^{-w})\,dw,
\ }
\tag{3.4}
\]
\[
\boxed{\ 
\mathcal R_\alpha^\psi(t)
 =\frac1{\Gamma(\alpha)}
   \int_0^\infty w^{\alpha-1}
     r(te^{-w})\,dw.
\ }
\tag{3.5}
\]

The integrals converge absolutely for every \(t>0\); the resulting functions are smooth on \((0,\infty)\), flat at \(t=0\), and grow at most like a power of \(\log t\) as \(t\to\infty\). More precisely, as \(t\to\infty\),

\[
\mathcal R_\alpha^\varphi(t)
 =-\frac{(\log t)^\alpha}{2\Gamma(\alpha+1)}+O\bigl((\log t)^{\alpha-1}\bigr),
\tag{3.6}
\]
\[
\mathcal R_\alpha^\psi(t)
 =\frac{(\log t)^\alpha}{2\Gamma(\alpha+1)}+O\bigl((\log t)^{\alpha-1}\bigr).
\tag{3.7}
\]

**Proof.** With \(u=te^{-w}\) and \(W=\log(t/\varepsilon)\), formula (2.3) gives

\[
I_\varepsilon^{\alpha,H}\varphi(t)
 =\frac1{\Gamma(\alpha)}\int_0^W w^{\alpha-1}
   \left(\frac12+q(te^{-w})\right)dw
 =\frac{W^\alpha}{2\Gamma(\alpha+1)}
  +\frac1{\Gamma(\alpha)}\int_0^W w^{\alpha-1}q(te^{-w})\,dw.
\]

Subtracting \(W^\alpha/(2\Gamma(\alpha+1))\) leaves an integral over
\((0,W)\). As \(W\to\infty\), \(te^{-w}\downarrow0\), and by (1.9)
\(|q(te^{-w})|\le C_N t^N e^{-Nw}\). Choosing \(N>\alpha\), the integrand is dominated by an integrable function of \(w\) on \([1,\infty)\). Hence the limit is (3.4). The same computation with \(q(t)=0\) replaced by \(r\) and using
\(\psi(u)=r(u)+1/(2\sqrt u)-1/2\) yields

\[
I_\varepsilon^{\alpha,H}\psi(t)
 =\frac{E_\alpha(W)}{2\sqrt t\,\Gamma(\alpha)}
  -\frac{W^\alpha}{2\Gamma(\alpha+1)}
  +\frac1{\Gamma(\alpha)}\int_0^W w^{\alpha-1}r(te^{-w})\,dw,
\]

which proves (3.5) after subtracting the first two terms exactly as in (3.3).

For the tail estimates, split the \(w\)-integral in (3.4) at \(w=\log t\). For \(0\le w\le\log t\) one has \(te^{-w}\ge1\), where \(q(te^{-w})=-\frac12+\varphi(te^{-w})\) and \(\varphi(u)=O(e^{-\pi u})\). Thus the constant \(-\frac12\) gives \(-(\log t)^\alpha/(2\Gamma(\alpha+1))\), while the \(\varphi\)-term contributes \(O((\log t)^{\alpha-1})\) (for \(\alpha<1\) split further at \(\frac12\log t\) to avoid the weak singularity at \(w=0\)). For \(w\ge\log t\) one has \(te^{-w}\le1\), and (1.9) with \(N>\alpha\) gives
\[
\int_{\log t}^{\infty}w^{\alpha-1}|q(te^{-w})|\,dw
 \le C_N t^N\int_{\log t}^{\infty}e^{-Nw}w^{\alpha-1}\,dw
 =O((\log t)^{\alpha-1}).
\]
This proves (3.6). The proof of (3.7) is the same after writing
\(r(u)=\frac12-\frac1{2\sqrt u}+\psi(u)\) for \(u\ge1\); the
\(-1/(2\sqrt u)\) term produces the leading
\(+(\log t)^\alpha/(2\Gamma(\alpha+1))\), with the same
\(O((\log t)^{\alpha-1})\) error, and the flatness of \(r\) at \(0\)
handles \(w\ge\log t\). \(\square\)

### Lemma 3.3 (Mellin transforms of the renormalized operators)

For \(\alpha>0\) and \(\Re s<0\),

\[
\boxed{\ 
\mathscr M[\mathcal R_\alpha^\varphi](s)
 =\left(-\frac s2\right)^{-\alpha}\Lambda_\eta(s),
\ }
\tag{3.8}
\]
\[
\boxed{\ 
\mathscr M[\mathcal R_\alpha^\psi](s)
 =\left(-\frac s2\right)^{-\alpha}\Lambda(s),
\ }
\tag{3.9}
\]
with \(\Lambda_\eta=\pi^{-s/2}\Gamma(s/2)\eta(s)\) and
\(\Lambda=\pi^{-s/2}\Gamma(s/2)\zeta(s)\).

**Proof.** Put \(z=s/2\). By (3.4), (1.9), and \(\Re z<0\), Fubini's theorem applies to

\[
\int_0^\infty t^{z-1}\mathcal R_\alpha^\varphi(t)\,dt
 =\frac1{\Gamma(\alpha)}
  \int_0^\infty t^{z-1}\int_0^\infty w^{\alpha-1}q(te^{-w})\,dw\,dt.
\]

Substitute \(u=te^{-w}\) (so \(t=ue^w\), \(dt=e^wdu\)):

\[
t^{z-1}dt=u^{z-1}e^{zw}du.
\]

Therefore

\[
\mathcal M(\mathcal R_\alpha^\varphi)(z)
 =\frac1{\Gamma(\alpha)}
  \left(\int_0^\infty u^{z-1}q(u)\,du\right)
  \left(\int_0^\infty w^{\alpha-1}e^{zw}\,dw\right).
\]

The \(w\)-integral equals \(\Gamma(\alpha)(-z)^{-\alpha}\) for \(\Re z<0\), and by (1.13) the \(u\)-integral equals \(\pi^{-z}\Gamma(z)\eta(2z)\). This gives (3.8). The calculation for \(r\) is identical, using (1.14):

\[
\mathcal M(\mathcal R_\alpha^\psi)(z)
 =(-z)^{-\alpha}\mathcal M r(z)
 =(-z)^{-\alpha}\pi^{z-1/2}\Gamma(\tfrac12-z)\zeta(1-2z).
\]

By the classical functional equation of the completed zeta function
\(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)=\Lambda(1-s)\), the right side equals \((-z)^{-\alpha}\pi^{-z}\Gamma(z)\zeta(2z)\), i.e. (3.9) with \(s=2z\). \(\square\)

### Lemma 3.4 (exact cancellation by the time-domain counterterms)

Let \(B_\varepsilon^\varphi,B_\varepsilon^\psi\) denote the time-domain counterterms that are subtracted in (3.2)--(3.3):
\[
B_\varepsilon^\varphi(t):=\frac{(\log(t/\varepsilon))^\alpha}{2\Gamma(\alpha+1)},
\]
\[
B_\varepsilon^\psi(t):=
 \frac{E_\alpha(\log(t/\varepsilon))}{2\sqrt t\,\Gamma(\alpha)}
 -\frac{(\log(t/\varepsilon))^\alpha}{2\Gamma(\alpha+1)},
\]
for \(t>\varepsilon\), both extended by \(0\) for \(t\le\varepsilon\). Then for every \(\alpha>0\) and \(\Re s<0\),
\[
\mathscr M[B_\varepsilon^\varphi](s)
 =\left(-\frac s2\right)^{-\alpha}
   \left(-\frac{\varepsilon^{s/2}}{s}\right),
\tag{3.10}
\]
\[
\mathscr M[B_\varepsilon^\psi](s)
 =\left(-\frac s2\right)^{-\alpha}
   \left(
     \frac{\varepsilon^{(s-1)/2}}{1-s}
     +\frac{\varepsilon^{s/2}}{s}
   \right).
\tag{3.11}
\]

Consequently, subtracting \(B_\varepsilon^\varphi\) from
\(I_\varepsilon^{\alpha,H}\varphi\), respectively subtracting
\(B_\varepsilon^\psi\) from \(I_\varepsilon^{\alpha,H}\psi\), cancels
*exactly* the cutoff boundary terms in (2.7)--(2.8), leaving a limit as
\(\varepsilon\downarrow0\) with no remaining lower-cutoff contribution.

**Proof.** Put \(z=s/2\), \(t=\varepsilon e^W\), so
\(t^{z-1}dt=\varepsilon^z e^{zW}dW\), \(W\in(0,\infty)\). For the first,
\[
\begin{aligned}
\mathscr M[B_\varepsilon^\varphi](s)
 &=\frac1{2\Gamma(\alpha+1)}
   \int_0^\infty \varepsilon^z e^{zW}W^\alpha\,dW \\
 &=\frac{\varepsilon^z}{2\Gamma(\alpha+1)}
   \Gamma(\alpha+1)(-z)^{-\alpha-1}
 =\left(-\frac s2\right)^{-\alpha}
   \left(-\frac{\varepsilon^{s/2}}{s}\right),
\end{aligned}
\]
since \((-z)^{-\alpha-1}=(-z)^{-\alpha}(-z)^{-1}\) and \((-z)^{-1}=-1/z\). Thus the last expression is
\(\frac{\varepsilon^z}{2}(-z)^{-\alpha}(-1/z)=(-z)^{-\alpha}(-\varepsilon^z/(2z))=(-z)^{-\alpha}(-\varepsilon^{s/2}/s)\), which proves (3.10).

For the second, split \(B_\varepsilon^\psi=A_\varepsilon-W_\alpha\), with
\[
A_\varepsilon(t)=\frac{1}{2\sqrt t\,\Gamma(\alpha)}
  \int_0^{\log(t/\varepsilon)}w^{\alpha-1}e^{w/2}\,dw,
\qquad
W_\alpha(t)=\frac{(\log(t/\varepsilon))^\alpha}{2\Gamma(\alpha+1)}.
\]
For \(A_\varepsilon\),
\[
\begin{aligned}
\mathscr M[A_\varepsilon](s)
 &=\frac{\varepsilon^{z-1/2}}{2\Gamma(\alpha)}
   \int_0^\infty e^{(z-1/2)W}
     \int_0^W w^{\alpha-1}e^{w/2}\,dw\,dW \\
 &=\frac{\varepsilon^{z-1/2}}{2\Gamma(\alpha)}
   \int_0^\infty w^{\alpha-1}e^{w/2}
     \left(\int_w^\infty e^{(z-1/2)W}dW\right)dw \\
 &=\frac{\varepsilon^{z-1/2}}{2\Gamma(\alpha)}
   \int_0^\infty w^{\alpha-1}e^{w/2}
     \frac{e^{(z-1/2)w}}{\frac12-z}\,dw \\
 &=\frac{\varepsilon^{z-1/2}}{1-2z}
   \frac{1}{\Gamma(\alpha)}
   \int_0^\infty w^{\alpha-1}e^{zw}\,dw \\
 &=\left(-\frac s2\right)^{-\alpha}
   \frac{\varepsilon^{(s-1)/2}}{1-s},
\end{aligned}
\]
because \(\int_w^\infty e^{(z-1/2)W}dW
=e^{(z-1/2)w}/(\frac12-z)\) for \(\Re z<\frac12\), and the resulting integral is \(\Gamma(\alpha)(-z)^{-\alpha}\). Finally,
\[
\mathscr M[W_\alpha](s)
 =\left(-\frac s2\right)^{-\alpha}
   \left(-\frac{\varepsilon^{s/2}}{s}\right)
\]
has been computed in (3.10), so
\(\mathscr M[B_\varepsilon^\psi]
=\mathscr M[A_\varepsilon]-\mathscr M[W_\alpha]\)
gives (3.11). \(\square\)

---

## 4. Critical-strip continuation, boundary jump, and zeros

### Definition 4.1 (canonical critical-strip functions)

For \(\alpha>0\), define on the slit plane \(\Omega=\mathbb C\setminus[0,\infty)\)

\[
F_{\alpha,\varphi}(s):=\left(-\frac s2\right)^{-\alpha}
   \Lambda_\eta(s)
 =\left(-\frac s2\right)^{-\alpha}(1-2^{1-s})\Lambda(s),
\tag{4.1}
\]
\[
F_{\alpha,\psi}(s):=\left(-\frac s2\right)^{-\alpha}
   \Lambda(s),
\tag{4.2}
\]
where \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\) and
\(\Lambda_\eta(s)=\pi^{-s/2}\Gamma(s/2)\eta(s)\).

### Theorem 4.2 (analytic continuation and zero sets)

Let \(\alpha>0\) and set
\[
\mathcal S:=\{s\in\Omega:0<\Re s<1\}.
\]
The functions \(F_{\alpha,\varphi},F_{\alpha,\psi}\) are holomorphic on \(\mathcal S\); the boundary point \(s=0\) is a branch point, and on the boundary of the strip the factor \(\Lambda(s)\) has a pole at \(s=1\). Moreover:

1. The zeros of \(F_{\alpha,\varphi}\) in \(\mathcal S\) are exactly the nontrivial zeros \(\rho\) of \(\zeta\), with the same multiplicities.
2. The zeros of \(F_{\alpha,\psi}\) in \(\mathcal S\) are exactly the nontrivial zeros \(\rho\) of \(\zeta\), with the same multiplicities.
3. The boundary values on the positive real cut are given by (0.10), and are nonzero for \(0<x<1\).
4. Whenever \(\sin(\pi\alpha)\ne0\), \(F_{\alpha,\varphi}\) and \(F_{\alpha,\psi}\) have a genuine monodromy jump across \((0,1)\subset[0,\infty)\).

**Proof.** On \(\mathcal S\), the factor \((-s/2)^{-\alpha}\) is holomorphic and nonzero: \(-s/2\) lies in the slit plane and never vanishes. The factor \(\pi^{-s/2}\) is entire and nonzero; \(\Gamma(s/2)\) is holomorphic and zero-free for \(\Re s>0\). For \(\psi\), \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)\); in \(0<\Re s<1\), \(\zeta\) has zeros precisely the nontrivial zeros and no pole, so (2) follows. For \(\varphi\),
\[
\Lambda_\eta(s)=(1-2^{1-s})\Lambda(s).
\]
If \(1-2^{1-s}=0\), then \(1-s\in \frac{2\pi i}{\log2}\mathbb Z\), hence \(\Re(1-s)=0\), i.e. \(\Re s=1\), outside \(0<\Re s<1\). Thus the extra factor is zero-free in \(\mathcal S\), and (1) follows.

For the boundary values, let \(s=x\pm i0\) with \(x>0\). If \(s=x+i0\), then
\(-s/2=-x/2-i0\) has argument \(-\pi\), so
\[
\left(-\frac s2\right)^{-\alpha}
 =\left(\frac{x}{2}\right)^{-\alpha}e^{i\pi\alpha}
 =\left(\frac2x\right)^\alpha e^{i\pi\alpha}.
\]
For \(s=x-i0\), the argument is \(+\pi\), giving
\(\left(\frac2x\right)^\alpha e^{-i\pi\alpha}\). Multiplication by
\(\Lambda_\eta(x)\) or \(\Lambda(x)\) gives (0.10). For \(0<x<1\), \(\eta(x)>0\) by the alternating series and \(\Gamma(x/2)>0\), so \(\Lambda_\eta(x)>0\). Also \(\zeta(x)<0\) on \((0,1)\) (indeed \(\eta(x)>0\) and \(1-2^{1-x}<0\)), while \(\Gamma(x/2)>0\), so \(\Lambda(x)\ne0\). The difference between the two boundary values in (0.10) is
\[
2i\sin(\pi\alpha)\left(\frac2x\right)^\alpha\Lambda_\eta(x)
\]
respectively \(2i\sin(\pi\alpha)(2/x)^\alpha\Lambda(x)\), nonzero when
\(\sin(\pi\alpha)\ne0\). \(\square\)

### Theorem 4.3 (boundary asymptotics at \(s=0\))

On every sector \(|\arg(-s/2)|\le\pi-\delta\) inside \(\Omega\) as \(s\to0\),

\[
\Lambda_\eta(s)=\frac1s+O(1),\qquad
\Lambda(s)=-\frac1s+O(1).
\tag{4.3}
\]

Hence

\[
F_{\alpha,\varphi}(s)
 =\left(-\frac s2\right)^{-\alpha}\left(\frac1s+O(1)\right),
\qquad
F_{\alpha,\psi}(s)
 =\left(-\frac s2\right)^{-\alpha}\left(-\frac1s+O(1)\right),
\tag{4.4}
\]
which gives (0.11).

**Proof.** As \(s\to0\), \(\Gamma(s/2)=2/s+O(1)\), \(\pi^{-s/2}=1+O(s)\), \(\eta(0)=\frac12\), so \(\Lambda_\eta(s)=\pi^{-s/2}\Gamma(s/2)\eta(s)=1/s+O(1)\). Also \(\zeta(0)=-\frac12\), so \(\Lambda(s)=\pi^{-s/2}\Gamma(s/2)\zeta(s)=-1/s+O(1)\). Multiplying by \((-s/2)^{-\alpha}\) proves (4.4). \(\square\)

### Corollary 4.4 (zero-set reformulation of RH)

For every \(\alpha>0\), the following are equivalent:

\[
\mathrm{RH},
\tag{4.5}
\]
\[
\{s\in\mathcal S:F_{\alpha,\varphi}(s)=0\}\subseteq
  \{s:\Re s=1/2\},
\tag{4.6}
\]
\[
\{s\in\mathcal S:F_{\alpha,\psi}(s)=0\}\subseteq
  \{s:\Re s=1/2\}.
\tag{4.7}
\]

More precisely, the zero sets in (4.6)--(4.7) are the nontrivial zeros of \(\zeta\), so these are reformulations, not new tests.

**Proof.** By Theorem 4.2 the zero sets are exactly the nontrivial zeros \(\rho=\beta+i\gamma\) with \(0<\beta<1\). Thus all have \(\Re s=1/2\) precisely when all nontrivial zeros satisfy \(\beta=1/2\), which is RH. \(\square\)

### Remark 4.5 (comparison with the archived linear-symbol result)

The archived Riemann--Liouville theorem (Part II, Theorem 3.2) gives
\[
\mathcal M(I_{0+}^{\alpha}\varphi)\!\left(\frac s2-\alpha\right)
 =\frac{\Gamma(1-s/2)}{\Gamma(1+\alpha-s/2)}\,
  \pi^{-s/2}\Gamma(s/2)\eta(s),
\]
i.e. the prefactor is the gamma ratio
\(\Gamma(1-s/2)/\Gamma(1+\alpha-s/2)\). The renormalized Hadamard transform replaces this prefactor by
\((-s/2)^{-\alpha}=e^{-\alpha\Log(-s/2)}\), with an explicit branch cut, and the Caputo/RL strip separation of the archived report is replaced by the single half-plane of convergence \(\Re s<0\) plus meromorphic continuation across the cut. In both cases the nonvanishing prefactor cannot remove a zeta zero; the Hadamard version additionally records the exact monodromy jump (0.10) and the cutoff boundary terms (2.7)--(2.8).

---

## 5. Renormalized Hadamard derivative

### Definition 5.1 (finite-part Hadamard derivative of order \(0<\alpha<1\))

For \(0<\alpha<1\), set

\[
(\mathcal D_\alpha^{H,R}\varphi)(t)
 :=t\frac{d}{dt}\mathcal R_{1-\alpha}^\varphi(t),
\tag{5.1}
\]
\[
(\mathcal D_\alpha^{H,R}\psi)(t)
 :=t\frac{d}{dt}\mathcal R_{1-\alpha}^\psi(t).
\tag{5.2}
\]

This is the renormalized analogue of the classical left-sided Hadamard derivative
\((t\frac d{dt})I_{0+}^{1-\alpha;H}\).

### Theorem 5.2 (Mellin symbol and zero sets)

For every \(0<\alpha<1\),

\[
\boxed{\ 
\mathscr M[\mathcal D_\alpha^{H,R}\varphi](s)
 =\left(-\frac s2\right)^{\alpha}\Lambda_\eta(s),
\ }
\tag{5.3}
\]
\[
\boxed{\ 
\mathscr M[\mathcal D_\alpha^{H,R}\psi](s)
 =\left(-\frac s2\right)^{\alpha}\Lambda(s),
\ }
\tag{5.4}
\]
for \(\Re s<0\), with unique analytic continuation to \(\Omega\). In particular, for every \(0<\alpha<1\) the zero set of either continued function in \(0<\Re s<1\), away from the cut, is exactly the set of nontrivial zeros of \(\zeta\).

The boundary values on \(0<x<1\) satisfy
\[
(\mathcal D_\alpha^{H,R}\varphi)(x\pm i0)
 =\left(\frac x2\right)^{\alpha}e^{\mp i\pi\alpha}\Lambda_\eta(x),
\qquad
(\mathcal D_\alpha^{H,R}\psi)(x\pm i0)
 =\left(\frac x2\right)^{\alpha}e^{\mp i\pi\alpha}\Lambda(x),
\tag{5.5}
\]
so the jump has the opposite sign in the exponent compared with (0.10); it is nonzero whenever \(\sin(\pi\alpha)\ne0\).

**Proof.** Let \(g=\mathcal R_{1-\alpha}^\varphi\). By (3.6) at \(\beta=1-\alpha\), \(g(t)\) grows like \((\log t)^{1-\alpha}\), while \(g\) is flat at \(t=0\). For \(\Re s<0\), integration by parts in \(t\) gives, with boundary terms vanishing,
\[
\mathcal M(tg')(z)
 =\int_0^\infty t^{z-1}tg'(t)\,dt
 =\int_0^\infty t^z g'(t)\,dt
 =-z\int_0^\infty t^{z-1}g(t)\,dt
 =-z\mathcal M g(z).
\]
Put \(z=s/2\). By (3.8) with \(\beta=1-\alpha\),
\[
\mathcal M g(z)=(-z)^{-(1-\alpha)}\Lambda_\eta(2z).
\]
Therefore
\[
\mathcal M(tg')(z)
 =-z(-z)^{-(1-\alpha)}\Lambda_\eta(2z)
 =(-z)^{1-(1-\alpha)}\Lambda_\eta(2z)
 =(-z)^\alpha\Lambda_\eta(2z),
\]
because \(-z=(-z)\). Replacing \(z=s/2\) yields (5.3). The same argument with (3.9) gives (5.4). Boundary values follow by multiplying the critical-strip boundary values of \(\Lambda_\eta,\Lambda\) by the branch value of \((-s/2)^\alpha\): for \(s=x+i0\), \(\arg(-s/2)=-\pi\), giving \((x/2)^\alpha e^{-i\pi\alpha}\), and for \(s=x-i0\) the conjugate phase. Zeros are unchanged because \((-s/2)^\alpha\) is holomorphic and nonzero in \(0<\Re s<1\). \(\square\)

---

## 6. Deterministic numerical corroboration

The companion script `verify.py` performs deterministic numerical checks (mpmath/scipy quadrature, fixed sample points, fixed tolerances) of:

1. the classical theta/modular identities and the bounds (1.8)--(1.10);
2. the finite-cutoff Mellin identity (2.2) for both kernels and several \(\alpha,\varepsilon\);
3. the cutoff boundary-term formulas (2.7)--(2.8) against direct quadrature in \(\Re s<0\);
4. the renormalized Mellin identities (3.8)--(3.9) against direct double-integral quadrature;
5. convergence of the finite-part limits (3.2)--(3.3) and the asymptotic laws (3.6)--(3.7);
6. the time-domain counterterm Mellin identities (3.10)--(3.11);
7. the monodromy boundary formulas (0.10) and the residue/asymptotic constants in (0.11);
8. the derivative symbols (5.3)--(5.4) at sample points, and evaluation at the first nontrivial zero computed by `mp.zetazero(1)`.

The output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`. These numerical checks corroborate, but are not part of, the proofs above.

---

## 7. What remains open and limitations

1. **RH remains open.** Theorem 4.2 and Corollary 4.4 give exact zero-set reformulations. They do not produce a sign, positivity, or zero-free region, and they do not prove RH.

2. **Only two theta kernels and the standard theta modular identities are treated.** The renormalization constants (3.2)--(3.3) are forced by the explicit endpoint asymptotics of \(\varphi,\psi\). For a general function with a more complicated asymptotic expansion at \(0\), analogous finite parts would require subtracting all nonintegrable Hadamard-tail terms; this report does not attempt a general algorithmic classification.

3. **The Hadamard derivative is defined through the renormalized integral of order \(1-\alpha\).** Higher-order or variable-order Hadamard derivatives, and the interaction with Caputo-type derivatives in the Hadamard sense, are not classified here. The archived report's open point about arbitrary nonlinear or variable-order combinations of theta-kernel fractional observables also remains open in general; this report settles the cutoff/renormalized Hadamard branch of that open point.

4. **The monodromy jump is a boundary term, not extra arithmetic data.** It is explicit and depends only on \(\alpha\), \(\Lambda_\eta(x)\) or \(\Lambda(x)\), and the chosen branch; it does not encode zeros beyond the already present eta/zeta factor.

5. **No literature-priority claim is made.** The classical Hadamard fractional integral/derivative and the functional equation for \(\Lambda\) are standard; the new material is the finite-part construction for the two theta kernels, the exact cutoff boundary terms, the critical-strip monodromy calculation, and the derivative extension.

---

## 8. Bottom line

The ordinary global Hadamard integral fails for the theta kernels because of their endpoint asymptotics, as recorded in the archived Part II report. Truncating at \(\varepsilon>0\) produces exact Mellin identities in \(\Re s<0\) with explicit boundary terms: one term \(-\varepsilon^{s/2}/s\) for \(\varphi\) and two terms
\(-\varepsilon^{(s-1)/2}/(s-1)+\varepsilon^{s/2}/s\) for \(\psi\). Subtracting from the time-domain integral the canonical finite-part counterterms (3.2)--(3.3) cancels these boundary terms exactly at the Mellin level and yields the renormalized transforms
\[
\mathscr M[\mathcal R_\alpha^\varphi](s)
 =(-s/2)^{-\alpha}\Lambda_\eta(s),\qquad
\mathscr M[\mathcal R_\alpha^\psi](s)
 =(-s/2)^{-\alpha}\Lambda(s)
\quad(\Re s<0).
\]
Their analytic continuations to the slit critical strip have explicit branch jumps across the positive real axis and exact singular coefficients at \(s=0\); their zero sets are precisely the nontrivial zeta zeros (with multiplicity), and the Hadamard derivative family gives the symbols \((-s/2)^\alpha\Lambda_\eta(s)\) and \((-s/2)^\alpha\Lambda(s)\). This closes the cutoff-dependent/renormalized Hadamard-calculus edge of Part II without asserting any proof of RH.
