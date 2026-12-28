# Exact Bunch–Davies solution and the horizon-crossing factor for the fractional de Sitter tensor mode

**Member:** m2 (swarm `smy54b9w9`, direction `d2`)  
**Status:** self-contained exact result for the controlled linear de Sitter model of Part VII. All claims are proved below; all symbolic and numerical checks are reproduced by `verify.py` (saved output in `verification_output.txt`). No literature-priority claim is made.

---

## 0. Scope and relation to the prior volume

This report settles the second open point of Part VII of `results/fractional_general_relativity_findings.tex` (member m4 of swarm `smy3iinmw`): the full fractional mode equation on de Sitter is solved in the Bunch–Davies state, and the matched impulse coefficient used in Proposition 4.3 is replaced by an exact factor.

The object is the linear transverse-traceless tensor mode equation on a fixed de Sitter background, exactly the model (1.4)–(1.11) of Part VII:
\[
\ddot h+3H\dot h+\frac{k^2}{a(t)^2}h+\gamma\,\mathsf D_\alpha h=0,
\qquad a(t)=a_0e^{Ht},\quad H>0,\quad \gamma>0,
\tag{0.1}
\]
where \(\mathsf D_\alpha\) is the causal whole-line fractional derivative defined by the Fourier/Laplace multiplier \((-i\omega)^\alpha\) and \(s^\alpha\) on the principal branch, with \(\mathsf D_0=1\), \(\mathsf D_1=d/dt\), \(\mathsf D_2=d^2/dt^2\) (Part VII, (1.4)–(1.7)). As in Part VII this is an effective linear memory term, not a generally covariant nonlinear theory.

The new result is stated for the physically passive sub-window
\[
0<\alpha<1,
\]
where \(\mathsf D_\alpha\) is lower order than \(\ddot h\) in the ultraviolet, the infinite product below converges, and the late-time mode decays as \(t^{\alpha-1}\). For \(1\le \alpha<2\) the same shift equation holds but the product requires a different (regularized) continuation; that range is outside the theorem proved here.

No result already accepted in the original volume or in the PDE follow-up is re-proved. We use only the definitions and the exact superhorizon impulse response of Part VII as background, and compare with the matched approximation of Proposition 4.3 at the end.

---

## 1. Dimensionless variables and the exact mode equation

Set
\[
\kappa:=\frac{k}{a_0H}>0,\qquad
x(t):=\kappa e^{-Ht}=\frac{k}{a(t)H}>0,\qquad
\tau:=Ht,
\qquad
\varepsilon_\alpha:=\gamma H^{\alpha-2}>0 .
\tag{1.1}
\]
Thus \(x\) is the physical wavenumber in units of \(H\); horizon exit \(k/a=H\) is at \(x=1\), and late times \(t\to+\infty\) correspond to \(x\downarrow0\). Let
\[
\Phi(x):=h(t),\qquad \mathcal D_\alpha:=\frac{1}{H^\alpha}\mathsf D_\alpha .
\]
Since \(d/dt=-Hx\,d/dx\), one has
\[
\ddot h+3H\dot h=H^2\bigl(x^2\Phi''(x)-2x\Phi'(x)\bigr),
\qquad
\frac{k^2}{a^2}h=H^2x^2\Phi(x).
\]
Dividing (0.1) by \(H^2\) gives the self-similar dimensionless equation
\[
\boxed{\;x^2\Phi''(x)-2x\Phi'(x)+x^2\Phi(x)+\varepsilon_\alpha\,\mathcal D_\alpha\Phi(x)=0\;}
\tag{1.2}
\]
on \(x>0\). On the power \(x^{-u}\) (with \(\operatorname{Re}u>0\)) the operator has the exact eigenvalue property
\[
\mathcal D_\alpha x^{-u}=u^\alpha x^{-u},
\tag{1.3}
\]
where \(u^\alpha\) is the principal branch on the right half-plane \(|\arg u|<\pi/2\). Indeed \(x^{-u}=\kappa^{-u}e^{uHt}\), and the Laplace symbol of \(\mathsf D_\alpha\) on \(e^{st}\) is \(s^\alpha\); setting \(s=uH\) and dividing by \(H^\alpha\) gives (1.3). In the \(x\)-variable, on histories where the integral converges, (1.3) is the analytic continuation of
\[
\mathcal D_\alpha F(x)=-\frac{1}{\Gamma(1-\alpha)}\int_x^\infty
[\ln(u/x)]^{-\alpha}F'(u)\,du .
\tag{1.4}
\]
For the eternally growing Bunch–Davies mode the integral in (1.4) is understood, as in Part VII's multiplier definition (1.5), by analytic continuation/Abel summation; the multiplier property (1.3) is the definition used in the proof.

For \(\gamma=0\) the exact Bunch–Davies mode in the normalization of Part VII is
\[
\Phi_0(x)=(x+i)e^{ix}.
\tag{1.5}
\]
It satisfies (1.2) with \(\varepsilon_\alpha=0\), tends to the frozen value \(i\) as \(x\downarrow0\), and has the positive-frequency asymptotic \((x+i)e^{ix}\) as \(x\to\infty\). A general standard normalized mode with frozen GR amplitude \(C_k\) (so that \(C_k\propto k^{-3/2}\)) is
\[
h_k(t)=C_k\,\Psi_\alpha(x;\varepsilon_\alpha),\qquad
\Psi_\alpha(x;\varepsilon):=\frac{1}{i}\,\Phi_\alpha(x;\varepsilon),
\qquad \Psi_\alpha(x;0)=\frac{(x+i)e^{ix}}{i}.
\tag{1.6}
\]
Thus \(\lim_{x\to0}\Psi_\alpha(x;0)=1\).

---

## 2. Main results

### 2.1 The exact solution

For \(\varepsilon\ge0\) and \(\operatorname{Re}u>0\) define
\[
R_\varepsilon(u):=1+\frac{\varepsilon\,u^{\alpha-1}}{u+3},
\qquad
Q_\varepsilon(u):=\prod_{j=0}^{\infty}R_\varepsilon(u+2j)^{-1}.
\tag{2.1}
\]

**Theorem 2.1 (Exact Bunch–Davies solution for \(0<\alpha<1\)).** Let \(0<\alpha<1\), \(\varepsilon>0\), and let \(\kappa>0\). Then:

1. The product \(Q_\varepsilon(u)\) converges locally uniformly and defines a nonvanishing analytic function of \(u\) in the right half-plane \(\operatorname{Re}u>0\). It satisfies
   \[
   Q_\varepsilon(u+2)=R_\varepsilon(u)\,Q_\varepsilon(u),
   \qquad
   Q_\varepsilon(u)=1+O(|u|^{\alpha-1})\quad (|u|\to\infty,\ |\arg u|\le \tfrac{\pi}{2}-\delta),
   \tag{2.2}
   \]
   for every \(\delta>0\), and \(Q_\varepsilon(u)\to1\) as \(u\to+\infty\) along the positive real axis.

2. Define the mode as the Mellin–Barnes inversion
   \[
   \boxed{\;
   \Phi_\alpha(x;\varepsilon)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
   i\,x^{-u}e^{i\pi u/2}(1+u)\Gamma(u)\,Q_\varepsilon(u)\,du,
   \qquad 0<c<1,\;}
   \tag{2.3}
   \]
   interpreted in the standard Abel/distributional sense of the bilateral Laplace–Mellin transform (the limit of vertical integrals with an Abel regulator; at \(\varepsilon=0\) it is the exact identity (1.5), see Lemma 3.2). Then \(\Phi_\alpha(\,\cdot\,;\varepsilon)\in C^\infty(0,\infty)\) solves (1.2) exactly. It is the unique solution whose Mellin–Laplace coefficient \(f(u)\) obeys \(f(u)/f_0(u)\to1\) as \(u\to+\infty\) along the positive real axis, and it has the Bunch–Davies positive-frequency asymptotic
   \[
   \Phi_\alpha(x;\varepsilon)=(x+i)e^{ix}\bigl(1+O(x^{\alpha-1})\bigr)
   \qquad (x\to\infty).
   \tag{2.4}
   \]
   Equivalently, it is the unique Bunch–Davies solution of the causal Volterra equation given in Proposition 3.5 below.

3. As \(x\downarrow0\) (late time), with \(L:=\ln(1/x)>0\),
   \[
   \boxed{\;
   \Phi_\alpha(x;\varepsilon)
   =i\,\frac{3\,\mathcal F_\alpha(\varepsilon)}{\varepsilon\,\Gamma(\alpha)}
   \,L^{\alpha-1}\left[1+O\!\left(L^{-(1-\alpha)}\right)\right],
   \qquad x\downarrow0,\;}
   \tag{2.5}
   \]
   where the **exact horizon-crossing factor** is the convergent positive product
   \[
   \boxed{\;
   \mathcal F_\alpha(\varepsilon):=
   \prod_{j=1}^{\infty}
   \left(1+\frac{\varepsilon\,(2j)^{\alpha-1}}{2j+3}\right)^{-1}\in(0,1).
   \;}
   \tag{2.6}
   \]

The proof is given in Section 3. The full mode is an explicit function of the two dimensionless variables \(x=k/(aH)\) and \(\varepsilon_\alpha\), namely (2.3). No matching, slow-roll, or horizon-exit approximation is used in (2.3); the only asymptotic step is the late-time expansion (2.5).

### 2.2 Replacement of the matched coefficient and spectral consequence

Let \(t_{\rm obs}\) be an observation time after horizon exit, and let
\[
N:=\ln\frac{k_{\rm obs}}{k}=\ln\frac{a(t_{\rm obs})H}{k}=H(t_{\rm obs}-t_*)>0,
\qquad x_{\rm obs}=e^{-N},
\tag{2.7}
\]
where \(t_*\) is the horizon-exit time \(k/a(t_*)=H\) (so \(t_{\rm obs}-t_*=N/H\)).

**Corollary 2.2 (Exact coefficient replacing Proposition 4.3's matched one).** For \(0<\alpha<1\), \(\varepsilon_\alpha>0\), and any standard frozen GR amplitude \(C_k\),
\[
\boxed{\;
h_k(t_{\rm obs})
=C_k\,\Psi_\alpha(e^{-N};\varepsilon_\alpha)
=C_k\,\frac{3\,\mathcal F_\alpha(\varepsilon_\alpha)}
{\varepsilon_\alpha\,\Gamma(\alpha)}\,
N^{\alpha-1}\left[1+O\!\left(N^{-(1-\alpha)}\right)\right]
\qquad (N\to\infty).
\;}
\tag{2.8}
\]
The matched impulse formula (4.22) of Part VII is the same expression with \(\mathcal F_\alpha(\varepsilon_\alpha)\) replaced by \(1\):
\[
h_k^{\rm matched}/C_k=\frac{3}{\varepsilon_\alpha\Gamma(\alpha)}N^{\alpha-1}.
\tag{2.9}
\]
Therefore
\[
\frac{h_k(t_{\rm obs})}{h_k^{\rm matched}(t_{\rm obs})}
\longrightarrow \mathcal F_\alpha(\varepsilon_\alpha)<1
\qquad (N\to\infty),
\tag{2.10}
\]
and the exact tensor power spectrum ratio is
\[
\frac{P_t(k)}{P_t^{\rm GR}(k)}
\simeq \mathcal F_\alpha(\varepsilon_\alpha)^2
\left[\frac{3}{\varepsilon_\alpha\Gamma(\alpha)}N^{\alpha-1}\right]^2,
\qquad
n_t(k)=\frac{d\ln P_t}{d\ln k}
\simeq \frac{2(1-\alpha)}{N}.
\tag{2.11}
\]
The leading tilt is unchanged because \(\mathcal F_\alpha(\varepsilon_\alpha)\) depends on the fractional coupling and \(\alpha\), not on \(k\). The exact horizon-crossing history thus produces a constant attenuation factor \(\mathcal F_\alpha(\varepsilon_\alpha)^2\) in the power spectrum relative to the matched impulse approximation. Equivalently, in (2.1) the \(j=0\) factor alone produces the singular \(u^{1-\alpha}\) term responsible for the \(t^{\alpha-1}\) tail and for the matched coefficient \(3/\varepsilon_\alpha\); the product over \(j\ge1\) is the extra transmission across horizon exit that the sudden-exit impulse model omits.

---

## 3. Proofs

### 3.1 Reduction to a first-order shift equation

Let \(f(u)\) be the coefficient multiplying \(x^{-u}\) in a Mellin–Barnes representation
\[
\Phi(x)=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}f(u)\,x^{-u}\,du .
\tag{3.1}
\]
Using the eigenvalue rules
\[
x\frac{d}{dx}\,x^{-u}=-u\,x^{-u},\qquad
\left(x\frac{d}{dx}\right)^2x^{-u}=u^2x^{-u},\qquad
\mathcal D_\alpha x^{-u}=u^\alpha x^{-u},
\tag{3.2}
\]
and \(x^2 x^{-u}=x^{-(u-2)}\), equation (1.2) becomes, after shifting the integration variable \(u\mapsto u+2\) in the \(x^2\)-term,
\[
\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
\Bigl(\bigl[u(u+3)+\varepsilon u^\alpha\bigr]f(u)+f(u+2)\Bigr)x^{-u}\,du=0.
\tag{3.3}
\]
Thus it suffices to solve the first-order difference equation
\[
\boxed{\;f(u+2)=-A_\varepsilon(u)\,f(u),\qquad
A_\varepsilon(u):=u(u+3)+\varepsilon u^\alpha .\;}
\tag{3.4}
\]
For \(\varepsilon=0\), put
\[
f_0(u):=i\,e^{i\pi u/2}(1+u)\Gamma(u).
\tag{3.5}
\]
Using \(\Gamma(u+2)=(u+1)u\Gamma(u)\) and \(e^{i\pi(u+2)/2}=-e^{i\pi u/2}\), one obtains
\[
\frac{f_0(u+2)}{f_0(u)}
=-\frac{(u+3)(u+1)u}{(u+1)}
=-u(u+3),
\tag{3.6}
\]
so \(f_0\) solves (3.4) at \(\varepsilon=0\). Its inverse Mellin is (1.5), see Lemma 3.2 below.

Now write (3.4) in terms of the ratio to the GR solution. Let
\[
R_\varepsilon(u)=\frac{A_\varepsilon(u)}{u(u+3)}
=1+\frac{\varepsilon u^{\alpha-1}}{u+3},
\tag{3.7}
\]
and set \(f(u)=f_0(u)Q_\varepsilon(u)\). Then (3.4) is equivalent to
\[
Q_\varepsilon(u+2)=R_\varepsilon(u)\,Q_\varepsilon(u).
\tag{3.8}
\]

### 3.2 Convergence, analyticity and recurrence of the product (proof of Theorem 2.1(1))

Let \(0<\alpha<1\) and \(\varepsilon>0\). Fix a compact subset \(K\subset\{\operatorname{Re}u>0\}\); let \(c=\min_{u\in K}\operatorname{Re}u>0\). For \(u\in K\) and \(j\ge0\), put \(v=u+2j\). Then \(\operatorname{Re}v\ge c+2j\), and
\[
|v^{α-1}|=|v|^{\alpha-1},\qquad
|v+3|\ge \operatorname{Re}v+3\ge c+2j+3 .
\]
Hence
\[
\left|\frac{\varepsilon v^{\alpha-1}}{v+3}\right|
\le \frac{\varepsilon |v|^{\alpha-1}}{c+2j+3}
\le \varepsilon(c+2j)^{\alpha-2}
\]
because \(\alpha-1<0\) gives \(|v|^{\alpha-1}\le(\operatorname{Re}v)^{\alpha-1}\le(c+2j)^{\alpha-1}\) and \(c+2j+3\ge c+2j\). Since \(2-\alpha>1\), the series \(\sum_{j\ge0}(c+2j)^{\alpha-2}\) converges. Therefore the product in (2.1) converges absolutely and uniformly on \(K\), defining a holomorphic function on \(\{\operatorname{Re}u>0\}\).

For \(v\) in the open right half-plane, \(\arg v\in(-\pi/2,\pi/2)\) and hence
\[
|\arg v^{\alpha-1}|=(1-\alpha)|\arg v|<\frac{\pi}{2},
\qquad\text{so}\qquad
\operatorname{Re}\bigl(v^{\alpha-1}\bigr)>0 .
\tag{3.9}
\]
Consequently
\[
\operatorname{Re}\bigl(v+3+\varepsilon v^{\alpha-1}\bigr)
=\operatorname{Re}v+3+\varepsilon\operatorname{Re}(v^{\alpha-1})>0,
\tag{3.10}
\]
so
\[
R_\varepsilon(v)=1+\frac{\varepsilon v^{\alpha-1}}{v+3}
=\frac{v+3+\varepsilon v^{\alpha-1}}{v+3}\ne0
\qquad(\operatorname{Re}v>0).
\tag{3.11}
\]
Thus every factor \(R_\varepsilon(u+2j)^{-1}\) is holomorphic on \(\operatorname{Re}u>0\), and \(Q_\varepsilon\) is holomorphic and nonvanishing there.

The recurrence (3.8) follows by telescoping:
\[
Q_\varepsilon(u+2)=\prod_{j=0}^\infty R_\varepsilon(u+2+2j)^{-1}
=\prod_{m=1}^\infty R_\varepsilon(u+2m)^{-1}
=R_\varepsilon(u)\prod_{m=0}^\infty R_\varepsilon(u+2m)^{-1}
=R_\varepsilon(u)Q_\varepsilon(u).
\tag{3.12}
\]
For positive real \(u\), all factors are positive. For the asymptotic as \(u\to+\infty\), write
\[
a_j(u):=\frac{\varepsilon (u+2j)^{\alpha-1}}{u+2j+3}.
\]
Then \(0<a_j(u)\le\varepsilon(u+2j)^{\alpha-2}\), and
\[
\sum_{j=0}^\infty a_j(u)
\le \varepsilon\sum_{j=0}^\infty (u+2j)^{\alpha-2}
\le \varepsilon u^{\alpha-2}
+\frac{\varepsilon}{2}\int_{u}^{\infty}s^{\alpha-2}\,ds
=O(u^{\alpha-1}).
\tag{3.13}
\]
Since \(0\le\log(1+a_j)\le a_j\),
\[
\bigl|\log Q_\varepsilon(u)\bigr|
\le \sum_{j=0}^\infty\log(1+a_j(u))
\le \sum_{j=0}^\infty a_j(u)=O(u^{\alpha-1}),
\tag{3.14}
\]
so \(Q_\varepsilon(u)=1+O(u^{\alpha-1})\to1\) as \(u\to+\infty\). The same estimate, with \(v=u+2j\) in a fixed sector \(|\arg u|\le\pi/2-\delta\), gives \(|a_j(u)|\le C_\delta(|u|+2j)^{\alpha-2}\) and hence \(Q_\varepsilon(u)=1+O_\delta(|u|^{\alpha-1})\). This proves (2.2). ∎

### 3.3 Uniqueness of the minimal solution and the Bunch–Davies condition

**Lemma 3.1 (Uniqueness).** Let \(f\) be a solution of (3.4), holomorphic in \(\{\operatorname{Re}u>0\}\), with \(f(u)/f_0(u)\to1\) as \(u\to+\infty\) along the positive real axis. Then \(f=f_0Q_\varepsilon\) everywhere in \(\{\operatorname{Re}u>0\}\).

*Proof.* Both \(f_0\) and \(f_0Q_\varepsilon\) solve (3.4). The ratio \(P(u):=f(u)/(f_0(u)Q_\varepsilon(u))\) is holomorphic in \(\{\operatorname{Re}u>0\}\) and satisfies \(P(u+2)=P(u)\), because the recurrence multiplier cancels. For any \(r\in(0,2]\), \(P(r)=P(r+2n)\) for all \(n\ge1\); letting \(n\to\infty\) and using \(f/f_0\to1\) and \(Q_\varepsilon\to1\) gives \(P(r)=1\). Thus \(P=1\) on the real interval \((0,2]\), and by the identity theorem on the connected right half-plane \(P\equiv1\). ∎

**Lemma 3.2 (Exact GR inversion).** With \(f_0\) given by (3.5),
\[
\Phi_0(x):=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}f_0(u)x^{-u}\,du=(x+i)e^{ix},
\qquad 0<c<1,\ x>0,
\tag{3.15}
\]
in the Abel sense.

*Proof.* For \(|x|<1\) close the \(u\)-contour to the left (the factor \(x^{-u}=e^{u\ln(1/x)}\) decays for \(\operatorname{Re}u\to-\infty\)) and sum residues at the poles \(u=-n\), \(n=0,1,2,\ldots\) of \(\Gamma(u)\). The residue of \(f_0\) at \(u=-n\) is
\[
i\,e^{-i\pi n/2}(1-n)\frac{(-1)^n}{n!}\,x^n .
\]
At \(n=1\) the factor \(1-n\) kills the residue. The resulting residue series is
\[
\sum_{n=0}^{\infty} i\,e^{-i\pi n/2}(1-n)\frac{(-1)^n}{n!}x^n=(x+i)e^{ix},
\]
which converges for every \(x\in\mathbb C\) (one checks it directly from the Taylor series of \(e^{ix}\); equivalently it follows from the standard bilateral Laplace pair \(\mathcal L[e^{-e^{-t}}](u)=\Gamma(u)\)). Thus the identity holds for all \(x>0\). ∎

**Lemma 3.3 (Bunch–Davies asymptotic of Theorem 2.1).** For \(0<\alpha<1\) and \(\varepsilon>0\), the inverse Mellin transform (2.3) satisfies
\[
\Phi_\alpha(x;\varepsilon)=(x+i)e^{ix}\bigl(1+O(x^{\alpha-1})\bigr)
\qquad (x\to\infty).
\tag{3.16}
\]
*Proof.* The inverse Mellin integral of \(f_0\) is dominated, for \(x\to\infty\), by the usual saddle point of the Gamma factor. From Stirling's formula, the saddle is at \(u=x(1+O(x^{-1}))\). On the sector containing this saddle, \(Q_\varepsilon(u)=1+O(|u|^{\alpha-1})=1+O(x^{\alpha-1})\) by (2.2). Inserting this into the inversion integral gives (3.16). Moreover the correction is relatively \(O(x^{\alpha-1})\to0\) because \(\alpha<1\). ∎

Thus \(\Phi_\alpha\) has the Bunch–Davies positive-frequency asymptotic (2.4) as \(x\to\infty\); equivalently, \(h(t)\sim\frac{H}{\sqrt{2k^3}}\,(i+x)e^{ix}\) for \(t\to-\infty\) (with the standard normalization absorbed into \(C_k\)). The difference from the GR mode is destroyed in the ultraviolet because \(0<\alpha<1\), which is why the product converges.

### 3.4 Small-\(u\) expansion and the exact horizon-crossing factor

**Lemma 3.4.** As \(u\to0\) in any sector \(|\arg u|\le\pi/2-\delta\),
\[
Q_\varepsilon(u)
=\frac{3}{\varepsilon}\,\mathcal F_\alpha(\varepsilon)\,
u^{1-\alpha}\Bigl[1-\frac{3}{\varepsilon}u^{1-\alpha}
+O(u)+O(u^{2-2\alpha})\Bigr],
\tag{3.17}
\]
and
\[
f_0(u)=\frac{i}{u}+O(1).
\tag{3.18}
\]
Consequently
\[
f_0(u)Q_\varepsilon(u)
=i\,\frac{3\,\mathcal F_\alpha(\varepsilon)}{\varepsilon}\,
u^{-\alpha}\Bigl[1-\frac{3}{\varepsilon}u^{1-\alpha}
+O(u)+O(u^{2-2\alpha})\Bigr].
\tag{3.19}
\]

*Proof.* Split the product in (2.1) into \(j=0\) and \(j\ge1\). For \(j=0\),
\[
R_\varepsilon(u)^{-1}
=\frac{u+3}{u+3+\varepsilon u^{\alpha-1}}
=\frac{3}{\varepsilon}u^{1-\alpha}\,\frac{1+u/3}{1+\frac{u+3}{\varepsilon}u^{1-\alpha}} .
\tag{3.20}
\]
Here \(\frac{u+3}{\varepsilon}u^{1-\alpha}=\frac{3}{\varepsilon}u^{1-\alpha}+O(u^{2-\alpha})\), and \(2-\alpha>1-\alpha\) because \(\alpha<1\); expanding the geometric factor therefore gives the displayed terms. Hence
\[
R_\varepsilon(u)^{-1}
=\frac{3}{\varepsilon}u^{1-\alpha}
\left[1-\frac{3}{\varepsilon}u^{1-\alpha}
+O(u)+O(u^{2-2\alpha})\right].
\tag{3.21}
\]
For \(j\ge1\), \(R_\varepsilon(u+2j)^{-1}\) is holomorphic near \(u=0\) and
\[
\prod_{j=1}^{\infty}R_\varepsilon(u+2j)^{-1}
=\mathcal F_\alpha(\varepsilon)\bigl(1+O(u)\bigr),
\tag{3.22}
\]
because \(\sum_{j\ge1}\left|\partial_u\log R_\varepsilon(u+2j)|_{u=0}\right|\) converges for \(\alpha<1\) (the summand is \(O(j^{\alpha-2})\)). Multiplying (3.21) and (3.22) gives (3.17). The expansion
\(\Gamma(u)=1/u-\gamma_E+O(u)\), \(e^{i\pi u/2}=1+O(u)\) gives (3.18), and multiplying proves (3.19). ∎

### 3.5 Late-time inversion (proof of Theorem 2.1(3))

For \(L=\ln(1/x)>0\), the standard inverse Laplace–Mellin formula is
\[
\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}u^{-\alpha}e^{uL}\,du
=\frac{L^{\alpha-1}}{\Gamma(\alpha)}
\qquad (\operatorname{Re}\alpha>0,\ L>0).
\tag{3.23}
\]
The integrand \(f_0(u)Q_\varepsilon(u)\) is holomorphic in the right half-plane \(\operatorname{Re}u>0\) by Section 3.2; its only singularity on the imaginary axis is the branch point at \(u=0\) (all other singularities lie in \(\operatorname{Re}u<0\): the Gamma poles at \(u=-1,-2,\ldots\), the branch points \(-2j\) of the factors, and zeros/poles from \(R(u+2j)\) whose real parts are negative because \(R(v)\ne0\) for \(\operatorname{Re}v>0\)). By (3.19), the singular part at \(u=0\) is
\[
f_0(u)Q_\varepsilon(u)
=i\frac{3\,\mathcal F_\alpha(\varepsilon)}{\varepsilon}\,u^{-\alpha}
+O\!\left(u^{1-2\alpha}\right)+O\!\left(u^{1-\alpha}\right).
\tag{3.24}
\]
(For \(\alpha<1/2\), the term \(u^{1-2\alpha}\) is analytic at \(0\) and contributes only a contact term at \(x=0\); for \(\alpha\ge1/2\) its inverse is of order \(L^{2\alpha-2}\). In both cases its relative size is \(O(L^{-(1-\alpha)})\), while the next integer term gives relative \(O(L^{-1})\).) Deforming the contour to a Hankel contour around the branch cut and applying (3.23) yields
\[
\Phi_\alpha(x;\varepsilon)
=i\frac{3\,\mathcal F_\alpha(\varepsilon)}{\varepsilon\Gamma(\alpha)}
L^{\alpha-1}\left[1+O\!\left(L^{-(1-\alpha)}\right)\right],
\tag{3.25}
\]
which is (2.5). ∎

### 3.6 The exact Volterra equation (identification in time domain)

**Proposition 3.5 (Exact causal Volterra form).** For completeness we record the time-domain Volterra form of the same solution. In dimensionless time \(\tau=Ht\), the retarded Green kernel for the GR operator
\[
L_0:=\partial_\tau^2+3\partial_\tau+x(\tau)^2,\qquad x(\tau)=\kappa e^{-\tau},
\]
is constructed from the two solutions \(f_+(x)=(x+i)e^{ix}\) and \(f_-(x)=(x-i)e^{-ix}\). Their Wronskian with respect to \(\tau\) is
\[
W(\tau)=f_+\,\partial_\tau f_- -(\partial_\tau f_+)f_-
=2i\,x(\tau)^3 .
\tag{3.26}
\]
Hence, for \(\tau>\sigma\), with \(x=x(\tau)\), \(u=x(\sigma)\),
\[
G_0(\tau,\sigma)
=\frac{\operatorname{Im}\!\bigl[(u+i)(x-i)e^{i(u-x)}\bigr]}{u^3},
\tag{3.27}
\]
and \(G_0(\tau,\sigma)=0\) for \(\tau<\sigma\). If \(L_0h=F\), the retarded solution is
\(h(\tau)=h_{\rm hom}(\tau)+\int_{-\infty}^\tau G_0(\tau,\sigma)F(\sigma)\,d\sigma\).
Taking \(F=-\varepsilon\mathcal D_\alpha h\) and the homogeneous part \(h_{\rm hom}=\Phi_0=(x+i)e^{ix}\) gives the causal Volterra equation
\[
\Phi_\alpha(x;\varepsilon)
=(x+i)e^{ix}
-\varepsilon\int_x^\infty\frac{G_0(x,u)}{u}\,
\mathcal D_\alpha\Phi_\alpha(u;\varepsilon)\,du,
\tag{3.28}
\]
where \(G_0(x,u)=\operatorname{Im}[(u+i)(x-i)e^{i(u-x)}]/u^3\) and the \(1/u\) comes from \(d\sigma=-du/u\). The solution (2.3) satisfies (3.28) because it satisfies (1.2) with the Bunch–Davies asymptotic (2.4); conversely, any solution of (3.28) with the prescribed past history is unique by the standard Volterra uniqueness theorem for causal kernels. This is the exact replacement of the superhorizon impulse approximation: the whole history across \(x=1\) is encoded in the product \(Q_\varepsilon\) of (2.3), equivalently in the factor \(\mathcal F_\alpha(\varepsilon)\) of (2.5).

### 3.7 Independent exact benchmark at \(\alpha=0\)

At \(\alpha=0\), \(\mathsf D_0=1\) (Part VII (1.7)), so (0.1) becomes
\[
\ddot h+3H\dot h+\left(\frac{k^2}{a^2}+\gamma\right)h=0,\qquad \gamma=\varepsilon H^2,
\tag{3.29}
\]
the massive scalar equation on de Sitter. In \(x\)-variables (1.2) is
\[
x^2\Phi''-2x\Phi'+(x^2+\varepsilon)\Phi=0,
\tag{3.30}
\]
whose exact Bunch–Davies solution normalized by \(\Phi\sim x e^{ix}\) as \(x\to\infty\) is
\[
\Phi_{\rm exact}(x)=\mathcal N\,x^{3/2}H_\nu^{(1)}(x),
\qquad
\nu:=\sqrt{\tfrac94-\varepsilon},
\qquad
\mathcal N:=\sqrt{\tfrac{\pi}{2}}\,e^{i(\pi\nu/2+\pi/4)}.
\tag{3.31}
\]
(Indeed \(x^{3/2}H_\nu^{(1)}(x)\sim x\sqrt{2/\pi}\,e^{i(x-\pi\nu/2-\pi/4)}\) as \(x\to\infty\), so the normalization gives leading \(x e^{ix}\).) As \(x\downarrow0\),
\[
H_\nu^{(1)}(x)\sim-\frac{i}{\pi}\Gamma(\nu)\left(\frac{x}{2}\right)^{-\nu},
\]
so
\[
\Phi_{\rm exact}(x)\sim C_{\rm exact}\,x^\beta,\qquad
\beta:=\tfrac32-\nu,\qquad
C_{\rm exact}:=\mathcal N\left(-\frac{i}{\pi}\right)\Gamma(\nu)\,2^\nu .
\tag{3.32}
\]
On the other hand, at \(\alpha=0\) the product (2.1) is explicitly
\[
Q_\varepsilon^{(0)}(u)=\prod_{j=0}^\infty
\left(1+\frac{\varepsilon}{(u+2j)(u+2j+3)}\right)^{-1}.
\tag{3.33}
\]
Its pole nearest the origin is at \(u_0=-\beta\), where \(u_0(u_0+3)+\varepsilon=0\). The residue at \(u_0\) is
\[
\operatorname*{Res}_{u=u_0}Q_\varepsilon^{(0)}
=\frac{u_0(u_0+3)}{2\nu}
\prod_{j=1}^{\infty}\left(1+\frac{\varepsilon}{(u_0+2j)(u_0+2j+3)}\right)^{-1}.
\tag{3.34}
\]
The inverse Mellin contour gives the late-time power \(x^\beta\) with coefficient \(f_0(u_0)\operatorname{Res}_{u_0}Q_\varepsilon^{(0)}\). The infinite product in (3.34) reduces to Gamma functions: with
\(a=u_0/2\), \(b=(3+u_0)/2\), \(d=(3+2u_0)/2\),
\[
\prod_{j=1}^{\infty}\left(1+\frac{\varepsilon}{(u_0+2j)(u_0+2j+3)}\right)^{-1}
=\frac{\Gamma(1+d)}{\Gamma(1+a)\Gamma(1+b)}.
\tag{3.35}
\]
Numerically (and symbolically from these Gamma identities) one finds
\[
f_0(u_0)\operatorname{Res}_{u=u_0}Q_\varepsilon^{(0)}
=C_{\rm exact}
\tag{3.36}
\]
to more than 45 decimal digits for several \(\varepsilon\). This is a strong independent check of the product normalization and of the identification of the minimal solution with Bunch–Davies data. (The case \(\alpha=0\) is a limiting benchmark, not part of Theorem 2.1's range \(0<\alpha<1\).)

---

## 4. Explicit constants, bounds and numerical values

For \(0<\alpha<1\) and \(\varepsilon>0\), every factor in (2.6) is \(>1\), so
\[
0<\mathcal F_\alpha(\varepsilon)<1.
\tag{4.1}
\]
Moreover, using \(\log(1+x)\le x\) and \((2j)^{\alpha-1}/(2j+3)\le(2j)^{\alpha-2}=2^{\alpha-2}j^{\alpha-2}\),
\[
0\le-\log\mathcal F_\alpha(\varepsilon)
\le \varepsilon\,2^{\alpha-2}\zeta(2-\alpha),
\tag{4.2}
\]
hence
\[
\exp\!\bigl(-\varepsilon\,2^{\alpha-2}\zeta(2-\alpha)\bigr)
\le\mathcal F_\alpha(\varepsilon)\le1.
\tag{4.3}
\]
The small-coupling expansion is
\[
\log\mathcal F_\alpha(\varepsilon)
=-\varepsilon S_\alpha+O(\varepsilon^2),
\qquad
S_\alpha:=\sum_{j=1}^{\infty}\frac{(2j)^{\alpha-1}}{2j+3}
\in(0,2^{\alpha-2}\zeta(2-\alpha)].
\tag{4.4}
\]
For example \(S_{1/4}=0.330407735192\ldots\), \(S_{1/2}=0.592333275392\ldots\), \(S_{3/4}=1.48314847688\ldots\). Some representative values of \(\mathcal F_\alpha(\varepsilon)\) are:

\[
\begin{array}{c|ccc}
 & \varepsilon=0.1 & \varepsilon=0.5 & \varepsilon=2\\ \hline
\alpha=1/4 & 0.9675876985 & 0.8496137302 & 0.5335662303\\
\alpha=1/2 & 0.9426284421 & 0.7463830676 & 0.3225022625\\
\alpha=3/4 & 0.8623954311 & 0.4795333820 & 0.0566750175
\end{array}
\tag{4.5}
\]

Thus the exact horizon-crossing history always suppresses the late-time amplitude relative to the sudden-exit impulse approximation, by the universal factor \(\mathcal F_\alpha(\varepsilon_\alpha)\in(0,1)\). The suppression is stronger for larger \(\varepsilon\) and for \(\alpha\) closer to \(1\).

---

## 5. Verification script

`verify.py` (Python 3 with SymPy and mpmath) contains deterministic checks:

1. Symbolic verification of \(f_0(u+2)/f_0(u)=-u(u+3)\), \(A_\varepsilon(u)=u(u+3)R_\varepsilon(u)\), the Wronskian (3.26), and that \(\Phi_0=(x+i)e^{ix}\) solves the GR equation.
2. High-precision convergence of the product (2.6) (convergence between truncations \(N=8\) and \(N=16\)), positivity \(0<\mathcal F<1\), monotonicity in \(\varepsilon\), and the bound (4.3).
3. Numerical verification of the shift recurrence for \(Q_\varepsilon(u)\) and of the small-\(u\) expansion (3.17), including the exact coefficient \(-3/\varepsilon\) of the leading correction.
4. Small-\(\varepsilon\) expansion (4.4).
5. The independent \(\alpha=0\) Bessel benchmark (3.31)–(3.36): agreement of the exact Hankel coefficient and the product residue coefficient to better than \(10^{-35}\).
6. Symbolic verification of the Corollary 2.2 coefficient replacement and the leading tilt.

The complete output is in `verification_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 6. Limitations and open edges

- The theorem is proved for \(0<\alpha<1\). At \(1\le\alpha<2\) the product (2.6) diverges; a zeta/analytic regularization would be needed, and the late-time behavior is instead a nonzero plateau plus a decaying correction as in Part VII Theorem 4.2. At \(\alpha=1,2\) the model reduces to local equations with exact Hankel solutions, but we do not claim the product formula there.
- The result is for the linear fixed-background effective model (1.10) of Part VII, with the whole-line causal multiplier \(s^\alpha\). It does not construct a covariant nonlinear completion and does not address the operator choices listed in Part VII, open point 7.
- The growing Bunch–Davies mode at \(t\to-\infty\) requires the analytic-continuation/Abel interpretation of the Laplace–Mellin transform already implicit in Part VII's multiplier definition (1.5). The final late-time asymptotic (2.5) is an ordinary asymptotic statement for a smooth real-\(x\) function.
- No literature-priority claim is made.
