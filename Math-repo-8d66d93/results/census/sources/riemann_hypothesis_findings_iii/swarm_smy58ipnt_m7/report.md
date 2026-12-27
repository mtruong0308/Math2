# Second-order zero-count asymptotics: the exact `7/4` constant in the zero heat trace and meromorphic continuation of the radial zero zeta to `Re(s) > -1`

**Member:** m7, swarm `smy58ipnt`
**Status:** self-contained theorem with complete proof, modulo explicitly stated classical inputs.
The Riemann Hypothesis (RH) is open and is neither assumed nor proved here. Every statement below is unconditional. No literature-priority claim is made.

---

## 1. Main theorem

Let
\[
\xi(s):=\frac12 s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s),
\]
let \(\mathcal Z_\xi\) be the multiset of nontrivial zeros \(\rho=\beta+i\gamma\) (counted with multiplicity, \(0<\beta<1\)), and put
\[
H(t):=\sum_{\rho\in\mathcal Z_\xi}e^{-t|\rho|^2}\qquad(t>0),
\qquad
A_{\mathbb C}(s):=\sum_{\rho\in\mathcal Z_\xi}|\rho|^{-s}\qquad(\Re s>1).
\]
Here \(A_{\mathbb C}\) is the analytic radial fractional-moment transform of archived Part III.

**Theorem 1.1 (second-order zero-count consequences).**

1. **Exact constant term of the small-time heat trace.** As \(t\downarrow0\),
   \[
   H(t)=\frac{1}{4\sqrt{\pi t}}
   \left(\log\frac1t-\gamma_E-2\log(4\pi)\right)
   +\frac74
   +O\!\left(\sqrt t\,\log\frac1t\right),
   \tag{1.1}
   \]
   where \(\gamma_E\) is Euler's constant. In particular, after subtracting the explicit singular part from archived Theorem 2.4(2), the remainder has the finite limit \(7/4\):
   \[
   \lim_{t\downarrow0}\left[
   H(t)-\frac{1}{4\sqrt{\pi t}}
   \left(\log\frac1t-\gamma_E-2\log(4\pi)\right)
   \right]=\frac74.
   \tag{1.2}
   \]

2. **Meromorphic continuation of the radial zero zeta.** The function \(A_{\mathbb C}(s)\), initially absolutely convergent for \(\Re s>1\), extends meromorphically to the half-plane
   \[
   \Re s>-1.
   \]
   In this half-plane its only singularity is a double pole at \(s=1\), with
   \[
   A_{\mathbb C}(s)=\frac{1}{\pi(s-1)^2}
   -\frac{\log(2\pi)}{\pi(s-1)}+O(1)
   \qquad(s\to1).
   \tag{1.3}
   \]
   Moreover, its analytic continuation at \(s=0\) is the universal constant
   \[
   A_{\mathbb C}(0)=\frac74.
   \tag{1.4}
   \]

An explicit continuation formula on \(\Re s>-1\), \(s\ne1\), is given in (5.9) below. Part (1) sharpens archived Theorem 2.4(2), where only the error \(O(\log(1/t))\) was proved; part (2) continues beyond the absolute-convergence abscissa \(s=1\), which archived Theorem 2.1(3) left as the endpoint of holomorphy.

---

## 2. Relation to archived work and scope

Archived Part III (`.ultramath/smy3fiw8o/m2/report.md`, reproduced in `results/riemann_hypothesis_findings.tex`) introduced the radial zero moments \(A(\alpha)=\sum_\rho|\rho|^{-\alpha}\), their analytic transform \(A_{\mathbb C}(s)=\sum_\rho|\rho|^{-s}\), the heat trace \(H(t)=\sum_\rho e^{-t|\rho|^2}\), and proved:

* \(A_{\mathbb C}(s)\) is holomorphic in \(\Re s>1\) and has absolute-convergence abscissa \(1\) (archived Theorem 2.1);
* \(A(\alpha)=\pi^{-1}(\alpha-1)^{-2}-\log(2\pi)\pi^{-1}(\alpha-1)^{-1}+O(1)\) as \(\alpha\downarrow1\) (archived Corollary 2.2);
* the Mellin identity \(A(\alpha)=\Gamma(\alpha/2)^{-1}\int_0^\infty t^{\alpha/2-1}H(t)\,dt\) for \(\alpha>1\) (archived Theorem 2.4(1));
* \(H(t)=(4\sqrt{\pi t})^{-1}(\log(1/t)-\gamma_E-2\log(4\pi))+O(\log(1/t))\) as \(t\downarrow0\) (archived Theorem 2.4(2));
* exact truncation tails and radial-moment blindness (archived Theorems 2.6 and 4.1, Corollary 4.2).

The present report does **not** reprove or re-target any of those results. It settles the unclaimed second-order refinement of the heat-trace expansion, with exact constant \(7/4\) and error \(O(\sqrt t\log(1/t))\), and it uses the same classical zero-counting input to continue \(A_{\mathbb C}(s)\) past its abscissa of absolute convergence to \(\Re s>-1\), evaluating the continuation at \(s=0\). No zero-model interpolation, no fractional Li function, no \(L^p\)-moment boundedness problem, and no RH-equivalence is touched. In particular, archived Part III's nonlinear \(L^p\)-moment open point and its finite-complex-moment open point are outside the scope of this report.

The proof uses only standard unconditional facts about the zeros of \(\zeta\): the Riemann–von Mangoldt formula with its classical theta asymptotic, and Littlewood's bound for the antiderivative of the argument function \(S(T)\). These are isolated as Classical Lemma 3.1 below.

---

## 3. Classical inputs

Write
\[
N(T):=\#\{\rho\in\mathcal Z_\xi: 0<\operatorname{Im}\rho\le T\}
\]
with multiplicity. Nontrivial zeros satisfy \(0<\operatorname{Re}\rho<1\), occur in conjugate pairs, and have no real representative; the first positive ordinate exceeds \(1\) (classically \(>14\)).

**Classical Lemma 3.1 (Riemann–von Mangoldt; Littlewood).** There exist absolute constants \(C_S,C_E,C_1<\infty\) such that, for \(T\ge1\) with the standard argument function
\[
S(T):=\frac{1}{\pi}\arg \zeta\!\left(\frac12+iT\right)
\]
of the zero-counting formula,
\[
N(T)=M(T)+S(T)+E(T),
\qquad
M(T):=\frac{T}{2\pi}\log\frac{T}{2\pi}-\frac{T}{2\pi}+\frac78,
\tag{3.1}
\]
where
\[
|E(T)|\le \frac{C_E}{T},
\qquad
|S(T)|\le C_S\log(e+T),
\tag{3.2}
\]
and Littlewood's bound
\[
\left|\int_0^T S(u)\,du\right|\le C_1\log(e+T)
\qquad(T\ge1)
\tag{3.3}
\]
holds. Also,
\[
N(T)\le C_N\,T\log(e+T)\qquad(T\ge1)
\tag{3.4}
\]
for some absolute constant \(C_N\).

The formula (3.1) is the classical Riemann–von Mangoldt formula with the Stirling expansion of \(\theta(T)=\operatorname{Im}\log\Gamma(\frac14+\frac{iT}{2})-\frac T2\log\pi=(T/2)\log(T/(2\pi))-T/2-\pi/8+O(1/T)\). The estimate (3.3) is Littlewood's lemma (Titchmarsh, *The Theory of the Riemann Zeta-Function*, §9.9). None of these inputs assumes RH.

**Remark 3.2.** Only the finiteness of the constants in (3.2)–(3.4) enters the theorem. No numerical value of \(C_S,C_E,C_1\) is needed for the explicit constants \(7/4\) and \(1/(4\sqrt\pi)\) in (1.1) and (1.3)–(1.4).

---

## 4. Proof of Theorem 1.1(1): the exact `7/4` term

We separate the real parts of the zeros from their ordinates. Since the zeros are symmetric under conjugation and have positive imaginary parts bounded below away from \(0\), for \(t>0\)
\[
H(t)=2\sum_{\substack{\rho\in\mathcal Z_\xi\\ \gamma_\rho>0}}
e^{-t(\beta_\rho^2+\gamma_\rho^2)}.
\]
Put
\[
H_0(t):=2\sum_{\substack{\rho\in\mathcal Z_\xi\\ \gamma_\rho>0}}e^{-t\gamma_\rho^2}
=2\int_0^\infty e^{-tr^2}\,dN(r).
\]
Because \(0<\beta_\rho<1\),
\[
e^{-t}H_0(t)\le H(t)\le H_0(t),
\]
hence
\[
0\le H_0(t)-H(t)\le (1-e^{-t})H_0(t)\le tH_0(t).
\tag{4.1}
\]

### 4.1 A uniform bound for \(H_0(t)\)

For \(0<t\le1\), integration by parts with \(N(0)=0\) gives
\[
H_0(t)=2\int_0^\infty e^{-tr^2}\,dN(r)
=4t\int_0^\infty r e^{-tr^2}N(r)\,dr.
\]
Using (3.4) and \(N(r)=0\) for \(0<r\le1\),
\[
H_0(t)\le 4tC_N\int_1^\infty r^2e^{-tr^2}\log(e+r)\,dr.
\]
With \(r=u/\sqrt t\),
\[
H_0(t)\le 4C_N t^{-1/2}\int_0^\infty u^2e^{-u^2}
\log\!\left(e+\frac{u}{\sqrt t}\right)du
\le C_H\,t^{-1/2}\log\frac1t
\tag{4.2}
\]
for a constant \(C_H\) and \(0<t\le1/2\), since
\(\log(e+u/\sqrt t)\le \log(e+u)+\frac12\log(1/t)\).
Combining (4.1) and (4.2),
\[
H_0(t)-H(t)=O\!\left(\sqrt t\,\log\frac1t\right).
\tag{4.3}
\]

### 4.2 Evaluation of \(H_0(t)\)

Again by integration by parts,
\[
H_0(t)=4t\int_1^\infty r e^{-tr^2}N(r)\,dr.
\]
Insert (3.1) on \([1,\infty)\) (changing \(N\) at the countable ordinate set does not affect the integral):
\[
H_0(t)=4t\int_1^\infty r e^{-tr^2}\bigl(M(r)+S(r)+E(r)\bigr)\,dr
=:J_M(t)+J_S(t)+J_E(t).
\tag{4.4}
\]

**The \(E\)-term.** By (3.2),
\[
|J_E(t)|\le 4t C_E\int_1^\infty e^{-tr^2}\,dr
\le 2C_E\sqrt{\pi t}=O(\sqrt t).
\tag{4.5}
\]

**The \(S\)-term.** Put \(F(T):=\int_1^T S(u)\,du\). By (3.3),
\[
|F(T)|\le C_F\log(e+T)\qquad(T\ge1).
\tag{4.6}
\]
Since \(F(1)=0\) and \(S\) is locally bounded (hence integrable) by (3.2), integration by parts gives
\[
J_S(t)
=4t\int_1^\infty r e^{-tr^2}S(r)\,dr
=-4t\int_1^\infty (1-2tr^2)e^{-tr^2}F(r)\,dr.
\]
Consequently, for \(0<t\le1/2\),
\[
\begin{aligned}
|J_S(t)|
&\le 4t C_F\int_0^\infty |1-2tr^2|e^{-tr^2}\log(e+r)\,dr\\
&=4C_F\sqrt t\int_0^\infty |1-2u^2|e^{-u^2}
\log\!\left(e+\frac{u}{\sqrt t}\right)du
=O\!\left(\sqrt t\,\log\frac1t\right).
\end{aligned}
\tag{4.7}
\]
Here the substitution \(r=u/\sqrt t\) was used in the second line and the same bound on the logarithm as in (4.2).

**The \(M\)-term.** The elementary integrals are
\[
\int_0^\infty r e^{-tr^2}\,dr=\frac{1}{2t},
\qquad
\int_0^\infty r^2e^{-tr^2}\,dr=\frac{\sqrt\pi}{4t^{3/2}},
\]
\[
\int_0^\infty r^2e^{-tr^2}\log r\,dr
=\frac{\sqrt\pi}{8t^{3/2}}\bigl(\psi(3/2)-\log t\bigr),
\qquad
\psi(3/2)=-\gamma_E-2\log2+2.
\]
Since
\[
M(r)=\frac{r}{2\pi}\log\frac{r}{2\pi}-\frac{r}{2\pi}+\frac78,
\]
we obtain
\[
\begin{aligned}
4t\int_0^\infty r e^{-tr^2}M(r)\,dr
&=\frac{2t}{\pi}\int_0^\infty r^2e^{-tr^2}
\left(\log\frac{r}{2\pi}-1\right)dr
+4t\cdot\frac78\int_0^\infty r e^{-tr^2}\,dr\\
&=\frac{2t}{\pi}\cdot
\frac{\sqrt\pi}{8t^{3/2}}
\left[\log\frac1t-\gamma_E-2\log(4\pi)\right]
+\frac74\\
&=\frac{1}{4\sqrt{\pi t}}
\left(\log\frac1t-\gamma_E-2\log(4\pi)\right)+\frac74.
\end{aligned}
\tag{4.8}
\]
The replacement of the lower limit \(1\) by \(0\) changes the integral by
\[
4t\int_0^1 r e^{-tr^2}M(r)\,dr=O(t),
\tag{4.9}
\]
because \(r|M(r)|\le C r(1+|\log r|)\) is integrable on \((0,1)\).

Inserting (4.5), (4.7), (4.8) and (4.9) into (4.4), and then using (4.3), yields
\[
H(t)=\frac{1}{4\sqrt{\pi t}}
\left(\log\frac1t-\gamma_E-2\log(4\pi)\right)
+\frac74
+O\!\left(\sqrt t\,\log\frac1t\right),
\]
which is (1.1). The limit (1.2) follows immediately. This proves Theorem 1.1(1). \(\square\)

---

## 5. Proof of Theorem 1.1(2): continuation to `Re(s) > -1`

### 5.1 Reduction to ordinate moments

For \(\Re s>1\) define
\[
A_\gamma(s):=\sum_{\rho\in\mathcal Z_\xi}|\gamma_\rho|^{-s}
=2\sum_{\substack{\rho\in\mathcal Z_\xi\\ \gamma_\rho>0}}\gamma_\rho^{-s},
\]
where the sum is over zeros counted with multiplicity. Also set
\[
D(s):=A_{\mathbb C}(s)-A_\gamma(s)
=\sum_{\rho\in\mathcal Z_\xi}\left(|\rho|^{-s}-|\gamma_\rho|^{-s}\right).
\tag{5.1}
\]

**Claim 5.1.** \(D(s)\) extends holomorphically to \(\{\Re s>-1\}\), and \(D(0)=0\).

*Proof.* Write \(|\rho|^2=\gamma_\rho^2+\beta_\rho^2\) with \(0<\beta_\rho<1\) and \(\gamma_\rho\ne0\), \(|\gamma_\rho|\ge\gamma_1>1\). Set \(z_\rho=\beta_\rho^2/\gamma_\rho^2\in(0,\gamma_1^{-2})\). Then
\[
|\rho|^{-s}-|\gamma_\rho|^{-s}
=|\gamma_\rho|^{-s}\left[(1+z_\rho)^{-s/2}-1\right].
\]
On every compact \(K\subset\{\Re s>-1\}\) there is \(C_K<\infty\) such that
\[
\left|(1+z_\rho)^{-s/2}-1\right|\le C_K z_\rho
\qquad(s\in K),
\]
because \(0<z_\rho\le\gamma_1^{-2}<1\). Hence
\[
\left||\rho|^{-s}-|\gamma_\rho|^{-s}\right|
\le C_K\,|\gamma_\rho|^{-\Re s-2}.
\]
If \(\Re s=\sigma>-1\), then \(\sigma+2>1\), and by (3.4) (or the Riemann–von Mangoldt formula) the series
\(\sum_{\rho}|\gamma_\rho|^{-\sigma-2}\) converges. Therefore (5.1) converges absolutely and locally uniformly on \(\{\Re s>-1\}\), yielding a holomorphic function there. At \(s=0\) every summand in (5.1) vanishes, so \(D(0)=0\). \(\square\)

### 5.2 Continuation of \(A_\gamma\)

For \(\Re s>1\), partial summation (with \(N(0)=0\), \(N(T)=O(T\log T)\)) gives
\[
A_\gamma(s)=2\sum_{\substack{\rho\\ \gamma_\rho>0}}\gamma_\rho^{-s}
=2s\int_0^\infty N(T)\,T^{-s-1}\,dT.
\tag{5.2}
\]
Since no zeros have \(|\operatorname{Im}\rho|\le1\), the integral from \(0\) to \(1\) vanishes, and by (3.1)
\[
A_\gamma(s)=2s\int_1^\infty M(T)T^{-s-1}\,dT
+2s\int_1^\infty S(T)T^{-s-1}\,dT
+2s\int_1^\infty E(T)T^{-s-1}\,dT.
\tag{5.3}
\]

**First term.** Elementary integration for \(\Re s>1\) gives
\[
\begin{aligned}
I_M(s):&=
2s\int_1^\infty M(T)T^{-s-1}\,dT\\
&=\frac{s}{\pi}
\left[\frac{1}{(s-1)^2}-\frac{\log(2\pi)}{s-1}\right]
-\frac{s}{\pi}\frac{1}{s-1}+\frac{7s}{4}\frac{1}{s}\\
&=\frac{s}{\pi}
\left[\frac{1}{(s-1)^2}-\frac{1+\log(2\pi)}{s-1}\right]+\frac74.
\end{aligned}
\tag{5.4}
\]
This is meromorphic on \(\mathbb C\), with a double pole at \(s=1\):
\[
I_M(s)=\frac{1}{\pi(s-1)^2}-\frac{\log(2\pi)}{\pi(s-1)}
+\left(\frac{7}{4}-\frac{1+\log(2\pi)}{\pi}\right)+O(s-1),
\tag{5.5}
\]
and
\[
I_M(0)=\frac74.
\tag{5.6}
\]

**Second term.** Put \(F(T):=\int_1^T S(u)\,du\) as in Section 4.2, so \(|F(T)|\le C_F\log(e+T)\) by (3.3). For \(\Re s>0\),
\[
\int_1^\infty S(T)T^{-s-1}\,dT
=\bigl[F(T)T^{-s-1}\bigr]_{1}^{\infty}
+(s+1)\int_1^\infty F(T)T^{-s-2}\,dT
=(s+1)\int_1^\infty F(T)T^{-s-2}\,dT.
\]
The last integral converges absolutely for every \(\Re s>-1\), because \(F(T)=O(\log(e+T))\) and the integrand is \(O(\log(e+T)T^{-\Re s-2})\). Hence
\[
I_S(s):=2s\int_1^\infty S(T)T^{-s-1}\,dT
=2s(s+1)\int_1^\infty F(T)T^{-s-2}\,dT
\tag{5.7}
\]
defines a holomorphic function of \(s\) on \(\{\Re s>-1\}\), and
\[
I_S(0)=0.
\tag{5.8}
\]

**Third term.** By (3.2), \(E(T)=O(1/T)\), so the integral
\[
I_E(s):=2s\int_1^\infty E(T)T^{-s-1}\,dT
\tag{5.9a}
\]
converges absolutely and defines a holomorphic function on \(\{\Re s>-1\}\), with \(I_E(0)=0\).

Combining (5.3)–(5.9a) and Claim 5.1, we obtain the explicit continuation formula
\[
\boxed{
\begin{aligned}
A_{\mathbb C}(s)
={}&\frac{s}{\pi}
\left[\frac{1}{(s-1)^2}-\frac{1+\log(2\pi)}{s-1}\right]
+\frac74
+2s(s+1)\int_1^\infty F(T)T^{-s-2}\,dT\\
&+2s\int_1^\infty E(T)T^{-s-1}\,dT
+\sum_{\rho\in\mathcal Z_\xi}\left(|\rho|^{-s}-|\gamma_\rho|^{-s}\right),
\end{aligned}}
\tag{5.9}
\]
valid for \(\Re s>-1\), \(s\ne1\). Every term is holomorphic on \(\{\Re s>-1\}\) except the first, whose only singularity there is the double pole at \(s=1\) with principal part as in (5.5), giving (1.3). Evaluating (5.9) at \(s=0\) and using (5.6), (5.8), \(I_E(0)=0\), and \(D(0)=0\) gives
\[
A_{\mathbb C}(0)=\frac74.
\]
This proves Theorem 1.1(2). \(\square\)

---

## 6. Remarks and consistency checks

1. **Consistency with archived Corollary 2.2.** For real \(\alpha=\Re s>1\), the continuation formula (5.9) has Laurent expansion (1.3) at \(s=1\). In particular the double-pole coefficient \(1/\pi\) and the simple-pole coefficient \(-\log(2\pi)/\pi\) reproduce archived Corollary 2.2 exactly. What is new is the continuation to \(\Re s>-1\) and the evaluation at \(s=0\).

2. **Same constant in two quantities.** The constant \(7/4=2\cdot 7/8\) is traced to the constant \(7/8\) in the Riemann–von Mangoldt formula (3.1). It appears both as the finite part of the heat trace (1.1) and as \(A_{\mathbb C}(0)\) in (1.4).

3. **No RH input.** Neither (1.1) nor (1.3)–(1.4) mentions the horizontal distribution of the zeros; they depend only on the universal zero-counting asymptotics and on the boundedness of \(S\) and \(S_1\). In particular they neither imply nor require RH.

4. **What is not claimed.** We do not continue \(A_{\mathbb C}(s)\) beyond \(\Re s=-1\); we do not evaluate the finite part at \(s=1\) (it depends on \(S\) and on \(D\), unlike the value at \(s=0\)); and we do not address any other open point of archived Part III.

---

## 7. Deterministic verification

The script `verify.py` in this directory performs deterministic symbolic and high-precision numerical checks and writes `verify_output.txt`. It checks:

1. **Symbolic algebra of the exact constants.** Using SymPy, the identities
   \[
   4t\cdot\frac78\int_0^\infty r e^{-tr^2}dr=\frac74,
   \qquad I_M(0)=\frac74,
   \]
   and the Laurent principal part of \(I_M(s)\) at \(s=1\) are verified exactly.

2. **Heat-trace expansion (1.1).** Using the first \(200\) zeros computed by `mpmath.zetazero`, for \(t\in\{2\cdot10^{-2},10^{-2},5\cdot10^{-3},2\cdot10^{-3},10^{-3},5\cdot10^{-4},2\cdot10^{-4}\}\) the script evaluates
   \[
   R(t):=H(t)-\frac{1}{4\sqrt{\pi t}}
   \left(\log\frac1t-\gamma_E-2\log(4\pi)\right)-\frac74
   \]
   and verifies that \(R(t)\to0\) and \(|R(t)|\le \sqrt t\,\log(1/t)\) on the tested range. It also verifies the bound \(0\le H_0(t)-H(t)\le tH_0(t)\) of (4.1) and that the omitted zero tail is negligible (\(t\gamma_{200}^2>20\) for all tested \(t\)).

3. **Continuation formula (5.9) at \(s=2\) and near \(s=0\).** On a grid using the first \(200\) zeros, the script numerically reconstructs
   \[
   \theta(T)=\operatorname{Im}\log\Gamma\!\left(\frac14+\frac iT2\right)-\frac T2\log\pi,
   \quad
   F(T)=\int_1^T\bigl(N(u)-\theta(u)/\pi-1\bigr)\,du,
   \quad
   E(T)=\frac{\theta(T)}{\pi}+1-M(T),
   \]
   and checks:
   - \(|F(T)|/\log(e+T)\) and \(T|E(T)|\) are bounded on \([1,396.28]\);
   - the right side of (5.9) at \(s=2\) agrees with the direct ordinate sum \(A_\gamma(2)=2\sum_{\gamma>0}\gamma^{-2}\) plus the explicit main zero-counting tail to within \(10^{-3}\);
   - as \(s\downarrow0\) through positive values, the non-universal terms in (5.9) tend to \(0\), so the continuation approaches \(7/4\), with \(|A_{\mathrm{cont}}(s)-7/4|<10^{-2}\) for \(s\le10^{-2}\).

All numerical values are double-precision corroborations of identities proved analytically in Sections 4–5; they are not used as substitutes for proofs.

---

## 8. Scope and limitations

* **Proved unconditionally:** (1.1)–(1.4) and the continuation formula (5.9).
* **Classical external inputs:** the Riemann–von Mangoldt formula and Littlewood's bound (3.3), both standard unconditional theorems (Titchmarsh, *The Theory of the Riemann Zeta-Function*, Chapter IX; Section 9.9 for Littlewood's lemma).
* **Not claimed:** RH; continuation past \(\Re s=-1\); any statement about \(L^p\) moments of \(\zeta\) on vertical lines; any zero-model, Li-coefficient, Hardy–Beurling–Nyman, theta-kernel or explicit-formula statement; literature priority.
* **Constants:** the constants \(7/4\), \(1/\pi\), and \(-\log(2\pi)/\pi\) are explicit and sharp. The constants hidden in \(O(\sqrt t\log(1/t))\) depend only on the absolute constants in Classical Lemma 3.1 and are not optimized.
