# A power-singular positive Sonine kernel with nonnegative cosine transform and negative storage modulus

**Swarm:** `smy54hzfw`, member `m8` (direction `d7`).  
**Target:** FR4 (Part II of the friction findings volume), first open question: can a power-singular positive Sonine kernel \(G\in C_{-1,0}\) satisfy the cycle-work criterion \(C_G\ge 0\) everywhere while its storage modulus \(E'(\omega)\) is negative somewhere?

**Answer proved here.** Yes. There is an explicit strictly positive kernel \(G\in C_{-1,0}\) with a genuine \(t^{-1/2}\) singularity at \(0\), which admits a Sonine partner \(\kappa\in C_{-1,0}\), whose Abel cosine transform is strictly positive at every positive frequency,
\[
 C_G(\omega)=\frac{1}{\sqrt{2\omega}}
 +\frac{160\sin ^2(\omega/2)\cos ^2\omega}{\omega ^2}>0\qquad(\omega>0),
\]
but whose storage modulus is negative at \(\omega_0=2\pi/3\):
\[
 E'_G(\omega_0)
 =\sqrt{\frac{\pi}{3}}+40-\frac{75\sqrt3}{\pi}
 =-0.326340448687915\ldots<0 .
\]
Thus the two frequency inequalities \(E''\ge0\) (loss passivity / nonnegative cycle work) and \(E'\ge0\) (storage positivity) are independent even inside the power-singular Sonine class \(C_{-1,0}\). The example is an explicit linear combination of the power kernel \(h_{1/2}\) and the compactly supported positive kernel \(G_*\) from the archived Part II report.

**Scope.** Positivity refers to the relaxation kernel \(G>0\). Its Sonine partner \(\kappa\in C_{-1,0}\) is real-valued; its sign is not asserted (and is not needed for the stated open question). We do not address whether a Sonine pair with *both* members nonnegative can have \(E'_G<0\). No literature-priority claim is made.

---

## 1. Notation and inherited definitions

On \((0,\infty)\) write
\[
 h_\beta(t):=\frac{t^{\beta-1}}{\Gamma(\beta)}\quad(\beta>0),
 \qquad (f*g)(t):=\int_0^t f(t-s)g(s)\,ds .
\]
Thus \(h_\alpha*h_{1-\alpha}=h_1\equiv 1\) for \(0<\alpha<1\) and \(h_\alpha^{*m}=h_{m\alpha}\). The class is
\[
 C_{-1,0}(0,\infty)
 =\{f(t)=t^p f_1(t):\ -1<p<0,\ f_1\in C[0,\infty)\}.
\]
A **Sonine pair** is a pair \((\kappa,G)\in C_{-1,0}\times C_{-1,0}\) with \(\kappa*G=1\) on \((0,\infty)\). We treat \(G\) as a relaxation modulus and use the Abel boundary values
\[
 \widehat G(i\omega):=\lim_{\varepsilon\downarrow0}\widehat G(\varepsilon+i\omega),
 \qquad
 C_G(\omega):=\Re\widehat G(i\omega),\qquad
 S_G(\omega):=-\Im\widehat G(i\omega),
\]
and
\[
 E(i\omega):=i\omega\widehat G(i\omega)=E'(\omega)+iE''(\omega),
 \qquad E'(\omega)=\omega S_G(\omega),\quad E''(\omega)=\omega C_G(\omega).
\]
This is exactly the convention of Part II of the friction volume. In particular \(C_G\ge0\) is the cycle-work/loss-passivity criterion, and \(E'\ge0\) is storage positivity.

We use the following kernel from the archived Part II report (member `m5`, Theorem 3.4 and its verification):
\[
 A(t):=G_*(t)
 =2(1-t)\mathbf 1_{[0,1]}(t)+(t-1)\mathbf 1_{[1,2]}(t)+(3-t)\mathbf 1_{[2,3]}(t).
 \tag{1.1}
\]
It satisfies \(A\ge0\), \(A\in C_c([0,\infty))\) (continuous and piecewise linear), \(\int_0^\infty A=2\), and
\[
 C_A(\omega)=\int_0^\infty A(t)\cos(\omega t)\,dt
 =\frac{8\sin ^2(\omega/2)\cos ^2\omega}{\omega ^2}\ge0,
 \qquad \omega>0.
 \tag{1.2}
\]
Moreover
\[
 E'_A(\omega)=\omega S_A(\omega)
 =2-\frac{3\sin\omega}{\omega}+\frac{2\sin(2\omega)}{\omega}-\frac{\sin(3\omega)}{\omega},
 \tag{1.3}
\]
and at \(\omega_0=2\pi/3\),
\[
 E'_A(\omega_0)=2-\frac{15\sqrt3}{4\pi}=-0.0674833578\ldots,\qquad
 E''_A(\omega_0)=\omega_0 C_A(\omega_0)=\frac{9}{4\pi}.
 \tag{1.4}
\]
These identities are re-derived and checked symbolically in `verify.py`; they are inherited inputs, not new results claimed here.

---

## 2. A bounded-perturbation Sonine lemma

The only new analytic ingredient needed to turn \(A\) into a power-singular Sonine kernel is the following.

**Lemma 2.1 (bounded perturbation of a power Sonine kernel).** Let \(0<\alpha<1\), \(\lambda\in\mathbb R\), and let \(A\in C_c([0,\infty))\) be continuous and piecewise \(C^1\). Set
\[
 k(t):=h_{1-\alpha}(t)+\lambda A(t).
\]
Then \(k\in C_{-1,0}\) with a genuine power singularity at \(0\), and it has a unique Sonine partner \(\kappa\in L^1_{\mathrm{loc}}(0,\infty)\), continuous on \((0,\infty)\). Moreover \(\kappa\in C_{-1,0}\) and
\[
 \kappa(t)=h_\alpha(t)+O\!\left(t^{2\alpha-1}\right)
 \qquad(t\downarrow0),
 \qquad\text{equivalently}\qquad
 t^{1-\alpha}\kappa(t)\longrightarrow \frac1{\Gamma(\alpha)} .
 \tag{2.1}
\]

**Proof.**

*Step 1. The kernel of the differentiated equation.* Put
\[
 K(t):=D_{\mathrm{RL}}^{1-\alpha}A(t):=\frac{d}{dt}(h_\alpha*A)(t).
\]
Since \(A\) is continuous, compactly supported and piecewise \(C^1\), write \(A(t)=A(0)+\int_0^t A'(s)\,ds\) with \(A'\) bounded, measurable and compactly supported. Since \(h_\alpha*1=h_{\alpha+1}\) and \(\int_0^t h_\alpha(t-s)\int_0^sA'(r)\,dr\,ds=(h_{\alpha+1}*A')(t)\), one has
\[
 h_\alpha*A=A(0)h_{\alpha+1}+h_{\alpha+1}*A'.
\]
Differentiating (the second term is an integral of order \(\alpha+1>0\) of an \(L^1\) function) gives, a.e. on \((0,\infty)\),
\[
 K(t)=A(0)h_\alpha(t)+(h_\alpha*A')(t).
 \tag{2.2}
\]
Here \(h_\alpha*A'\) is continuous on \((0,\infty)\) and, because \(A'\) is bounded and supported in a compact interval,
\[
 |(h_\alpha*A')(t)|\le \|A'\|_\infty
 \int_0^t h_\alpha(t-s)\,ds
 =\|A'\|_\infty h_{\alpha+1}(t)=O(t^\alpha)\qquad(t\downarrow0).
\]
Consequently
\[
 K(t)=A(0)\frac{t^{\alpha-1}}{\Gamma(\alpha)}+O(t^\alpha),\qquad
 |K(t)|\le C_K t^{\alpha-1}\quad(0<t<\varepsilon)
 \tag{2.3}
\]
for some constants \(C_K,\varepsilon>0\). In particular \(K\in L^1_{\mathrm{loc}}(0,\infty)\).

*Step 2. Equivalence with a second-kind Volterra equation.* Consider
\[
 \kappa+\lambda K*\kappa=h_\alpha ,\qquad t>0.
 \tag{2.4}
\]
By the classical second-kind Volterra theorem (kernel \(K\in L^1_{\mathrm{loc}}\), forcing \(h_\alpha\in L^1_{\mathrm{loc}}\)) equation (2.4) has a unique solution \(\kappa\in L^1_{\mathrm{loc}}(0,\infty)\). If \(R_T\in L^1(0,T)\) denotes the resolvent of \(-\lambda K\) on \((0,T)\), then \(\kappa=h_\alpha+R_T*h_\alpha\) on \((0,T)\). Since \(h_\alpha\) is continuous and bounded on \([\delta,T]\) for every \(\delta>0\), the convolution \(R_T*h_\alpha\) is continuous there; hence \(\kappa\) is continuous on \((0,\infty)\).

Apply the fractional integral \(I^{1-\alpha}=h_{1-\alpha}*\) to (2.4). Because
\[
 I^{1-\alpha}K=h_{1-\alpha}*D_{\mathrm{RL}}^{1-\alpha}A=A
\]
(the equality follows for instance by Laplace transforms, or from \(h_{1-\alpha}*h_\alpha=h_1\)), we obtain
\[
 h_{1-\alpha}*\kappa
 +\lambda A*\kappa=1,
 \qquad\text{i.e.}\qquad
 \kappa*(h_{1-\alpha}+\lambda A)=1.
 \tag{2.5}
\]
Conversely, every Sonine partner in \(L^1_{\mathrm{loc}}\) satisfies (2.4) after applying \(D_{\mathrm{RL}}^{1-\alpha}\). Thus (2.4) and the Sonine equation are equivalent, and the Sonine partner is unique in \(L^1_{\mathrm{loc}}\).

*Step 3. Local asymptotics.* Choose \(\varepsilon_1>0\) such that \(q:=|\lambda|\int_0^{\varepsilon_1}|K|<1\). On \((0,\varepsilon_1)\) the unique solution of (2.4) is given by the \(L^1\)-convergent Neumann series
\[
 \kappa(t)=\sum_{n=0}^{\infty}(-\lambda)^n(K^{*n}*h_\alpha)(t).
 \tag{2.6}
\]
Using (2.3) and \(K(t)\ge -C_K t^{\alpha-1}\ge -C_K\Gamma(\alpha)h_\alpha(t)\) in absolute value,
\[
 |K^{*n}*h_\alpha|(t)
 \le |K|^{*n}*h_\alpha(t)
 \le \big(C_K\Gamma(\alpha)\big)^n h_{n\alpha}*h_\alpha(t)
 =\big(C_K\Gamma(\alpha)\big)^n h_{(n+1)\alpha}(t).
\]
Since \(\Gamma\) is bounded below by a positive constant \(c_0\) on \((0,\infty)\),
\[
 \frac{h_{(n+1)\alpha}(t)}{h_\alpha(t)}
 =\frac{\Gamma(\alpha)t^{n\alpha}}{\Gamma((n+1)\alpha)}
 \le \frac{\Gamma(\alpha)}{c_0}\,t^{n\alpha}.
\]
Hence the ratio of the \(n\)-th term of (2.6) to \(h_\alpha(t)\) is bounded by a constant times \(\big(|\lambda|C_K\Gamma(\alpha)t^\alpha\big)^n\). For \(t\) small enough that \(|\lambda|C_K\Gamma(\alpha)t^\alpha\le \tfrac12\), the series of ratios converges uniformly and is \(1+O(t^\alpha)\); the termwise bounds also show that the series converges locally uniformly on \((0,\varepsilon_2)\) for some \(\varepsilon_2>0\), so its sum is the continuous solution \(\kappa\). Therefore
\[
 \kappa(t)=h_\alpha(t)\big(1+O(t^\alpha)\big)
 =h_\alpha(t)+O(t^{2\alpha-1})\qquad(t\downarrow0).
\]
This proves (2.1). Since \(\kappa\) is continuous on \((0,\infty)\) and \(t^{1-\alpha}\kappa(t)\to1/\Gamma(\alpha)\) at \(0\), the function \(f_1(t):=t^{1-\alpha}\kappa(t)\) extends continuously to \([0,\infty)\). As \(\alpha-1\in(-1,0)\), this says \(\kappa\in C_{-1,0}\).

Finally, \(k(t)=t^{-\alpha}\big(\Gamma(1-\alpha)^{-1}+\lambda t^\alpha A(t)\big)\), and the bracket is continuous on \([0,\infty)\) with value \(\Gamma(1-\alpha)^{-1}\) at \(0\); hence \(k\in C_{-1,0}\) with a genuine power singularity. \(\square\)

---

## 3. The counterexample kernel

Define
\[
 \boxed{\;G(t):=h_{1/2}(t)+20A(t)
 =\frac{1}{\sqrt{\pi t}}+20\,G_*(t),\qquad t>0,\;}
 \tag{3.1}
\]
with \(G_*=A\) as in (1.1).

**Theorem 3.1.** The kernel \(G\) has the following properties.

1. \(G(t)>0\) for every \(t>0\), \(G\in C_{-1,0}\), and \(G(t)\sim h_{1/2}(t)=(\pi t)^{-1/2}\) as \(t\downarrow0\). In particular \(G\) is a strictly positive, genuinely power-singular kernel in \(C_{-1,0}\).
2. \(G\) is Sonine-admissible: there exists \(\kappa\in C_{-1,0}\) with \(\kappa*G=1\) on \((0,\infty)\). It is the unique solution of the Volterra equation
   \[
   \kappa(t)+20(K*\kappa)(t)=h_{1/2}(t),\qquad
   K(t)=\frac{d}{dt}(h_{1/2}*G_*)(t),
   \tag{3.2}
   \]
   and satisfies \(\kappa(t)=h_{1/2}(t)+O(1)\) as \(t\downarrow0\).
3. For every \(\omega>0\),
   \[
   C_G(\omega)=\frac{1}{\sqrt{2\omega}}
   +\frac{160\sin ^2(\omega/2)\cos ^2\omega}{\omega ^2}>0,
   \qquad
   E''_G(\omega)=\omega C_G(\omega)>0.
   \tag{3.3}
   \]
   Hence \(G\) is loss-passive on every cycle (all Abel boundary values have nonnegative real part).
4. At \(\omega_0=2\pi/3\),
   \[
   E'_G(\omega_0)
   =\sqrt{\frac{\pi}{3}}+40-\frac{75\sqrt3}{\pi}<0.
   \tag{3.4}
   \]
   More precisely \(E'_G(\omega_0)=-0.326340448687915\ldots\).

**Proof.**

(1) Both \(h_{1/2}(t)=(\pi t)^{-1/2}\) and \(A(t)\) are nonnegative on \((0,\infty)\), so \(G>0\). Membership \(G\in C_{-1,0}\) is immediate from \(G(t)=t^{-1/2}\big(\pi^{-1/2}+20\,t^{1/2}A(t)\big)\) and the continuity of \(t^{1/2}A(t)\) on \([0,\infty)\).

(2) Apply Lemma 2.1 with \(\alpha=1/2\), \(\lambda=20\), and perturbation \(A=G_*\). It gives \(\kappa\in C_{-1,0}\) satisfying \(\kappa*G=1\) and \(\kappa=h_{1/2}+O(t^{0})=h_{1/2}+O(1)\) as \(t\downarrow0\). Equation (3.2) is (2.4) with these parameters.

(3) By linearity of the Abel transform and (1.2),
\[
 \widehat G(i\omega)=(i\omega)^{-1/2}+20\widehat G_*(i\omega).
\]
Now \(\Re(i\omega)^{-1/2}=\omega^{-1/2}\cos(\pi/4)=1/\sqrt{2\omega}\). Taking real parts gives the first equality in (3.3). The second term is \(20C_{G_*}(\omega)=160\sin ^2(\omega/2)\cos ^2\omega/\omega ^2\ge0\), while the first term is strictly positive; hence \(C_G(\omega)>0\) for all \(\omega>0\). Then \(E''_G(\omega)=\omega C_G(\omega)>0\).

(4) For the pure power part, \((i\omega)^{1/2}=\sqrt\omega\,e^{i\pi/4}\), so
\[
 E'_{h_{1/2}}(\omega)=\Re\big(i\omega\cdot(i\omega)^{-1/2}\big)
 =\Re(i\omega)^{1/2}=\sqrt{\omega/2}.
\]
Together with (1.3) and \(E'_G=E'_{h_{1/2}}+20E'_{G_*}\),
\[
 E'_G(\omega_0)
 =\sqrt{\frac{\omega_0}{2}}+20\left(2-\frac{15\sqrt3}{4\pi}\right)
 =\sqrt{\frac{\pi}{3}}+40-\frac{75\sqrt3}{\pi}.
\]
To see the sign elementarily, use \(\pi<22/7<315/100\) and \(\sqrt3>173/100\) (since \(173^2=29929<30000=3\cdot100^2\)). Then \(\pi/3<1.05<121/100\), so \(\sqrt{\pi/3}<11/10\). Therefore
\[
 \pi\left(40+\sqrt{\frac{\pi}{3}}\right)
 <\frac{315}{100}\left(40+\frac{11}{10}\right)
 =\frac{129465}{1000}
 <\frac{129750}{1000}
 =75\cdot\frac{173}{100}
 <75\sqrt3,
\]
which is equivalent to (3.4). \(\square\)

---

## 4. Consequence for the two frequency inequalities

Part II of the friction volume proved that for a bounded positive kernel \(G_*\in L^1\) one can have \(C_{G_*}\ge0\) everywhere and \(E'_{G_*}(\omega_0)<0\), and left open whether the same separation can occur for a **power-singular positive Sonine kernel** in \(C_{-1,0}\). Theorem 3.1 answers this question affirmatively with the explicit kernel (3.1) and the explicit partner from (3.2).

Three remarks locate the result relative to the prior material.

1. The construction is not a contradiction to the archived positive non-CM Sonine pair of `smy3a7b4s` / P73-5. That pair has both kernels positive and satisfies \(E'>0\) above its phase threshold; here positivity is imposed only on the relaxation kernel \(G\), while the partner \(\kappa\) is merely guaranteed to lie in \(C_{-1,0}\). The exact question in Part II asked for a positive kernel \(G\in C_{-1,0}\), and that is what (3.1) provides.
2. The added term is \(h_{1/2}\), not a bounded perturbation: \(h_{1/2}\) supplies the power singularity at \(0\), is itself loss-passive (\(C_{h_{1/2}}(\omega)=1/\sqrt{2\omega}>0\)), and is dominated in the phase by the large multiple of \(G_*\) at \(\omega_0\).
3. Lemma 2.1 explains why the perturbation preserves Sonine admissibility: \(h_{1/2}\) is a Sonine kernel and the compactly supported piece produces an \(L^1_{\mathrm{loc}}\) kernel \(K\) in a second-kind Volterra equation; the partner remains in \(C_{-1,0}\) with the same \(t^{-1/2}\) short-time behavior.

---

## 5. Verification

The deterministic script `verify.py` (output in `verify_output.txt`) checks:

- the piecewise nonnegativity, continuity, integral and exact cosine transform of \(G_*\), and the exact values \(E'_{G_*}(\omega_0)=2-15\sqrt3/(4\pi)\), \(E''_{G_*}(\omega_0)=9/(4\pi)\);
- symbolically the identity \(h_{1/2}*h_{1/2}=1\) and the Abel boundary values of \(h_{1/2}\);
- the closed form of \(C_G\), its strict positivity on a dense frequency grid, and the exact formula for \(E'_G(\omega_0)\);
- the sign \(E'_G(\omega_0)<0\) both at 50-digit precision and by the explicit rational bounds above;
- the pieces of \(K(t)=D_{\mathrm{RL}}^{1/2}G_*(t)\), its \(t^{-1/2}\) behavior at \(0\), its \(t^{-3/2}\) tail at infinity, and the Laplace identity \(\widehat K(p)=p^{1/2}\widehat G_*(p)\);
- the local half-power series of the Volterra solution \(\kappa\), its coefficient \(c_0=\pi^{-1/2}\), \(c_1=-40\), and the limit \(t^{1/2}\kappa(t)\to\pi^{-1/2}\);
- the Sonine product in Laplace space.

The saved output ends with `ALL CHECKS PASSED`.
