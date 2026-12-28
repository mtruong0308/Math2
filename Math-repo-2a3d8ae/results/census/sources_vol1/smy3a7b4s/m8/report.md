# Discrete thermodynamic admissibility and energy-stable time stepping for fractional friction

**Swarm:** `smy3a7b4s`, member `m8` (direction `d5`).  
**Scope:** axis 8 of the problem: discrete/thermodynamic admissibility of fractional friction. We treat causal discrete memory operators, positive-real (passivity) constraints, discrete Grünwald–Letnikov/Sonine fractional dampers, explicit counterexamples to naive discretizations, and an implicit energy-stable scheme for a fractional damped oscillator with set-valued Coulomb friction.

Notation: sequences are indexed by \(n\in\mathbb N_0\) unless stated otherwise; convolution is
\[
(a*b)_n:=\sum_{j=0}^n a_j b_{n-j}.
\]
If \(w=(w_n)_{n\ge0}\) is finitely supported, extend it by \(w_n:=0\) for \(n<0\) and set
\[
\widehat w(\theta):=\sum_{n\in\mathbb Z}w_n e^{-in\theta}
=\sum_{n\ge0}w_n e^{-in\theta},
\qquad
W(a,w):=\sum_{n\ge0}w_n(a*w)_n .
\]
For a sequence \(a\), \(A(z):=\sum_{n\ge0}a_nz^n\) whenever the series converges. All sequences and kernels are real. We write \(\operatorname{Sign}(s):=\partial|s|\), i.e. \(\operatorname{Sign}(s)=\{ \operatorname{sgn}s\}\) for \(s\ne0\) and \(\operatorname{Sign}(0)=[-1,1]\).

---

## 0. Summary of exact results

1. **Discrete passivity criterion (Theorem 2.1).** For a causal real kernel \(a\in\ell^1(\mathbb N_0)\), the work form \(W(a,w)\) is nonnegative for every finitely supported real input \(w\) if and only if
   \[
   \Re A(e^{-i\theta})\ge0\qquad\text{for all }\theta\in[-\pi,\pi].
   \]
   The matrix version (Corollary 2.2) says that the Hermitian part of the transfer matrix on the unit circle must be positive semidefinite; the antisymmetric/gyroscopic part is invisible to scalar work.
2. **Strict passivity of the discrete fractional damper (Theorem 3.1).** Let \(0<\alpha<1\), \(\beta:=1-\alpha\), and let
   \[
   h_n^{(\beta)}=\frac{\Gamma(n+\beta)}{\Gamma(\beta)\Gamma(n+1)}.
   \]
   The discrete fractional-convolution force \(f_n=\tau^{-\alpha}(h^{(\beta)}*w)_n\) satisfies, for every finitely supported real input \(w=(w_n)_{n\ge0}\),
   \[
   \sum_{n\ge0}w_n(h^{(\beta)}*w)_n\ \ge\ \frac12\sum_{n\ge0}w_n^2 .
   \]
   Hence the Caputo-type damper with force \(c\,D_{\tau,C}^{\alpha}x\) is strictly passive for all \(c>0,\tau>0\). The unit-circle symbol has the exact positive real part
   \[
   \Re(1-e^{i\theta})^{-\beta}
   =[2\sin(\theta/2)]^{-\beta}\cos\!\Big(\beta\big(\frac\pi2-\frac{\theta}{2}\big)\Big)>0,
   \qquad 0<\theta<2\pi .
   \]
3. **Three explicit failures of naive discretizations (Section 4).**
   - Dropping the instantaneous term of the damper (explicit lagging) gives work \(-1/2\) on the path \(x_0=0,x_1=1,x_2=0\) at \(\alpha=1/2,\tau=1,c=1\), while the full damper gives \(+3/2\).
   - Applying the discrete Riemann–Liouville derivative to a nonzero initial displacement, instead of the Caputo derivative, yields negative work \(-1\) on \(x_0=20,x_1=19,x_2=20\), whereas the Caputo work is \(+3/2\). The general decomposition shows the negative cross-term can be made arbitrarily large in magnitude relative to the motion.
   - Truncating the positive discrete Sonine memory kernel \(h^{(\beta)}\) after three terms at \(\alpha=1/20\) (\(\beta=19/20\)) destroys passivity although all retained weights are positive. Exact minimum of the real symbol is \(-1499/31200\); an explicit integer input gives work \(-72/25\). Adding an instantaneous correction \(\delta\ge1499/31200\) restores passivity.
4. **Well-posed energy-stable implicit scheme with Coulomb friction (Theorem 5.1–5.2).** Backward-Euler momentum balance with the full Caputo-history damper and implicit Coulomb subdifferential has a unique solution at each step, given explicitly by a soft-threshold return map. With \(w_n:=x_n-x_{n-1}\), \(v_n:=w_n/\tau\), the exact discrete energy identity is
   \[
   \begin{aligned}
   &\frac m2v_N^2+\frac k2x_N^2
   +\frac m2\sum_{n=1}^N(v_n-v_{n-1})^2
   +\frac k2\sum_{n=1}^Nw_n^2
   +\mu\sum_{n=1}^N|w_n| \\
   &\hspace{30mm}+c\tau^{-\alpha}\sum_{n=1}^Nw_n(h^{(\beta)}*w)_n
   =\frac m2v_0^2+\frac k2x_0^2+\sum_{n=1}^N g_nw_n .
   \end{aligned}
   \]
   In particular, for zero external force the mechanical energy satisfies \(E_N:=\frac m2v_N^2+\frac k2x_N^2\le E_0\) for every \(N\), and strictly \(<E_0\) whenever the step increments are not all zero.
5. **Finite memory-state storage law (Proposition 6.1).** A finite sum of leaky discrete filters with nonnegative weights and decay factors \(\lambda_j\in[0,1)\) admits an explicit positive storage \(E_n=\frac12\sum_j a_jy_{n,j}^2\) and a local dissipation identity, giving a constructive Onsager/passivity realization. The power kernel \(h^{(\beta)}\) is the moment sequence of the Beta\((\beta,1-\beta)\) probability law, i.e. a positive continuum mixture of such filters; this gives an alternative proof of the bound in item 2.

All symbolic and numerical checks are in `verify_discrete_friction.py` and `verify_output.txt`.

---

## 1. Discrete fractional kernels and derivatives

For \(\gamma>0\), define
\[
h_n^{(\gamma)}:=\binom{n+\gamma-1}{n}
=\frac{\Gamma(n+\gamma)}{\Gamma(\gamma)\Gamma(n+1)},
\qquad n\ge0,
\]
and for \(\alpha>0\),
\[
d_n^{(\alpha)}:=(-1)^n\binom{\alpha}{n}
=(-1)^n\frac{\Gamma(\alpha+1)}{\Gamma(n+1)\Gamma(\alpha-n+1)},
\qquad n\ge0.
\]
Their generating functions are
\[
\sum_{n\ge0}h_n^{(\gamma)}z^n=(1-z)^{-\gamma},
\qquad
\sum_{n\ge0}d_n^{(\alpha)}z^n=(1-z)^\alpha,
\qquad |z|<1.
\]
Consequently
\[
h^{(\gamma)}*h^{(\eta)}=h^{(\gamma+\eta)},\qquad
d^{(\alpha)}*d^{(\alpha')}=d^{(\alpha+\alpha')},\qquad
d^{(\alpha)}*h^{(\alpha)}=\delta_0,
\]
where \(\delta_0=(1,0,0,\dots)\). These are the discrete Grünwald–Letnikov/Sonine algebra already verified in the project (P73-6); we use them as inputs. For \(0<\alpha<1\), one has
\[
d_0^{(\alpha)}=1,\qquad d_n^{(\alpha)}<0\quad(n\ge1).
\]
Also, let \(\mathbf 1=(1,1,\dots)\); since its generating function is \((1-z)^{-1}\),
\[
d^{(\alpha)}*\mathbf 1=h^{(1-\alpha)},\qquad 0<\alpha<1.
\tag{1.1}
\]

Let \(\tau>0\) be a time step and \(x=(x_n)_{n\ge0}\). The discrete Riemann–Liouville and Caputo derivatives of Grünwald–Letnikov type are
\[
D_{\tau,\mathrm{RL}}^\alpha x_n:=\tau^{-\alpha}(d^{(\alpha)}*x)_n,
\tag{1.2}
\]
\[
D_{\tau,C}^\alpha x_n:=\tau^{-\alpha}\big(d^{(\alpha)}*(x-x_0\mathbf 1)\big)_n .
\tag{1.3}
\]
For \(0<\alpha<1\), these are the standard GL/RL and Caputo finite-difference symbols; at \(\alpha=1\) they both reduce to \((x_n-x_{n-1})/\tau\) (with \(x_{-1}:=x_0\) for \(n=0\) in the RL convention; below only \(n\ge1\) is used).

For later use record that if \(x_0\in\mathbb R\) is prescribed and
\[
w_0:=0,\qquad w_n:=x_n-x_{n-1}\quad(n\ge1),
\]
so that \(x_n-x_0=( \mathbf 1*w)_n\) for \(n\ge0\), then (1.1)–(1.3) give
\[
D_{\tau,C}^\alpha x_n=\tau^{-\alpha}(h^{(1-\alpha)}*w)_n,
\tag{1.4}
\]
\[
D_{\tau,\mathrm{RL}}^\alpha x_n
=\tau^{-\alpha}\Big(h_n^{(1-\alpha)}x_0+(h^{(1-\alpha)}*w)_n\Big).
\tag{1.5}
\]
Equations (1.4)–(1.5) are exact algebraic identities, not approximation statements.

---

## 2. Discrete passivity on a causal convolution algebra

### Theorem 2.1 (discrete work passivity criterion)

Let \(a=(a_n)_{n\ge0}\in\ell^1(\mathbb N_0)\) be real and put \(A(e^{-i\theta})=\sum_{n\ge0}a_ne^{-in\theta}\). The following are equivalent:

1. \(W(a,w):=\sum_n w_n(a*w)_n\ge0\) for every finitely supported real sequence \(w\);
2. \(\Re A(e^{-i\theta})\ge0\) for every \(\theta\in[-\pi,\pi]\).

Moreover, if \(\Re A(e^{-i\theta})>0\) for almost every \(\theta\), then \(W(a,w)>0\) for every nonzero finitely supported real \(w\).

More precisely, under either condition,
\[
W(a,w)=\frac1{2\pi}\int_{-\pi}^{\pi}
\Re A(e^{-i\theta})\,|\widehat w(\theta)|^2\,d\theta .
\tag{2.1}
\]

**Proof.** Since \(w\) has finite support, extend it by zero. Let \(m:=a*w\) (causal). With \(\widehat w(\theta)=\sum_nw_ne^{-in\theta}\),
\[
\widehat m(\theta)
=\sum_n\sum_{j=0}^na_jw_{n-j}e^{-in\theta}
=\Big(\sum_{j\ge0}a_je^{-ij\theta}\Big)\widehat w(\theta)
=A(e^{-i\theta})\widehat w(\theta).
\]
Parseval's formula (or direct multiplication of finite sums and limit, since \(a\in\ell^1\)) yields
\[
W(a,w)=\sum_nm_n\overline{w_n}
=\frac1{2\pi}\int_{-\pi}^{\pi}\widehat m(\theta)\overline{\widehat w(\theta)}\,d\theta .
\]
The left side is real, so taking the real part gives (2.1), because \(\overline{\widehat w}\widehat w=|\widehat w|^2\) and the imaginary part of the integrand has zero integral (or simply the real part of the whole integral equals the integral of the real part).

Condition 2 trivially implies condition 1 by (2.1). Conversely, suppose \(\Re A(e^{-i\theta_0})<0\) at some \(\theta_0\). By continuity of \(A\), it is negative on an open interval. Since \(a\) is real, \(\Re A(e^{-i\theta})\) is even, so there is an even nonnegative smooth bump function \(p\) supported in the negative set with \(\int\Re A(e^{-i\theta})|p(\theta)|^2\,d\theta<0\). Approximate \(p\) uniformly by an even real trigonometric (cosine) polynomial \(q(\theta)=\sum_{n=-N}^N c_ne^{-in\theta}\) with \(c_{-n}=c_n\in\mathbb R\). Shift the coefficients into nonnegative indices by setting \(w_{n+N}:=c_n\) for \(|n|\le N\) and \(w_k:=0\) otherwise; then \(w_k\in\mathbb R\), the support is contained in \(\{0,\dots,2N\}\), and
\[
\widehat w(\theta)=\sum_{n=-N}^N c_ne^{-i(n+N)\theta}
=e^{-iN\theta}q(\theta),\qquad |\widehat w(\theta)|^2=|q(\theta)|^2.
\]
For \(N\) large, (2.1), applied to this \(w\) and to the approximation \(q\) of \(p\), gives \(W(a,w)<0\). This proves \(1\Rightarrow2\).

For the strict assertion: if \(\Re A\ge0\) a.e. and \(W(a,w)=0\) for some finitely supported \(w\), then (2.1) forces \((\Re A)|\widehat w|^2=0\) a.e. Since \(\widehat w\) is a nonzero analytic polynomial, it vanishes on at most finitely many points; hence \(\Re A=0\) a.e. If \(\Re A>0\) a.e. (e.g. except on a null set), this forces \(w=0\). \(\square\)

### Corollary 2.2 (matrix/Onsager version)

Let \(a_j\in\mathbb R^{r\times r}\), \(\sum_j\|a_j\|<\infty\), and \(K(\theta):=\sum_{j\ge0}a_je^{-ij\theta}\). For vector inputs \(w_n\in\mathbb R^r\),
\[
W(a,w):=\sum_n w_n^\top(a*w)_n\ge0\quad\forall w\in c_{00}(\mathbb N_0;\mathbb R^r)
\]
if and only if the Hermitian part
\[
H_K(\theta):=\frac12\big(K(\theta)+K(\theta)^*\big)\succeq0
\qquad\forall\theta .
\]
Indeed Parseval gives
\[
W(a,w)=\frac1{2\pi}\int_{-\pi}^{\pi}
\widehat w(\theta)^*H_K(\theta)\widehat w(\theta)\,d\theta.
\]
Thus passivity constrains only the Hermitian part. The skew-Hermitian part is gyroscopic/antisymmetric: it contributes zero to scalar work, so scalar dissipation tests cannot enforce Onsager symmetry of cross-couplings.

---

## 3. The discrete fractional damper is strictly passive

Throughout this section \(0<\alpha<1\), \(\beta:=1-\alpha\in(0,1)\), and \(\tau>0\) is fixed.

### Theorem 3.1 (discrete Sonine damper passivity)

Let \(h^{(\beta)}\) be as in Section 1.

1. For every finitely supported real sequence \(w=(w_n)_{n\ge0}\),
   \[
   \sum_{n\ge0}w_n(h^{(\beta)}*w)_n
   \ \ge\ \frac12\sum_{n\ge0}w_n^2 .
   \tag{3.1}
   \]
2. Consequently, for every \(c>0\), the Caputo work over any horizon,
   \[
   W_N^{\mathrm{dam}}:=c\tau^{-\alpha}
   \sum_{n=1}^{N}w_n(h^{(\beta)}*w)_n,
   \qquad w_0=0,
   \]
   satisfies \(W_N^{\mathrm{dam}}\ge \frac12c\tau^{-\alpha}\sum_{n=1}^Nw_n^2>0\) whenever \(w_1,\dots,w_N\) are not all zero.
3. The boundary symbol on the unit circle satisfies, for \(0<\theta<2\pi\),
   \[
   \Re(1-e^{i\theta})^{-\beta}
   =[2\sin(\theta/2)]^{-\beta}
     \cos\!\Big(\beta\big(\frac\pi2-\frac{\theta}{2}\big)\Big)>0.
   \tag{3.2}
   \]
   In particular, the frequency-domain criterion of Theorem 2.1 is satisfied; the singularity at \(\theta=0\) is integrable because \(\beta<1\).

**Proof of (1).** The key identity is the Beta integral. Define the positive probability measure on \((0,1)\)
\[
\mu_\beta(d\lambda)
:=\frac{\lambda^{\beta-1}(1-\lambda)^{-\beta}}
       {\Gamma(\beta)\Gamma(1-\beta)}\,d\lambda .
\]
It is a probability measure because \(\int_0^1\lambda^{\beta-1}(1-\lambda)^{-\beta}d\lambda
=\Gamma(\beta)\Gamma(1-\beta)\). For \(n\ge0\),
\[
\int_0^1\lambda^n\,\mu_\beta(d\lambda)
=\frac{B(n+\beta,1-\beta)}
       {\Gamma(\beta)\Gamma(1-\beta)}
=\frac{\Gamma(n+\beta)\Gamma(1-\beta)}
       {\Gamma(n+1)\Gamma(\beta)\Gamma(1-\beta)}
=h_n^{(\beta)}.
\tag{3.3}
\]
For every \(\lambda\in(0,1)\), define \(y_{n,\lambda}\) recursively by
\[
y_{n,\lambda}:=\lambda y_{n-1,\lambda}+w_n,\qquad y_{-1,\lambda}:=0.
\]
Then \(y_{n,\lambda}=\sum_{j=0}^n\lambda^jw_{n-j}\) and, by (3.3) and Fubini for finite sums,
\[
(h^{(\beta)}*w)_n=\int_0^1y_{n,\lambda}\,\mu_\beta(d\lambda).
\tag{3.4}
\]
For each fixed \(\lambda\),
\[
\begin{aligned}
y_{n,\lambda}w_n
&=y_{n,\lambda}(y_{n,\lambda}-\lambda y_{n-1,\lambda})
=\frac12\Big(y_{n,\lambda}^2-\lambda^2y_{n-1,\lambda}^2+w_n^2\Big)\\
&=\frac12\Big(y_{n,\lambda}^2-y_{n-1,\lambda}^2\Big)
  +\frac12(1-\lambda^2)y_{n-1,\lambda}^2
  +\frac12w_n^2 .
\end{aligned}
\tag{3.5}
\]
Summing \(n=0,\dots,N\) (with \(y_{-1,\lambda}=0\)) telescopes and gives
\[
\sum_{n=0}^Ny_{n,\lambda}w_n
=\frac12y_{N,\lambda}^2
+\frac12\sum_{n=0}^{N}(1-\lambda^2)y_{n-1,\lambda}^2
+\frac12\sum_{n=0}^{N}w_n^2
\ \ge\ \frac12\sum_{n=0}^{N}w_n^2 .
\tag{3.6}
\]
Letting \(N\) exceed the support of \(w\), integrating (3.6) against \(\mu_\beta\) and using (3.4) yields (3.1). \(\square\)

**Proof of (3).** For \(\theta\in(0,2\pi)\),
\[
1-e^{i\theta}
=2\sin(\theta/2)e^{i(\theta/2-\pi/2)} .
\]
Raising to the power \(-\beta\),
\[
(1-e^{i\theta})^{-\beta}
=[2\sin(\theta/2)]^{-\beta}
e^{-i\beta(\theta/2-\pi/2)} .
\]
The phase is \(\beta(\pi/2-\theta/2)\in(-\beta\pi/2,\beta\pi/2)\subset(-\pi/2,\pi/2)\), so its cosine is positive. This gives (3.2). (The same positivity also follows by writing \((1-e^{i\theta})^{-\beta}\) as the integral of the positive-real discrete filter symbols \((1-\lambda e^{i\theta})^{-1}\) against \(\mu_\beta\).) \(\square\)

### Corollary 3.2 (exact failure of the naive Riemann–Liouville boundary convention)

Let \(x_0\in\mathbb R\) and \(w_n=x_n-x_{n-1}\) for \(n\ge1\), \(w_0=0\). Then (1.4)–(1.5) imply the exact decomposition
\[
D_{\tau,\mathrm{RL}}^\alpha x
=D_{\tau,C}^\alpha x+x_0\,\tau^{-\alpha}h^{(1-\alpha)}
\tag{3.7}
\]
as sequences. Therefore the work of the RL force on the increments is
\[
\begin{aligned}
\sum_{n=1}^N \big(D_{\tau,\mathrm{RL}}^\alpha x_n\big)w_n
&=\sum_{n=1}^N\big(D_{\tau,C}^\alpha x_n\big)w_n
+x_0\tau^{-\alpha}\sum_{n=1}^N h_n^{(1-\alpha)}w_n .
\end{aligned}
\tag{3.8}
\]
The first term on the right is nonnegative by Theorem 3.1. The second is a boundary cross-term that can have either sign and can be made arbitrarily negative relative to the motion by choosing \(x_0\) large with the opposite sign to \(\sum h_n^{(1-\alpha)}w_n\). Thus RL data at a nonzero initial displacement require an initial boundary/jump memory convention; without it the damper is not passive from that state.

**Frequency-domain continuum limit.** The transfer from the sampled velocity \(v_n\) (with \(w_n=\tau v_n\)) to the damper force is
\[
H_{\tau,c}(\omega)
:=c\tau^{1-\alpha}\sum_{n\ge0}h_n^{(\beta)}e^{-in\omega\tau}
=c\tau^{1-\alpha}(1-e^{-i\omega\tau})^{-\beta}
\]
for \(|\omega\tau|<2\pi\) initially, with analytic continuation/unit-circle boundary. For every fixed real \(\omega\ne0\),
\[
1-e^{-i\omega\tau}=i\omega\tau+O(\tau^2)
\]
as \(\tau\downarrow0\), hence using \(\beta=1-\alpha\),
\[
H_{\tau,c}(\omega)\longrightarrow c\,(i\omega)^{-\beta}
=c\,(i\omega)^{-(1-\alpha)} .
\tag{3.9}
\]
The right side is the Fourier multiplier of the continuous fractional integral \(c\,I_{0+}^{1-\alpha}v\), i.e. of \(c\,{}^{C}D_{0+}^{\alpha}x\) with zero prehistory, and its real part is \(c|\omega|^{-\beta}\cos(\pi\beta/2)>0\). Thus the discrete damper has the correct continuous passive symbol in the small-step/fixed-frequency limit. This is a linear constitutive limit only; convergence of the nonlinear set-valued scheme in §5 is left open in §7.1.

---

## 4. Explicit counterexamples to naive discretizations

Throughout this section take \(\tau=1\), \(c=1\) unless stated otherwise; restoring \(\tau,c\) multiplies every work value by \(c\tau^{-\alpha}\).

### 4.1 Explicit lagging of the instantaneous term creates energy

The damper force in (1.4) is
\[
f_n=\sum_{j=0}^n h_j^{(\beta)}w_{n-j}.
\]
A common explicit implementation uses only already computed history, \(\tilde f_n:=\sum_{j=1}^n h_j^{(\beta)}w_{n-j}\), omitting the current coefficient \(h_0^{(\beta)}=1\).

Take \(\alpha=1/2\), \(\beta=1/2\), \(h_0^{(\beta)}=1\), \(h_1^{(\beta)}=1/2\), and the path
\[
x_0=0,\qquad x_1=1,\qquad x_2=0
\]
(so \(w_1=1,w_2=-1\)). The full force is
\[
f_1=1,\qquad f_2=-1+\tfrac12=-\tfrac12,
\]
with work
\[
w_1f_1+w_2f_2=1\cdot1+(-1)\cdot(-\tfrac12)=\frac32>0 .
\]
The lagged force is
\[
\tilde f_1=0,\qquad \tilde f_2=\tfrac12,
\]
with work
\[
w_1\tilde f_1+w_2\tilde f_2=0+(-1)\cdot\tfrac12=-\frac12<0 .
\]
Thus an explicit lagged fractional damper injects energy on a simple out-and-back motion. The current term \(h_0^{(\beta)}w_n=w_n\) is not a lower-order correction; it is essential for passivity.

### 4.2 Naive RL initial boundary: negative work at nonzero initial displacement

Take \(\alpha=1/2\) and the path
\[
x_0=20,\qquad x_1=19,\qquad x_2=20,
\]
so \(w_1=-1,w_2=1\). The GL weights are \(d_0=1,d_1=-1/2,d_2=-1/8\). The RL force (1.2) is
\[
D_{\mathrm{RL}}x_1=19-\tfrac12\cdot20=9,\qquad
D_{\mathrm{RL}}x_2=20-\tfrac12\cdot19-\tfrac18\cdot20=8.
\]
Hence its work is
\[
(-1)\cdot9+1\cdot8=-1<0.
\]
For the Caputo derivative (1.3), \(x_n-x_0=(0,-1,0)\), so
\[
D_Cx_1=-1,\qquad D_Cx_2=0-\tfrac12(-1)=\tfrac12,
\]
and the work is
\[
(-1)\cdot(-1)+1\cdot\tfrac12=\frac32>0 .
\]
The discrepancy is exactly the boundary term \(-10+7.5=-2.5\) in (3.8): RL work \(=1.5-2.5=-1\). This is a concrete instance of Corollary 3.2.

### 4.3 Positive truncated memory coefficients do not imply passivity

Let \(\alpha=1/20\), so \(\beta=19/20\). The first three Sonine coefficients are
\[
h_0^{(\beta)}=1,\qquad
h_1^{(\beta)}=\frac{19}{20},\qquad
h_2^{(\beta)}
=\frac{19}{20}\cdot\frac{39}{40}=\frac{741}{800}.
\tag{4.1}
\]
Consider the truncated damper that keeps only \(j=0,1,2\):
\[
f_n^{(2)}:=w_n+\frac{19}{20}w_{n-1}+\frac{741}{800}w_{n-2},
\]
with \(w_k=0\) for \(k<0\). Its symbol is
\[
A_2(e^{-i\theta})=1+\frac{19}{20}e^{-i\theta}
+\frac{741}{800}e^{-2i\theta}.
\]
Putting \(x=\cos\theta\),
\[
\Re A_2(e^{-i\theta})
=1+\frac{19}{20}x+\frac{741}{800}(2x^2-1)
=\frac{59+760x+1482x^2}{800}.
\tag{4.2}
\]
At \(x=-1/4\),
\[
\Re A_2=\frac{59-190+1482/16}{800}
=\frac{-307/8}{800}
=-\frac{307}{6400}<0.
\tag{4.3}
\]
Thus, by Theorem 2.1, some finite input has negative work. An explicit integer input is
\[
\begin{aligned}
(w_0,w_1,\dots,w_{16})
=(0,&-7,6,9,-15,-3,20,-8,-17,17,8,-20,3,15,-9,-6,7).
\end{aligned}
\tag{4.4}
\]
A direct exact-fraction computation gives
\[
\sum_{n=0}^{16}w_n f_n^{(2)}=-\frac{72}{25}<0.
\tag{4.5}
\]
This is checked in `verify_discrete_friction.py`. Therefore the naive statement “all retained discrete weights are positive, hence the truncated damper is dissipative” is false. The tail is not a small correction to passivity: it is needed to keep the real part of the symbol nonnegative.

**Passive finite-memory correction.** The quadratic in (4.2) has its global minimum on \([-1,1]\) at \(x=-10/39\), with value
\[
\min_{[-1,1]}\Re A_2
=\frac{59}{800}-\frac{19}{156}
=-\frac{1499}{31200}.
\tag{4.6}
\]
Hence adding an instantaneous coefficient \(\delta\ge1499/31200\) to \(h_0^{(\beta)}\), i.e. replacing \(1\) by \(1+\delta\) in (4.1), makes \(\Re A_2\ge0\) on the unit circle. By Theorem 2.1 the resulting finite-memory kernel is passive. If \(\delta>1499/31200\) its real part is strictly positive for every \(\theta\); at \(\delta=1499/31200\) it is nonnegative and vanishes only when \(\cos\theta=-10/39\), which is a null set in \(\theta\). In either case every nonzero finite input has strictly positive work by the strict assertion of Theorem 2.1.

**Summary table (all at \(\tau=c=1\)).**

| Discretization | Parameters/path | Work | Verdict |
|---|---|---:|---|
| Full Caputo GL Sonine kernel | \(\alpha=\frac12,\ x=(0,1,0)\) | \(3/2\) | passive |
| Explicit lag (omit current \(j=0\)) | same path | \(-1/2\) | injects energy |
| RL at nonzero initial displacement | \(x_0=20,x_1=19,x_2=20\) | \(-1\) | boundary violation |
| Caputo on same path | same path | \(3/2\) | passive |
| Positive truncation \(L=2\), \(\alpha=\frac1{20}\) | input (4.4) | \(-72/25\) | non-passive |

---

## 5. Energy-stable implicit time stepping with dry Coulomb friction

We now couple the passive fractional damper to a mechanical oscillator with set-valued dry friction and prove unconditional discrete energy stability.

### 5.1 The scheme

Let \(m>0\), \(k\ge0\), \(c>0\), \(\mu\ge0\), \(\tau>0\), and let \(x_0,v_0\in\mathbb R\) be given initial displacement and velocity. For \(n\ge1\) solve for \((x_n,v_n,\xi_n)\) the discrete inclusion
\[
\begin{cases}
x_n=x_{n-1}+\tau v_n,\\[1mm]
\displaystyle
m\frac{v_n-v_{n-1}}{\tau}+k x_n+cD_{\tau,C}^{\alpha}x_n+\xi_n=g_n,\\[2mm]
\xi_n\in\mu\,\operatorname{Sign}(v_n),
\end{cases}
\tag{5.1}
\]
where \(g_n\) is a prescribed external force and \(D_{\tau,C}^{\alpha}\) is defined by (1.3). This is backward Euler for the momentum equation, an implicit-displacement update, full-memory discretization of the Caputo damper, and an implicit maximal-monotone Coulomb law. No regularization of the set-valued friction is used.

### 5.2 Existence, uniqueness, and explicit return map

Set
\[
w_n:=x_n-x_{n-1}=\tau v_n,\qquad w_0:=0.
\]
Then (1.4) gives \(D_{\tau,C}^{\alpha}x_n=\tau^{-\alpha}[w_n+\sum_{j=1}^{n-1}h_j^{(\beta)}w_{n-j}]\). Define
\[
a_{\tau}:= \frac{m}{\tau^2}+k+c\tau^{-\alpha}>0,
\tag{5.2}
\]
\[
b_n:=-\frac{m}{\tau}v_{n-1}+kx_{n-1}
+c\tau^{-\alpha}\sum_{j=1}^{n-1}h_j^{(\beta)}w_{n-j}-g_n .
\tag{5.3}
\]
Equation (5.1) is equivalent to the scalar inclusion
\[
a_\tau w_n+b_n+\mu\,\operatorname{Sign}(w_n)\ni0 .
\tag{5.4}
\]
(The factor \(\tau>0\) in \(v_n=w_n/\tau\) does not change \(\operatorname{Sign}\).)

**Theorem 5.1 (unique solvability).** For every given past data, equation (5.4) has a unique solution \(w_n\in\mathbb R\), given explicitly by the soft-threshold/return map
\[
w_n=
\begin{cases}
0,&\text{if }|b_n|\le\mu,\\[1mm]
-\dfrac{(|b_n|-\mu)\operatorname{sgn}b_n}{a_\tau},&\text{if }|b_n|>\mu.
\end{cases}
\tag{5.5}
\]
Equivalently, \(w_n=\operatorname{prox}_{(\mu/a_\tau)|\cdot|}(-b_n/a_\tau)\). Then \(v_n=w_n/\tau\), \(x_n=x_{n-1}+w_n\), and \(\xi_n:=-a_\tau w_n-b_n\in\mu\operatorname{Sign}(v_n)\).

**Proof.** Equation (5.4) is the optimality condition for the strictly convex coercive one-dimensional function
\[
\Phi_n(w):=\frac12a_\tau w^2+b_nw+\mu|w|,\qquad w\in\mathbb R.
\]
Because \(a_\tau>0\), \(\Phi_n\) has a unique minimizer. The subdifferential condition
\[
0\in a_\tau w+b_n+\mu\partial|w|
\]
is solved as follows: if \(|b_n|\le\mu\), then \(w=0\) and \(0\in b_n+[-\mu,\mu]\); if \(b_n>\mu\), then \(w=-(b_n-\mu)/a_\tau<0\) and \(0=a_\tau w+b_n-\mu\); if \(b_n<-\mu\), then \(w=(\mu-b_n)/a_\tau>0\) and \(0=a_\tau w+b_n+\mu\). These are precisely the cases of (5.5). \(\square\)

**Remark 5.1 (monotone discrete friction map).** The map \(b\mapsto w_n^*(b)\) defined by (5.5) is continuous, odd, nonincreasing (hence monotone in \(b\)) and Lipschitz with constant \(1/a_\tau\) away from the threshold; at the threshold its derivative jumps by \(1/a_\tau\). It is the exact discrete Coulomb inclusion, not a registration approximation.

### 5.3 Exact energy identity and stability

Define
\[
E_n:=\frac m2v_n^2+\frac k2x_n^2,\qquad n\ge0.
\]
Let \(w_n=x_n-x_{n-1}\) and define the cumulative damper work
\[
W_N^{\mathrm{dam}}:=c\tau^{-\alpha}\sum_{n=1}^{N}w_n(h^{(\beta)}*w)_n
\quad(\text{with }w_0=0).
\tag{5.6}
\]

**Theorem 5.2 (discrete energy identity and bound).** Any sequence solving (5.1) satisfies, for every \(N\ge1\),
\[
\begin{aligned}
E_N
&+\frac m2\sum_{n=1}^{N}(v_n-v_{n-1})^2
+\frac k2\sum_{n=1}^{N}w_n^2
+\mu\sum_{n=1}^{N}|w_n|
+W_N^{\mathrm{dam}} \\
&=E_0+\sum_{n=1}^{N}g_nw_n .
\end{aligned}
\tag{5.7}
\]
Consequently:

1. If \(g_n=0\) for \(1\le n\le N\), then \(E_N\le E_0\), and \(E_N<E_0\) unless \(w_1=\cdots=w_N=0\).
2. If \(k>0\), then for every \(N\),
   \[
   E_N\le E_0+\frac1k\sum_{n=1}^{N}g_n^2 .
   \tag{5.8}
   \]
3. In particular, the scheme is unconditionally stable in the mechanical energy for all \(\tau>0,m>0,k\ge0,c>0,\mu\ge0\); no CFL restriction is needed.

**Proof.** Multiply the second equation/inclusion of (5.1) by \(w_n=\tau v_n\) and use \(x_n-x_{n-1}=w_n\):
\[
m(v_n-v_{n-1})v_n
+ kx_nw_n
+c(D_{\tau,C}^{\alpha}x_n)w_n
+\xi_nw_n
=g_nw_n .
\tag{5.9}
\]
The elementary identities
\[
m(v_n-v_{n-1})v_n
=\frac m2\big(v_n^2-v_{n-1}^2\big)
+\frac m2(v_n-v_{n-1})^2,
\]
\[
kx_nw_n
=\frac k2\big(x_n^2-x_{n-1}^2\big)
+\frac k2w_n^2
\]
and \(\xi_nw_n=\mu|w_n|\) (because \(\xi_n\in\mu\operatorname{Sign}(v_n)\) and \(w_n=\tau v_n\)) are exact. Also, by (1.4), \(c(D_{\tau,C}^\alpha x_n)w_n\) is the \(n\)-th summand in \(W_N^{\mathrm{dam}}\). Summing (5.9) over \(n=1,\dots,N\), the differences \(\frac m2(v_n^2-v_{n-1}^2)\) and \(\frac k2(x_n^2-x_{n-1}^2)\) telescope, yielding (5.7).

By Theorem 3.1(2), \(W_N^{\mathrm{dam}}\ge \frac12c\tau^{-\alpha}\sum_{n=1}^Nw_n^2\ge0\), and the three middle sums in (5.7) are nonnegative. Thus if \(g=0\),
\[
E_N\le E_0.
\]
If \(w_1,\dots,w_N\) are not all zero, then either \(\mu>0\) and \(\mu\sum|w_n|>0\), or \(W_N^{\mathrm{dam}}>0\), so the inequality is strict. For (5.8), use
\[
g_nw_n\le \frac k4w_n^2+\frac1kg_n^2
\]
and absorb \(\frac k4\sum w_n^2\) into the nonnegative term \(\frac k2\sum w_n^2\) in (5.7). \(\square\)

**Remark 5.2 (energy bound is not stepwise monotonicity).** The theorem gives \(E_N\le E_0\) for every horizon \(N\), not \(E_n\le E_{n-1}\) for each \(n\). For the fractional damper, an individual increment \(w_n(h^{(\beta)}*w)_n\) can be negative (e.g. at \(\alpha=1/2\), after \(w_1=1\), choose \(w_2=-0.4\): \(f_2=w_2+0.5=0.1\), so \(w_2f_2=-0.04\)), although the cumulative work remains positive. This is genuine memory storage/release and is why a cumulative (not one-step) passivity condition is the correct discrete thermodynamic constraint.

---

## 6. Finite memory states, modal storage, and the Beta mixture

The preceding section used the cumulative work criterion. For kernels realized by finitely many leaky integrators one obtains an explicit positive storage function at every step, which is the discrete analogue of internal-variable free energy.

### Proposition 6.1 (finite modal filter storage)

Let \(r\in\mathbb N\), \(a_j\ge0\), \(\lambda_j\in[0,1)\) for \(j=1,\dots,r\), and assume not all \(a_j\) vanish. Given a real input sequence \((w_n)_{n\ge0}\) with the zero initial value \(w_0=0\), define memory states
\[
y_{n,j}:=\lambda_jy_{n-1,j}+w_n,\qquad y_{-1,j}:=0,
\tag{6.1}
\]
so in particular \(y_{0,j}=0\) and \(\mathcal E_0=0\). Define output
\[
f_n:=\sum_{j=1}^ra_jy_{n,j}.
\tag{6.2}
\]
Then its impulse response is \(r_0=\sum a_j\), \(r_m=\sum a_j\lambda_j^m\) (\(m\ge1\)), so \(f=(r*w)\). With
\[
\mathcal E_n:=\frac12\sum_{j=1}^ra_jy_{n,j}^2\ge0,
\qquad A:=\sum_{j=1}^ra_j,
\]
one has the exact local balance (for every \(n\ge1\))
\[
f_nw_n
=(\mathcal E_n-\mathcal E_{n-1})
+\frac12\sum_{j=1}^ra_j(1-\lambda_j^2)y_{n-1,j}^2
+\frac A2 w_n^2 .
\tag{6.3}
\]
Consequently, for every finite horizon \(N\ge1\), using \(w_0=0\) and \(\mathcal E_0=0\),
\[
\sum_{n=1}^Nf_nw_n
=\mathcal E_N
+\frac12\sum_{n=1}^N\sum_{j=1}^ra_j(1-\lambda_j^2)y_{n-1,j}^2
+\frac A2\sum_{n=1}^Nw_n^2\ \ge0.
\tag{6.4}
\]
Thus every nonnegative finite mixture of leaky integrators with \(\lambda_j\in[0,1)\) is a strictly passive discrete memory element with explicit storage \(\mathcal E_n\).

**Proof.** From (6.1), \(w_n=y_{n,j}-\lambda_jy_{n-1,j}\). Therefore
\[
\begin{aligned}
y_{n,j}w_n
&=y_{n,j}^2-\lambda_jy_{n,j}y_{n-1,j}\\
&=\frac12\big(y_{n,j}^2-y_{n-1,j}^2\big)
 +\frac12(1-\lambda_j^2)y_{n-1,j}^2
 +\frac12w_n^2 .
\end{aligned}
\]
Multiplying by \(a_j\) and summing over \(j\) gives (6.3); summing over \(n\) gives (6.4). \(\square\)

### Corollary 6.2 (Beta-mixture interpretation of the fractional damper)

The measure \(\mu_\beta\) in (3.3) is the Beta\((\beta,1-\beta)\) law on \((0,1)\), and \(h_n^{(\beta)}=\int_0^1\lambda^n\mu_\beta(d\lambda)\). Thus the discrete fractional damper is the continuous positive mixture of leaky filters (6.1) with \(\lambda\in(0,1)\). Integrating (3.6) over \(\mu_\beta\) not only proves passivity but gives the uniform coercive bound (3.1), with the same factor \(1/2\) as in the finite-modal identity (6.4) (there \(A=1\) corresponds to \(h_0=1\)).

This also explains why replacing the continuous Beta mixture by an arbitrary positive finite truncation can fail: positivity of the first few moments does not preserve the positive-real/Fourier positivity of the mixture symbol.

---

## 7. What remains open

1. **Convergence of the nonlinear scheme.** We proved exact algebraic identities and unconditional energy stability for every step size, but did not prove convergence of \((x_n,v_n)\) as \(\tau\to0\) to a solution of a continuous-time Caputo inclusion. Doing so requires compactness and consistency for set-valued Coulomb friction plus weak convergence of the Caputo history; this is left open here.
2. **Long-time asymptotic decay.** The energy identity gives \(E_N\le E_0\), but the local increment of fractional damper work can be negative. Whether \(E_N\to0\) for \(g=0\), and at what rate, is not proved by the present bounds (except in the integer-order limit \(\alpha=1\) with \(\mu=0\), where standard geometric decay holds).
3. **Complete storage classification.** Theorem 2.1 characterizes passivity of the cumulative work. Existence of a positive internal storage realizing every positive-real discrete convolution kernel (a discrete KYP/state-space theorem in infinite dimensions) was only proved explicitly for finite modal filters (Proposition 6.1) and the Beta mixture. A general constructive storage for arbitrary positive-real kernels remains open.
4. **Nonmonotone friction laws.** Theorem 5.1 uses maximal monotonicity of Coulomb friction. Stribeck laws with negative slope or rate-and-state memory can yield multiple solutions or nonunique updates; the energy identity still holds for each solution, but uniqueness and selection require additional hypotheses.
5. **Higher orders \(\alpha>1\).** The Beta-mixture proof and the phase positivity use \(0<\alpha<1\). For fractional inertia terms of order \(\alpha\in(1,2)\), the real part of the unit-circle symbol changes sign; the corresponding discrete thermodynamic admissibility and free-energy structure are separate problems.
6. **Sharp finite-memory approximation.** The correction \(\delta=1499/31200\) restores passivity but changes the model. How to choose finite memory/state approximations preserving both positive realness and optimal accuracy (e.g. via positive-real rational approximation or sum-of-exponentials with certified phase error) is left open.

---

## 8. Verification files

- `verify_discrete_friction.py` checks: generating identities of \(h^{(\alpha)}\) and \(d^{(\alpha)}\); positivity of the symbol (3.2) on a grid; the exact rational counterexamples of Section 4; the truncated symbol minimum and corrected coefficient; the implicit scheme's soft-threshold update and energy identity over a numerical trajectory; and the modal storage identity (6.3)–(6.4).
- `verify_output.txt` contains the saved output.
