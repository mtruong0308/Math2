# Two-term small-time asymptotics of the antipodal fractional heat kernel on $\mathbb S^1$ for $1<s<2$

**Member:** `m5` (swarm `smy53rnyl`), direction `d9`.
**Files:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. What is settled

Let \(\mathbb S^1=\mathbb R/2\pi\mathbb Z\). For \(s>0\), \(t>0\), and \(z\in\mathbb R\), let
\[
k_s(t,z):=\frac1{2\pi}\sum_{m\in\mathbb Z}e^{-t|m|^{2s}}e^{imz}
\tag{0.1}
\]
be the integral kernel of the spectral fractional heat semigroup on \(\mathbb S^1\).

The accepted report `results/fractional_pde_findings_iii/swarm_smy52eqrp_m5/report.md` proved, for every \(1<s<2\),
\[
k_s(t,\pi)=-K_1(s)\,t+o(t)\qquad(t\downarrow0),
\tag{0.2}
\]
where
\[
K_1(s):=\frac{2\Gamma(2s+1)\bigl(-\sin(\pi s)\bigr)}{\pi^{\,2s+2}}
\bigl(1-2^{-2s-1}\bigr)\zeta(2s+1)>0.
\tag{0.3}
\]
That report explicitly listed **the exact second term of the expansion** as not proved (its Section 7).

For \(1<s<2\), define
\[
K_2(s):=
-\frac{\Gamma(4s+1)\sin(2\pi s)}{\pi^{\,4s+2}}
\bigl(1-2^{-4s-1}\bigr)\zeta(4s+1).
\tag{0.4}
\]
Put
\[
m_s:=\bigl\lfloor 4s+2\bigr\rfloor,\qquad
\gamma_s:=\frac{m_s-1-4s}{2s}.
\tag{0.5}
\]
Because \(1<s<2\), one has \(4s+1<m_s\le 4s+2\); in particular \(\gamma_s>0\). (In fact \(0<\gamma_s\le 1/(2s)<1/2\).)

**Theorem 1 (exact second term).** For every \(s\in(1,2)\), as \(t\downarrow0\),
\[
\boxed{\quad
k_s(t,\pi)=-K_1(s)\,t+K_2(s)\,t^2+O_s\!\left(t^{\,2+\gamma_s}\right).
\quad}
\tag{0.6}
\]
The first coefficient \(K_1(s)\) recovers the archived result (0.2); the new content is the explicit second coefficient \(K_2(s)\) and the positive-power remainder.

**Corollary 1 (sign of the quadratic term and special values).**
\[
\begin{cases}
K_2(s)<0,&1<s<\dfrac32,\\[2mm]
K_2\!\left(\dfrac32\right)=0,\\[2mm]
K_2(s)>0,&\dfrac32<s<2,
\end{cases}
\tag{0.7}
\]
and, exactly,
\[
K_2\!\left(\frac54\right)=-\frac1{8\pi},
\qquad
K_2\!\left(\frac32\right)=0,
\qquad
K_2\!\left(\frac74\right)=\frac{17}{32\pi}.
\tag{0.8}
\]
At \(s=\frac32\), \(K_1(\frac32)=\frac1{8\pi}\), and (0.6) gives
\[
k_{3/2}(t,\pi)=-\frac{t}{8\pi}+O\!\left(t^{7/3}\right);
\tag{0.9}
\]
in particular there is no \(t^2\) term at \(s=\frac32\).

The proof is contained in Sections 2--4. Lemma 2 gives a uniform two-term large-argument expansion of the Fourier transform of \(e^{-|\eta|^p}\) for every \(2<p<4\); Poisson summation then transfers it to \(k_s(t,\pi)\).

---

## 1. Setting, archived input, and notation

We use exactly the operator and kernel of the archived report:

* \(\mathbb S^1=\mathbb R/2\pi\mathbb Z\), and \(\Delta_0^s e^{imx}=|m|^{2s}e^{imx}\) for \(m\in\mathbb Z\);
* for \(t>0\), \(k_s(t,\cdot)\) is the smooth kernel (0.1).

Put
\[
p:=2s\in(2,4).
\tag{1.1}
\]
At the antipodal point \(z=\pi\), (0.1) is absolutely convergent and
\[
k_s(t,\pi)=\frac1{2\pi}\left(1+2\sum_{m=1}^{\infty}(-1)^m e^{-tm^{2s}}\right).
\tag{1.2}
\]
The archived report proved (0.2)--(0.3) and left the exact second term open. We use (0.1) and (0.2)--(0.3) only as archived input/context; the second coefficient and the strengthened remainder are proved below.

---

## 2. Classical facts used

The following standard facts are the only external inputs. They are separated again in `sources.md`.

* **(C1) Poisson summation.** With \(\widehat h(y):=\frac1{2\pi}\int_{\mathbb R}h(\xi)e^{-iy\xi}\,d\xi\), if \(h,\widehat h\in L^1(\mathbb R)\), then
  \[
  \sum_{m\in\mathbb Z}h(m)=2\pi\sum_{n\in\mathbb Z}\widehat h(2\pi n).
  \tag{2.1}
  \]
* **(C2) Exponential Gamma identity.** For \(q>-1\),
  \[
  \int_0^\infty \eta^q e^{-z\eta}\,d\eta=\Gamma(q+1)z^{-q-1}\qquad(\operatorname{Re}z>0),
  \tag{2.2}
  \]
  and its analytic continuation to \(z=iz_0\) in the Fourier endpoint lemma below.
* **(C3) Flat Fourier--Watson endpoint lemma.** Let \(q>-1\), let \(\omega\in C_c^\infty([0,\infty))\), and suppose \(\omega\equiv1\) in a neighborhood of \(0\). Then, as \(z\to+\infty\),
  \[
  \int_0^\infty \eta^q\omega(\eta)e^{-iz\eta}\,d\eta
  =\Gamma(q+1)(iz)^{-q-1}+O_N\!\left(z^{-N}\right)
  \qquad\text{for every }N\ge1.
  \tag{2.3}
  \]
  Indeed, the standard endpoint expansion has coefficients \(\omega^{(j)}(0)/j!\,\Gamma(q+j+1)(iz)^{-q-j-1}\); all derivatives \(\omega^{(j)}(0)\) with \(j\ge1\) vanish here, and the remainder can be improved arbitrarily because \(\omega\) is smooth and compactly supported away from the endpoint. (See Erdelyi, *Asymptotic Expansions*, Ch. 2, or Bleistein--Handelsman, *Asymptotic Expansions of Integrals*, Ch. 6.)
* **(C4) Fourier decay and integration by parts.** If \(g\in C_c^\infty(\mathbb R)\), then its Fourier transform is \(O(|z|^{-N})\) for every \(N\). If \(g\) is compactly supported and \(m\)-times differentiable with locally integrable \(m\)-th derivative and all boundary terms at the singular endpoint vanishing up to order \(m-1\), then \(m\) integrations by parts give \(O(|z|^{-m})\).
* **(C5) Elementary special-function facts.** For \(q>1\),
  \[
  \sum_{n=1}^\infty (2n-1)^{-q}=(1-2^{-q})\zeta(q),
  \tag{2.4}
  \]
  \(\Gamma(r)>0\) for \(r>0\), and \(\zeta(q)>0\) for \(q>1\).

---

## 3. A second-order Fourier-transform lemma

For \(2<p<4\) and \(z\in\mathbb R\), define
\[
\Phi_p(z):=\frac1{2\pi}\int_{\mathbb R}e^{-|\eta|^p}e^{-iz\eta}\,d\eta .
\tag{3.1}
\]
Then \(\Phi_p\) is continuous, real and even.

**Lemma 2 (two-term large-argument expansion).** Let \(2<p<4\), put
\[
m_p:=\bigl\lfloor 2p+2\bigr\rfloor,
\tag{3.2}
\]
and define
\[
a_p:=\frac{\Gamma(p+1)\sin(\pi p/2)}{\pi},\qquad
b_p:=-\frac{\Gamma(2p+1)\sin(\pi p)}{2\pi}.
\tag{3.3}
\]
Then \(a_p<0\), and there exists \(C_p<\infty\) such that, for every \(|z|\ge1\),
\[
\Phi_p(z)
=a_p\,|z|^{-(p+1)}
+b_p\,|z|^{-(2p+1)}
+R_p(z),
\qquad
|R_p(z)|\le C_p\,|z|^{-m_p}.
\tag{3.4}
\]
In particular,
\[
\Phi_p(z)
=-\frac{\Gamma(p+1)\bigl(-\sin(\pi p/2)\bigr)}{\pi}\,|z|^{-(p+1)}
-\frac{\Gamma(2p+1)\sin(\pi p)}{2\pi}\,|z|^{-(2p+1)}
+O_p\!\left(|z|^{-m_p}\right).
\tag{3.5}
\]

### Proof of Lemma 2

Choose an even cutoff \(\varphi\in C_c^\infty(\mathbb R)\) with \(0\le\varphi\le1\), \(\varphi=1\) on \([-1,1]\), and \(\varphi=0\) for \(|\eta|\ge2\). Write
\[
e^{-|\eta|^p}=\varphi(\eta)e^{-|\eta|^p}+\bigl(1-\varphi(\eta)\bigr)e^{-|\eta|^p}.
\tag{3.6}
\]
The second function is \(C^\infty\) at \(0\) (because \(1-\varphi\) vanishes on a neighborhood of \(0\)) and decays faster than any polynomial at infinity; hence it is Schwartz and its Fourier transform is \(O(|z|^{-N})\) for every \(N\).

On \(|\eta|\le2\), put
\[
e^{-|\eta|^p}
=1-|\eta|^p+\frac12|\eta|^{2p}+R_2(\eta).
\tag{3.7}
\]
Near \(0\), \(e^{-u}-1+u-\frac12u^2=\sum_{k\ge3}(-1)^k u^k/k!\), uniformly for small \(u\). Thus
\[
R_2(\eta)=\sum_{k\ge3}\frac{(-1)^k}{k!}\,|\eta|^{kp}
\]
near \(0\), and differentiating term by term (every exponent \(kp-j\) remains positive for \(0\le j\le m_p<3p\)) gives, for \(0\le j\le m_p\),
\[
|R_2^{(j)}(\eta)|\le C_j|\eta|^{3p-j},
\qquad\text{hence}\qquad
|(\varphi R_2)^{(j)}(\eta)|\le C'_j|\eta|^{3p-j}
\quad(|\eta|\le2).
\tag{3.9}
\]
Now
\[
2p+1<m_p\le 2p+2<3p
\tag{3.10}
\]
because \(p>2\) (here \(m_p=\lfloor2p+2\rfloor>2p+1\), \(m_p\le2p+2\), and \(2p+2<3p\)). Thus the exponent \(3p-j\) in (3.9) is positive for \(j\le m_p-1\), so all derivatives of \(\varphi R_2\) of order \(<m_p\) vanish at \(0\); for \(j=m_p\), it is positive and hence integrable near \(0\). Also \(3p-m_p\ge p-2>0\). Consequently \(m_p\) integrations by parts yield
\[
\left|\int_{\mathbb R}\varphi(\eta)R_2(\eta)e^{-iz\eta}\,d\eta\right|
\le C'_p\,|z|^{-m_p}.
\tag{3.11}
\]

It remains to evaluate the two homogeneous terms. For \(a>0\), set
\[
J_a(z):=\int_{\mathbb R}\varphi(\eta)|\eta|^a e^{-iz\eta}\,d\eta.
\tag{3.12}
\]
Because the integrand is even and real,
\[
J_a(z)=2\operatorname{Re}\int_0^\infty \eta^a\varphi(\eta)e^{-iz\eta}\,d\eta
\qquad(z>0).
\tag{3.13}
\]
The half-line amplitude \(\omega:=\varphi|_{[0,\infty)}\) is \(C^\infty\), compactly supported, and equals \(1\) in a neighborhood of \(0\). Apply (2.3) with \(q=a\): for every \(N\ge1\),
\[
\int_0^\infty\eta^a\varphi(\eta)e^{-iz\eta}\,d\eta
=\Gamma(a+1)(iz)^{-a-1}+O_N(z^{-N}).
\tag{3.14}
\]
Since \((iz)^{-a-1}=e^{-i\pi(a+1)/2}z^{-a-1}\), taking real parts gives
\[
\int_0^\infty\eta^a\varphi(\eta)e^{-iz\eta}\,d\eta
=\Gamma(a+1)\cos\!\left(\frac{\pi(a+1)}2\right)z^{-a-1}
+O_N(z^{-N}).
\tag{3.15}
\]
Using \(\cos(\pi(a+1)/2)=-\sin(\pi a/2)\) and (3.13),
\[
J_a(z)
=-2\Gamma(a+1)\sin\!\left(\frac{\pi a}{2}\right)z^{-a-1}
+O_N(z^{-N})
\qquad(z>0).
\tag{3.16}
\]
By evenness, \(J_a(-z)=J_a(z)\), so (3.16) holds for \(|z|\ge1\) with \(|z|^{-a-1}\). We apply it with \(a=p\) and \(a=2p\), taking \(N\ge m_p\).

Inserting (3.7) into the first term of (3.6), and using \(J_p,J_{2p}\), we get
\[
\int_{\mathbb R}\varphi(\eta)e^{-|\eta|^p}e^{-iz\eta}\,d\eta
=\int_{\mathbb R}\varphi(\eta)e^{-iz\eta}\,d\eta
-J_p(z)+\frac12 J_{2p}(z)
+\int_{\mathbb R}\varphi(\eta)R_2(\eta)e^{-iz\eta}\,d\eta.
\tag{3.17}
\]
The first term is Schwartz in \(z\). Combining (3.11), (3.16) with \(a=p,2p\), and the Schwartz terms gives
\[
2\pi\Phi_p(z)
=2\Gamma(p+1)\sin\!\left(\frac{\pi p}{2}\right)|z|^{-(p+1)}
-\Gamma(2p+1)\sin(\pi p)|z|^{-(2p+1)}
+O_p\!\left(|z|^{-m_p}\right).
\tag{3.18}
\]
Dividing by \(2\pi\) yields (3.4). Finally, since \(2<p<4\), one has \(\pi p/2\in(\pi,2\pi)\), so \(\sin(\pi p/2)<0\) and \(a_p<0\). This proves Lemma 2. \(\square\)

---

## 4. Proof of Theorem 1

Fix \(1<s<2\) and put \(p=2s\in(2,4)\). For \(t>0\), set
\[
g_t(\xi):=e^{-t|\xi|^p},\qquad
\widehat g_t(y):=\frac1{2\pi}\int_{\mathbb R}e^{-t|\xi|^p}e^{-iy\xi}\,d\xi.
\tag{4.1}
\]
The change of variables \(\xi=t^{-1/p}\eta\) gives
\[
\widehat g_t(y)=t^{-1/p}\Phi_p\!\left(yt^{-1/p}\right).
\tag{4.2}
\]
Poisson summation (2.1) at \(x=\pi\), exactly as in the archived Poisson representation, yields
\[
k_s(t,\pi)
=\sum_{n\in\mathbb Z}\widehat g_t\!\left((2n-1)\pi\right)
=2\sum_{n=1}^{\infty}\widehat g_t\!\left((2n-1)\pi\right)
=2t^{-1/p}\sum_{n=1}^{\infty}
\Phi_p\!\left((2n-1)\pi t^{-1/p}\right).
\tag{4.3}
\]
(The representation (4.3) is imported from the archive's proof; no new claim is made about it.)

For \(0<t<1\), every argument
\[
z_{n,t}:=(2n-1)\pi t^{-1/p}
\tag{4.4}
\]
satisfies \(z_{n,t}\ge\pi>1\). Apply Lemma 2 uniformly to each term of (4.3):
\[
\Phi_p(z_{n,t})
=a_p z_{n,t}^{-(p+1)}
+b_p z_{n,t}^{-(2p+1)}
+O\!\left(z_{n,t}^{-m_p}\right).
\tag{4.5}
\]
Since \(m_p>2p+1>5>1\), the series of remainders is absolutely summable:
\[
\sum_{n=1}^{\infty}z_{n,t}^{-m_p}
=\pi^{-m_p}t^{m_p/p}\sum_{n=1}^{\infty}(2n-1)^{-m_p}
\le C\,t^{m_p/p}.
\tag{4.6}
\]
Hence, termwise summation in (4.3) is legitimate and gives
\[
\begin{aligned}
k_s(t,\pi)
={}&2a_p\,t^{-1/p}\sum_{n=1}^{\infty}
\left[(2n-1)\pi t^{-1/p}\right]^{-(p+1)} \\
&+2b_p\,t^{-1/p}\sum_{n=1}^{\infty}
\left[(2n-1)\pi t^{-1/p}\right]^{-(2p+1)}
+O\!\left(t^{-1/p}\cdot t^{m_p/p}\right).
\end{aligned}
\tag{4.7}
\]
Using \(p=2s\), the first sum is
\[
2a_p\,\pi^{-(p+1)}t^{\,1}\sum_{n=1}^\infty(2n-1)^{-(p+1)}
=-K_1(s)\,t,
\tag{4.8}
\]
where we used \(a_p=-C_p\), \(C_p>0\), and (2.4). Explicitly,
\[
K_1(s)
=-2a_p\pi^{-(p+1)}(1-2^{-(p+1)})\zeta(p+1)
=\frac{2\Gamma(2s+1)(-\sin(\pi s))}{\pi^{2s+2}}
(1-2^{-2s-1})\zeta(2s+1),
\]
which is exactly (0.3).

The second sum is
\[
2b_p\,\pi^{-(2p+1)}t^2\sum_{n=1}^\infty(2n-1)^{-(2p+1)}
=K_2(s)\,t^2,
\tag{4.9}
\]
because \(2p+1=4s+1\), \(\sin(\pi p)=\sin(2\pi s)\), and
\[
2b_p\,\pi^{-(2p+1)}
=-\frac{\Gamma(2p+1)\sin(\pi p)}{\pi}\,\pi^{-(2p+1)}
=-\frac{\Gamma(4s+1)\sin(2\pi s)}{\pi^{4s+2}}.
\tag{4.10}
\]
Finally, the remainder in (4.7) is
\[
O\!\left(t^{(m_p-1)/p}\right).
\tag{4.11}
\]
Since \(m_p=m_s\) for \(p=2s\), and
\[
\frac{m_p-1}{p}-2
=\frac{m_s-1-4s}{2s}
=\gamma_s>0,
\tag{4.12}
\]
the error is \(O_s(t^{2+\gamma_s})\). Combining (4.7)--(4.12) gives (0.6). This proves Theorem 1. \(\square\)

---

## 5. Corollaries, signs, and exact special values

### 5.1 Sign of \(K_2\)

All factors in (0.4) except \(\sin(2\pi s)\) are positive: \(\Gamma(4s+1)>0\), \(1-2^{-4s-1}>0\), and \(\zeta(4s+1)>0\). Thus
\[
\operatorname{sgn} K_2(s)=-\operatorname{sgn}\bigl(\sin(2\pi s)\bigr).
\]
On \(1<s<2\), \(\sin(2\pi s)\) is positive for \(1<s<3/2\), vanishes at \(s=3/2\), and is negative for \(3/2<s<2\). This proves (0.7).

### 5.2 Exact values

At \(s=\frac54\), we have \(4s+1=6\), \(\sin(2\pi s)=\sin(5\pi/2)=1\), \(\Gamma(6)=120\), \(\zeta(6)=\pi^6/945\), and \(1-2^{-6}=63/64\). Therefore
\[
K_2\!\left(\frac54\right)
=-\frac{120}{\pi^7}\cdot\frac{63}{64}\cdot\frac{\pi^6}{945}
=-\frac{120\cdot63}{64\cdot945\,\pi}
=-\frac1{8\pi}.
\]
At \(s=\frac32\), \(\sin(2\pi s)=\sin(3\pi)=0\), so \(K_2(\frac32)=0\). Also \(1-2^{-7}=127/128\), \(\Gamma(7)=720\), \(\zeta(7)\); the archived computation gives \(K_1(\frac32)=1/(8\pi)\). Equation (0.6) becomes
\[
k_{3/2}(t,\pi)=-\frac{t}{8\pi}+O\!\left(t^{7/3}\right),
\]
because \(m_{3/2}=\lfloor8\rfloor=8\) and \((8-1)/3=7/3\).

At \(s=\frac74\), \(4s+1=8\), \(\sin(2\pi s)=\sin(7\pi/2)=-1\), \(\Gamma(8)=5040\), \(\zeta(8)=\pi^8/9450\), and \(1-2^{-8}=255/256\). Hence
\[
K_2\!\left(\frac74\right)
=\frac{5040}{\pi^9}\cdot\frac{255}{256}\cdot\frac{\pi^8}{9450}
=\frac{5040\cdot255}{256\cdot9450\,\pi}
=\frac{17}{32\pi}.
\]
This proves (0.8)--(0.9).

---

## 6. Numerical verification (`verify.py`, `verify_output.txt`)

`verify.py` is deterministic (fixed precision, fixed parameter grids and fixed truncation thresholds; no randomness) and ends with `ALL CHECKS PASSED`. Its checks are corroborative, not substitutes for the proof. They are:

1. **Algebra and signs.** On a fixed \(s\)-grid in \((1,2)\), checks \(K_1(s)>0\), verifies the sign pattern (0.7), verifies \(K_2(3/2)=0\), and checks the exact values (0.8).
2. **Explicit remainder exponent.** For rational \(s\) across the interval, checks the integer inequalities \(4s+1<m_s\le 4s+2<6s\) underlying (3.10) and \(\gamma_s>0\).
3. **Fourier-transform lemma.** Numerically evaluates \(\Phi_p(z)\) by oscillatory quadrature at selected \((p,z)\) and verifies the two-term formula (3.5) against the one-term and two-term predictions, with the residual decreasing as predicted.
4. **Direct kernel asymptotics.** Evaluates the exact Fourier series (1.2) at small \(t\) for several \(s\in(1,2)\). Truncation is justified by the alternating-series bound: if \(t(M+1)^p\ge100\), then the tail error in \(k_s(t,\pi)\) is at most \(e^{-100}/\pi<10^{-44}\). The script checks that
   \[
   \frac{k_s(t,\pi)+K_1(s)t-K_2(s)t^2}{t^2}\longrightarrow0
   \]
   along the fixed \(t\)-grid, and that subtracting the \(K_2t^2\) term reduces the residual by the expected factor relative to the one-term approximation.
5. **Convergence of the second coefficient.** It checks that the finite-\(t\) estimate \((k_s(t,\pi)+K_1(s)t)/t^2\) approaches \(K_2(s)\) as \(t\downarrow0\), with errors decreasing monotonically along the deterministic grid.

---

## 7. Scope, limitations, and what is not claimed

* **Proved here.** For every \(1<s<2\), the exact second small-time coefficient \(K_2(s)\) at the antipodal point, the positive-power error \(O_s(t^{2+\gamma_s})\), the sign pattern (0.7), the vanishing at \(s=3/2\), and the exact values (0.8).
* **Archived input.** The operator, the kernel definition, the Poisson representation (4.3), and the first coefficient \(K_1\) are archived; they are not claimed as new here.
* **Not proved / not claimed.** The exact third term (for example the third term at \(s=3/2\), where \(K_2=0\)), a full asymptotic series with all remainders, monotonicity or zero structure at large time, non-antipodal \(z\), other ranges of \(s\), or any derivative sign statement. No literature-priority claim is made.
