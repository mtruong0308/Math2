# Full small-time asymptotic series of the fractional heat kernel on $\mathbb S^1$: antipodal coefficients, exact third term at $s=3/2$, and fixed-angle asymptotics

**Member:** `m5` (swarm `smy550zgn`), direction `d2` (PDE4).
**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. Main results

Let \(\mathbb S^1=\mathbb R/2\pi\mathbb Z\). For \(s>0\), \(t>0\) and \(z\in\mathbb R\), let
\[
k_s(t,z):=\frac1{2\pi}\sum_{m\in\mathbb Z}e^{-t|m|^{2s}}e^{imz}
\tag{0.1}
\]
be the integral kernel of the spectral fractional heat semigroup \(e^{-t\Delta_0^s}\) on \(\mathbb S^1\), where \(\Delta_0^s e^{imx}=|m|^{2s}e^{imx}\).

For \(k\ge1\) and \(s>0\), define
\[
A_k(s):=\frac{2(-1)^{k+1}\Gamma(2sk+1)\sin(\pi k s)}
{k!\,\pi^{2sk+2}}
\bigl(1-2^{-(2sk+1)}\bigr)\zeta(2sk+1).
\tag{0.2}
\]
For \(s\in(1,2)\) and \(N\ge1\), put
\[
m_{s,N}:=\lfloor 2sN+2\rfloor,\qquad
\gamma_{N,s}:=\frac{m_{s,N}-1-2sN}{2s}.
\tag{0.3}
\]

**Theorem 1 (full antipodal asymptotic series).** For every \(s\in(1,2)\) and every integer \(N\ge1\), as \(t\downarrow0\),
\[
\boxed{\quad
k_s(t,\pi)=\sum_{k=1}^{N}A_k(s)\,t^k
+O_{s,N}\!\left(t^{\,N+\gamma_{N,s}}\right),
\qquad 0<\gamma_{N,s}\le \frac1{2s}.
\quad}
\tag{0.4}
\]
Consequently,
\[
k_s(t,\pi)\sim\sum_{k=1}^{\infty}A_k(s)\,t^k\qquad(t\downarrow0)
\tag{0.5}
\]
in the Poincare sense: for every \(N\ge1\), the truncation error after \(N\) terms is \(o(t^N)\), and
\[
A_{N+1}(s)=\lim_{t\downarrow0}
\frac{k_s(t,\pi)-\sum_{k=1}^{N}A_k(s)t^k}{t^{N+1}}.
\tag{0.6}
\]
The first two coefficients recover the archived results:
\[
A_1(s)=-K_1^{\mathrm{arch}}(s)
=-\frac{2\Gamma(2s+1)(-\sin\pi s)}{\pi^{2s+2}}
\bigl(1-2^{-2s-1}\bigr)\zeta(2s+1),
\]
\[
A_2(s)=K_2^{\mathrm{arch}}(s)
=-\frac{\Gamma(4s+1)\sin(2\pi s)}{\pi^{4s+2}}
\bigl(1-2^{-4s-1}\bigr)\zeta(4s+1).
\]
All coefficients \(A_k(s)\) for \(k\ge3\), and the all-orders remainder in (0.4), are new here.

**Corollary 1 (third term at \(s=3/2\), exact odd series).** At \(s=\frac32\),
\[
A_1\!\left(\tfrac32\right)=-\frac1{8\pi},\qquad
A_2\!\left(\tfrac32\right)=0,\qquad
A_3\!\left(\tfrac32\right)=\frac{31}{24\pi}.
\tag{0.7}
\]
More generally, \(A_{2j}(\frac32)=0\) for every \(j\ge1\), and for every \(j\ge0\),
\[
A_{2j+1}\!\left(\tfrac32\right)
=\frac{2(-1)^{j+1}\Gamma(6j+4)}
{(2j+1)!\,\pi^{6j+5}}
\bigl(1-2^{-(6j+4)}\bigr)\zeta(6j+4).
\tag{0.8}
\]
In particular the nonzero coefficients at \(s=\frac32\) alternate in sign, and
\[
\boxed{\quad
k_{3/2}(t,\pi)=-\frac{t}{8\pi}+\frac{31\,t^3}{24\pi}
+O\!\left(t^{10/3}\right).
\quad}
\tag{0.9}
\]
The next coefficients are
\[
A_4\!\left(\tfrac32\right)=0,\qquad
A_5\!\left(\tfrac32\right)=-\frac{929569}{3840\pi},
\tag{0.10}
\]
so the beginning of the formal series is
\[
k_{3/2}(t,\pi)\sim
-\frac{t}{8\pi}+\frac{31t^3}{24\pi}
-\frac{929569\,t^5}{3840\pi}+\cdots .
\tag{0.11}
\]

**Corollary 2 (signs and zeros of the coefficients).** For \(s\in(1,2)\) and \(k\ge1\),
\[
\operatorname{sgn}A_k(s)=\operatorname{sgn}\bigl((-1)^{k+1}\sin(\pi k s)\bigr)
\quad\text{whenever }A_k(s)\ne0,
\tag{0.12}
\]
and
\[
A_k(s)=0\iff ks\in\mathbb Z
\iff s=\frac{m}{k}\ \text{for some integer }m\ \text{with }k<m<2k.
\tag{0.13}
\]
For example \(A_3(4/3)=A_3(5/3)=0\), and \(A_k(3/2)=0\) for all even \(k\).

**Theorem 2 (fixed-angle non-antipodal asymptotic series).** Fix \(z\in(0,2\pi)\) and put
\[
a_{p,k}:=\frac{(-1)^{k+1}\Gamma(kp+1)\sin(\pi kp/2)}{\pi k!},
\qquad
\widetilde A_k(s,z):=a_{2s,k}\sum_{n\in\mathbb Z}|2\pi n-z|^{-(2sk+1)}.
\tag{0.14}
\]
For every \(s\in(1,2)\) and \(N\ge1\), as \(t\downarrow0\),
\[
\boxed{\quad
k_s(t,z)=\sum_{k=1}^{N}\widetilde A_k(s,z)\,t^k
+O_{s,N,z}\!\left(t^{\,N+\gamma_{N,s}}\right),
\quad}
\tag{0.15}
\]
with the same exponent \(\gamma_{N,s}\) as in (0.3). Moreover
\[
\sum_{n\in\mathbb Z}|2\pi n-z|^{-q}
=(2\pi)^{-q}\Bigl[\zeta\!\left(q,\frac{z}{2\pi}\right)
+\zeta\!\left(q,1-\frac{z}{2\pi}\right)\Bigr]
\qquad(q>1),
\tag{0.16}
\]
where \(\zeta(q,\theta)\) is the Hurwitz zeta function, and at the antipodal point
\[
\widetilde A_k(s,\pi)=A_k(s).
\tag{0.17}
\]
The implied constant in (0.15) depends on \(z\) and blows up as \(z\to0\) or \(z\to2\pi\).

**Theorem 3 (value at the origin \(z=0\)).** For every \(s\in(1,2)\) and \(N\ge1\),
\[
\boxed{\quad
k_s(t,0)=\frac{\Gamma(1/(2s))}{2\pi s}\,t^{-1/(2s)}
+\sum_{k=1}^{N}B_k(s)\,t^k
+O_{s,N}\!\left(t^{\,N+\gamma_{N,s}}\right),
\quad}
\tag{0.18}
\]
where
\[
B_k(s):=\frac{2a_{2s,k}}{(2\pi)^{2sk+1}}\zeta(2sk+1)
=\frac{2(-1)^{k+1}\Gamma(2sk+1)\sin(\pi k s)}
{k!\,(2\pi)^{2sk+1}\pi}\,\zeta(2sk+1).
\tag{0.19}
\]
Thus \(k_s(t,\cdot)\) has, for fixed \(t\downarrow0\), the singular leading term \(t^{-1/(2s)}\) at the origin and a pure power series at every other fixed point of \(\mathbb S^1\), with the special explicit coefficients (0.2) at the antipodal point.

**Remark 1 (extension to \(s>1\)).** Nothing in the proof of Theorem 1 uses \(p=2s<4\); Lemma 2 below is stated for every \(p>2\). Hence (0.4) with the same \(A_k(s)\) and \(m_{s,N}=\lfloor2sN+2\rfloor\) holds verbatim for every real \(s>1\). In particular, if \(s\ge2\) is an integer then all \(A_k(s)\) vanish (the kernel is flat at \(t=0\) at \(\pi\) to all polynomial orders). The range \(s\le1\) is not treated here.

The proof of Theorem 1 occupies Sections 2--4; Corollaries 1--2 are proved in Section 5; Theorems 2--3 are proved in Section 6. Numerical corroboration is described in Section 7.

---

## 1. Setting and archived input

We use exactly the operator and kernel of the archived reports:

* \(\mathbb S^1=\mathbb R/2\pi\mathbb Z\) with flat measure \(dx\);
* \(\Delta_0^s e^{imx}=|m|^{2s}e^{imx}\) (\(m\in\mathbb Z\)), and \(k_s(t,z)\) is given by (0.1).

The accepted report `results/fractional_pde_findings_iii/swarm_smy52eqrp_m5/report.md` proved, for every \(1<s<2\),
\[
k_s(t,\pi)=-K_1^{\mathrm{arch}}(s)\,t+o(t),
\qquad
K_1^{\mathrm{arch}}(s)=
\frac{2\Gamma(2s+1)(-\sin\pi s)}{\pi^{2s+2}}
\bigl(1-2^{-2s-1}\bigr)\zeta(2s+1)>0,
\tag{1.1}
\]
and introduced the Poisson representation at \(z=\pi\). The accepted report
`results/fractional_pde_findings_iv/swarm_smy53rnyl_m5/report.md` proved, for every \(1<s<2\),
\[
k_s(t,\pi)=-K_1^{\mathrm{arch}}(s)\,t+K_2^{\mathrm{arch}}(s)\,t^2
+O_s\!\left(t^{2+\delta_s}\right),
\qquad
\delta_s:=\frac{\lfloor4s+2\rfloor-1-4s}{2s}>0,
\tag{1.2}
\]
where
\[
K_2^{\mathrm{arch}}(s)=
-\frac{\Gamma(4s+1)\sin(2\pi s)}{\pi^{4s+2}}
\bigl(1-2^{-4s-1}\bigr)\zeta(4s+1).
\tag{1.3}
\]
Among the items explicitly listed there as not proved are the exact third term (in particular at \(s=3/2\), where \(K_2^{\mathrm{arch}}=0\)), a full asymptotic series with all remainders, and non-antipodal \(z\).

Below we prove the full series (0.4), the exact third term (0.9), and the fixed-angle expansions (0.15) and (0.18). The first two coefficients are recovered inside the same argument but are archived input and are not claimed as new. No other archived theorem is used.

---

## 2. Classical facts

The following standard facts are the only external inputs (recorded again in `sources.md`).

**(C1) Poisson summation.** With \(\widehat h(y):=\frac1{2\pi}\int_{\mathbb R}h(\xi)e^{-iy\xi}\,d\xi\), if \(h,\widehat h\in L^1(\mathbb R)\), then
\[
\sum_{m\in\mathbb Z}h(m)=2\pi\sum_{n\in\mathbb Z}\widehat h(2\pi n).
\tag{2.1}
\]

**(C2) Gamma integral and Fourier endpoint lemma.** For \(q>-1\) and \(z>0\),
\[
\int_0^\infty \eta^q e^{-iz\eta}\,d\eta=\Gamma(q+1)(iz)^{-q-1},
\qquad (iz)^{-q-1}=e^{-i\pi(q+1)/2}z^{-q-1},
\tag{2.2}
\]
where the integral is understood in the standard improper (Abel) sense. More generally, if \(\omega\in C_c^\infty([0,\infty))\) equals \(1\) in a neighborhood of \(0\), then for every \(L\ge1\),
\[
\int_0^\infty\eta^q\omega(\eta)e^{-iz\eta}\,d\eta
=\Gamma(q+1)(iz)^{-q-1}+O_{\omega,q,L}\!\left(z^{-L}\right)
\qquad(z\ge1).
\tag{2.3}
\]
Indeed, let \(\omega=1\) on \([0,\delta]\). Then (2.2) is obtained by rotating the ray \(\eta\ge0\) to \(\eta=-is\), \(s\ge0\) (where \(e^{-iz\eta}=e^{-zs}\) decays), using \(\eta^q=(-is)^q=e^{-i\pi q/2}s^q\) and \(d\eta=-i\,ds\):
\[
\int_0^\infty\eta^q e^{-iz\eta}\,d\eta
=-i\,e^{-i\pi q/2}\Gamma(q+1)z^{-q-1}
=\Gamma(q+1)(iz)^{-q-1}.
\]
For (2.3), write
\[
\int_0^\infty\eta^q\omega(\eta)e^{-iz\eta}\,d\eta
=\Gamma(q+1)(iz)^{-q-1}
-\int_0^\infty\eta^q\bigl(1-\omega(\eta)\bigr)e^{-iz\eta}\,d\eta .
\]
Here \(1-\omega\) vanishes identically on \([0,\delta]\), so all its derivatives vanish at \(0\). Repeated integration by parts \(L\) times on \([\delta/2,\infty)\) (splitting at a fixed \(R>\operatorname{supp}\omega\) and using Abel damping at infinity) kills all boundary terms at \(0\) and produces only boundary terms at the fixed points \(\delta/2,R\) of size \(O(z^{-L})\) plus an integral of the same form with \(q\) lowered by \(L\); hence the last integral is \(O_L(z^{-L})\). This proves (2.2)--(2.3).

**(C3) Integration by parts and rapid Fourier decay.**
If \(g\in C_c^\infty(\mathbb R)\), then its Fourier transform is \(O(z^{-L})\) for every \(L\). If \(g\) is compactly supported, \(m\)-times continuously differentiable, \(g^{(m)}\in L^1\), and all boundary terms at its singular points vanish up to order \(m-1\), then \(m\) integrations by parts give
\[
\left|\int_{\mathbb R}g(\eta)e^{-iz\eta}\,d\eta\right|
\le z^{-m}\int_{\mathbb R}|g^{(m)}(\eta)|\,d\eta
\qquad(z\ge1).
\tag{2.4}
\]

**(C4) Elementary special-function identities.** For \(q>1\),
\[
\sum_{n=1}^{\infty}(2n-1)^{-q}=(1-2^{-q})\zeta(q),
\tag{2.5}
\]
and for \(\theta\in(0,1)\),
\[
\sum_{n\in\mathbb Z}|n-\theta|^{-q}
=\zeta(q,\theta)+\zeta(q,1-\theta).
\tag{2.6}
\]
We shall also use
\[
\Gamma(r)>0\ (r>0),\qquad
\zeta(q)>0\ (q>1),\qquad
\Phi_p(0)=\frac1{2\pi}\int_{\mathbb R}e^{-|\eta|^p}\,d\eta
=\frac{\Gamma(1/p)}{\pi p},
\tag{2.7}
\]
and the values
\[
\Gamma(4)=6,\quad \Gamma(10)=362880,\quad
\zeta(4)=\frac{\pi^4}{90},\quad
\zeta(10)=\frac{\pi^{10}}{93555},\quad
\zeta(16)=\frac{3617\,\pi^{16}}{325641566250}.
\tag{2.8}
\]
The last value is used only for the illustrative number (0.10); all other results use only the general formula (0.2).

---

## 3. Generalized Fourier-transform lemma

For \(p>2\) and \(z\in\mathbb R\), define
\[
\Phi_p(z):=\frac1{2\pi}\int_{\mathbb R}e^{-|\eta|^p}e^{-iz\eta}\,d\eta .
\tag{3.1}
\]
Then \(\Phi_p\) is continuous, real and even.

**Lemma 2 (all-order large-argument expansion).** Let \(p>2\), \(N\ge1\), and put
\[
m_{p,N}:=\lfloor Np+2\rfloor,\qquad
a_{p,k}:=\frac{(-1)^{k+1}\Gamma(kp+1)\sin(\pi kp/2)}{\pi k!}.
\tag{3.2}
\]
Then
\[
m_{p,N}>Np+1,\qquad m_{p,N}\le Np+2<(N+1)p+1,
\tag{3.3}
\]
and there is a constant \(C_{p,N}<\infty\) (depending only on \(p,N\) and the fixed cutoff below) such that, for every \(|z|\ge1\),
\[
\boxed{\quad
\Phi_p(z)=\sum_{k=1}^{N}a_{p,k}\,|z|^{-(kp+1)}
+R_{p,N}(z),\qquad
|R_{p,N}(z)|\le C_{p,N}\,|z|^{-m_{p,N}}.
\quad}
\tag{3.4}
\]
In particular, for \(N=1\) and \(N=2\),
\[
a_{p,1}=\frac{\Gamma(p+1)\sin(\pi p/2)}{\pi},\qquad
a_{p,2}=-\frac{\Gamma(2p+1)\sin(\pi p)}{2\pi},
\tag{3.5}
\]
which are exactly the archived one- and two-term coefficients.

### Proof of Lemma 2

Choose an even cutoff \(\varphi\in C_c^\infty(\mathbb R)\) with \(0\le\varphi\le1\), \(\varphi=1\) on \([-1,1]\), and \(\varphi=0\) for \(|\eta|\ge2\). Write
\[
e^{-|\eta|^p}=\varphi(\eta)e^{-|\eta|^p}
+\bigl(1-\varphi(\eta)\bigr)e^{-|\eta|^p}.
\tag{3.6}
\]
The second summand is \(C^\infty\) on all of \(\mathbb R\) (the only singularity of \(e^{-|\eta|^p}\) is at \(0\), where \(1-\varphi\) vanishes) and decays faster than any polynomial at infinity; it is Schwartz, so its Fourier transform is \(O_L(|z|^{-L})\) for every \(L\ge1\).

On \(\operatorname{supp}\varphi\subset[-2,2]\), write
\[
e^{-|\eta|^p}=\sum_{k=0}^{N}\frac{(-1)^k}{k!}|\eta|^{kp}+R_N(\eta).
\tag{3.7}
\]
For \(\eta\) near \(0\),
\[
R_N(\eta)=\sum_{k=N+1}^{\infty}\frac{(-1)^k}{k!}|\eta|^{kp}.
\tag{3.8}
\]
For every \(0\le j\le m_{p,N}\), differentiation term by term and boundedness of the falling factors give
\[
|R_N^{(j)}(\eta)|\le C_j|\eta|^{(N+1)p-j}
\qquad(|\eta|\le2),
\tag{3.9}
\]
for constants \(C_j=C_{j,p,N}\); for \(|\eta|\in[1/2,2]\) this follows from smoothness of \(R_N\) and boundedness of \(|\eta|^{(N+1)p-j}\), while near \(0\) it follows from the convergent series (3.8) (the transformed series is absolutely and locally uniformly convergent for \(|\eta|\le1/2\) because \(j\le m_{p,N}\)). By (3.3),
\[
(N+1)p-j\ge (N+1)p-m_{p,N}\ge p-2>0
\qquad(0\le j\le m_{p,N}).
\tag{3.10}
\]
Thus all derivatives of \(R_N\) of order \(\le m_{p,N}\) tend to \(0\) at \(0\), the \(m_{p,N}\)-th derivative is continuous and compactly supported (after multiplication by \(\varphi\)), and hence \(m_{p,N}\) integrations by parts (boundary terms at \(0\) vanish, and at \(|\eta|=2\) the cutoff vanishes) give
\[
\left|\int_{\mathbb R}\varphi(\eta)R_N(\eta)e^{-iz\eta}\,d\eta\right|
\le C'_{p,N}|z|^{-m_{p,N}}.
\tag{3.11}
\]

Next, for \(a\ge p>2\) and \(z>0\), put
\[
J_a(z):=\int_{\mathbb R}\varphi(\eta)|\eta|^a e^{-iz\eta}\,d\eta
=2\operatorname{Re}\int_0^\infty\eta^a\varphi(\eta)e^{-iz\eta}\,d\eta.
\tag{3.12}
\]
Here \(\omega:=\varphi|_{[0,\infty)}\in C_c^\infty([0,\infty))\) equals \(1\) near \(0\). Applying (2.3) with \(q=a\) and taking real parts yields, for every \(L\ge1\),
\[
J_a(z)=2\Gamma(a+1)\cos\!\left(\frac{\pi(a+1)}{2}\right)z^{-a-1}
+O_L(z^{-L})
=-2\Gamma(a+1)\sin\!\left(\frac{\pi a}{2}\right)z^{-a-1}
+O_L(z^{-L}).
\tag{3.13}
\]
By evenness \(J_a(-z)=J_a(z)\), (3.13) holds with \(|z|^{-a-1}\) and \(O_L(|z|^{-L})\) for \(|z|\ge1\). Apply it with \(a=kp\), \(k=1,\dots,N\), and also note that
\[
\int_{\mathbb R}\varphi(\eta)e^{-iz\eta}\,d\eta=O_L(|z|^{-L})
\tag{3.14}
\]
because \(\varphi\) is \(C_c^\infty\).

Combining (3.6), (3.7), (3.11), (3.13) with \(a=kp\), and (3.14), and choosing \(L\ge m_{p,N}\), gives
\[
\begin{aligned}
2\pi\Phi_p(z)
&=\sum_{k=1}^{N}\frac{(-1)^k}{k!}
\left[-2\Gamma(kp+1)\sin\!\left(\frac{\pi kp}{2}\right)|z|^{-(kp+1)}
+O_L(|z|^{-L})\right]
+O(|z|^{-m_{p,N}})\\
&=\sum_{k=1}^{N}
2\pi\,\frac{(-1)^{k+1}\Gamma(kp+1)\sin(\pi kp/2)}{\pi k!}
|z|^{-(kp+1)}
+O_{p,N}(|z|^{-m_{p,N}}).
\end{aligned}
\tag{3.15}
\]
Dividing by \(2\pi\) and absorbing all \(O_L(|z|^{-L})\) terms into \(C_{p,N}|z|^{-m_{p,N}}\) (valid for \(|z|\ge1\)) yields (3.4). This proves Lemma 2. \(\square\)

---

## 4. Proof of Theorem 1

Fix \(s\in(1,2)\), put \(p:=2s\in(2,4)\), and let \(N\ge1\). For \(t>0\), set
\[
f_t(\xi):=e^{-t|\xi|^p},\qquad
\widehat f_t(y):=\frac1{2\pi}\int_{\mathbb R}e^{-t|\xi|^p}e^{-iy\xi}\,d\xi
=t^{-1/p}\Phi_p\!\left(y\,t^{-1/p}\right).
\tag{4.1}
\]
By Lemma 2 with \(N=1\) and continuity of \(\Phi_p\), we have \(|\Phi_p(u)|\le C(1+|u|)^{-(p+1)}\); since \(p+1>3\), \(\widehat f_t\in L^1(\mathbb R)\). Apply Poisson summation (2.1) to
\[
h(\xi):=f_t(\xi)e^{i\pi\xi}.
\]
Then \(\widehat h(y)=\widehat f_t(y-\pi)\), so
\[
\sum_{m\in\mathbb Z}e^{-t|m|^p}e^{im\pi}
=2\pi\sum_{n\in\mathbb Z}\widehat f_t(2\pi n-\pi).
\]
Dividing by \(2\pi\) and using evenness of \(\Phi_p\),
\[
k_s(t,\pi)
=\sum_{n\in\mathbb Z}\widehat f_t\bigl((2n-1)\pi\bigr)
=t^{-1/p}\sum_{n\in\mathbb Z}\Phi_p\!\left((2n-1)\pi t^{-1/p}\right)
=2t^{-1/p}\sum_{n=1}^{\infty}\Phi_p\!\left((2n-1)\pi t^{-1/p}\right).
\tag{4.2}
\]
This is the archived Poisson representation, derived here for completeness.

For \(0<t\le\pi^p\), every argument
\[
z_{n,t}:=(2n-1)\pi t^{-1/p}\qquad(n\ge1)
\tag{4.3}
\]
satisfies \(z_{n,t}\ge\pi>1\). Applying Lemma 2 uniformly to each term of (4.2) gives
\[
\Phi_p(z_{n,t})
=\sum_{k=1}^{N}a_{p,k}z_{n,t}^{-(kp+1)}
+R_{p,N}(z_{n,t}),
\qquad
|R_{p,N}(z_{n,t})|\le C_{p,N}z_{n,t}^{-m_{p,N}}.
\tag{4.4}
\]
Since \(m_{p,N}>Np+1\ge p+1>1\), the series of remainders is absolutely summable:
\[
\sum_{n=1}^{\infty}z_{n,t}^{-m_{p,N}}
=\pi^{-m_{p,N}}t^{m_{p,N}/p}
\sum_{n=1}^{\infty}(2n-1)^{-m_{p,N}}<\infty.
\tag{4.5}
\]
Therefore termwise summation is legitimate and, using (2.5) with \(q=kp+1=2sk+1\),
\[
\begin{aligned}
2t^{-1/p}\sum_{n=1}^{\infty}a_{p,k}z_{n,t}^{-(kp+1)}
&=2a_{p,k}\pi^{-(kp+1)}t^{-1/p+(kp+1)/p}
\sum_{n=1}^{\infty}(2n-1)^{-(kp+1)}\\
&=2a_{p,k}\pi^{-(kp+1)}
\bigl(1-2^{-(kp+1)}\bigr)\zeta(kp+1)\,t^k .
\end{aligned}
\tag{4.6}
\]
Since \(p=2s\) and
\[
2a_{p,k}
=\frac{2(-1)^{k+1}\Gamma(kp+1)\sin(\pi kp/2)}{\pi k!}
=\frac{2(-1)^{k+1}\Gamma(2sk+1)\sin(\pi k s)}{\pi k!},
\]
the coefficient in (4.6) is exactly \(A_k(s)\) from (0.2). The remainder is
\[
\begin{aligned}
\left|2t^{-1/p}\sum_{n=1}^{\infty}R_{p,N}(z_{n,t})\right|
&\le 2C_{p,N}t^{-1/p}\sum_{n=1}^{\infty}
\left((2n-1)\pi t^{-1/p}\right)^{-m_{p,N}}\\
&=2C_{p,N}\pi^{-m_{p,N}}
\left(\sum_{n=1}^{\infty}(2n-1)^{-m_{p,N}}\right)
t^{(m_{p,N}-1)/p}.
\end{aligned}
\tag{4.7}
\]
Now
\[
\frac{m_{p,N}-1}{p}
=\frac{m_{p,N}-1-Np}{p}+N
=N+\gamma_{N,s},
\tag{4.8}
\]
with \(\gamma_{N,s}\) from (0.3), because \(p=2s\). By (3.3),
\[
Np+1<m_{p,N}\le Np+2
\quad\Longrightarrow\quad
0<m_{p,N}-1-Np\le1,
\tag{4.9}
\]
so \(0<\gamma_{N,s}\le1/p=1/(2s)\). Combining (4.2)--(4.9) proves (0.4).

Finally, (0.4) with \(N+1\) in place of \(N\) gives
\[
k_s(t,\pi)-\sum_{k=1}^{N+1}A_k(s)t^k
=O\!\left(t^{N+1+\gamma_{N+1,s}}\right)=o(t^{N+1}),
\]
hence (0.6) and the Poincare expansion (0.5). This proves Theorem 1. \(\square\)

**Remark on the first two coefficients.** Taking \(k=1,2\) in (0.2) gives exactly \(A_1(s)=-K_1^{\mathrm{arch}}(s)\) and \(A_2(s)=K_2^{\mathrm{arch}}(s)\) from (1.1), (1.3), as already noted in Section 0. For \(N=2\), \(m_{s,2}=\lfloor4s+2\rfloor\) and \(\gamma_{2,s}=(\lfloor4s+2\rfloor-1-4s)/(2s)=\delta_s\), so (0.4) recovers (1.2) as well; the present proof strengthens the conclusion by adding all \(k\ge3\) and arbitrary order.

**Remark on \(s>1\).** The proof used only \(p>2\) in Lemma 2; for any \(s>1\), \(p=2s>2\), and the same argument applies verbatim, with the same \(m_{s,N}\) and \(\gamma_{N,s}\). This justifies Remark 1.

---

## 5. Proofs of Corollaries 1 and 2

### 5.1 Third term and exact coefficients at \(s=3/2\)

At \(s=\frac32\), we have \(2s=3\). Formula (0.2) gives:

* \(k=1\): using \(\sin(3\pi/2)=-1\), \(\Gamma(4)=6\), \(\zeta(4)=\pi^4/90\), \(1-2^{-4}=15/16\),
  \[
  A_1\!\left(\tfrac32\right)
  =\frac{2\cdot(-1)^2\cdot6\cdot(-1)}{\pi^5}\cdot\frac{15}{16}\cdot\frac{\pi^4}{90}
  =-\frac{12\cdot15}{16\cdot90\,\pi}
  =-\frac1{8\pi}.
  \]
* \(k=2\): \(\sin(3\pi)=0\), so \(A_2(\frac32)=0\).
* \(k=3\): the prefactor is
  \[
  A_3(s)=\frac{\Gamma(6s+1)\sin(3\pi s)}{3\pi^{6s+2}}
  \bigl(1-2^{-(6s+1)}\bigr)\zeta(6s+1),
  \]
  hence at \(s=\frac32\), with \(\sin(9\pi/2)=1\), \(\Gamma(10)=362880\), \(\zeta(10)=\pi^{10}/93555\), \(1-2^{-10}=1023/1024\),
  \[
  A_3\!\left(\tfrac32\right)
  =\frac{362880}{3\pi^{11}}\cdot\frac{1023}{1024}\cdot\frac{\pi^{10}}{93555}
  =\frac{31}{24\pi}.
  \]
  (Indeed \(362880/(3\cdot93555)=128/99\), and \((128/99)(1023/1024)=31/24\).)

This proves (0.7). For even \(k=2j\), \(\sin(\pi k\cdot\frac32)=\sin(3\pi j)=0\), so \(A_{2j}(\frac32)=0\). For odd \(k=2j+1\),
\[
\sin\!\left(\frac{3\pi(2j+1)}2\right)=\sin\!\left(3\pi j+\frac{3\pi}2\right)=(-1)^{j+1},
\]
and \(\Gamma(2sk+1)=\Gamma(3(2j+1)+1)=\Gamma(6j+4)\), \(\pi^{2sk+2}=\pi^{6j+5}\), \(k!=(2j+1)!\), \(2sk+1=6j+4\); substituting into (0.2) yields (0.8). All factors except \((-1)^{j+1}\) are positive, so the nonzero coefficients alternate in sign.

Taking \(N=3\) in (0.4): \(m_{3/2,3}=\lfloor 2\cdot\frac32\cdot3+2\rfloor=11\) and
\[
\gamma_{3,3/2}=\frac{11-1-9}{3}=\frac13,
\]
so the error is \(O(t^{3+1/3})=O(t^{10/3})\). Since \(A_2(\frac32)=0\), this gives (0.9).

For \(A_5(\frac32)\), formula (0.8) with \(j=2\) and \(\zeta(16)=3617\pi^{16}/325641566250\) gives \(A_5(\frac32)=-929569/(3840\pi)\). Formula (0.8) for \(j=3\) gives \(A_7(\frac32)=4722116521/(20160\pi)\), etc. This proves (0.10)--(0.11).

### 5.2 Signs and zeros

In (0.2), the factors \(\Gamma(2sk+1)\), \(k!\), \(\pi^{2sk+2}\), \(1-2^{-(2sk+1)}\) and \(\zeta(2sk+1)\) are all strictly positive for \(s\in(1,2)\), \(k\ge1\) (note \(2sk+1>3>1\)). Hence the sign of \(A_k(s)\) is that of \((-1)^{k+1}\sin(\pi ks)\), proving (0.12). Moreover \(A_k(s)=0\) if and only if \(\sin(\pi ks)=0\), i.e. \(ks\in\mathbb Z\). For \(s\in(1,2)\), this means \(k<ks<2k\) is an integer \(m\), giving (0.13). In particular \(A_3(4/3)=0\) because \(3\cdot4/3=4\), \(A_3(5/3)=0\) because \(3\cdot5/3=5\), and \(A_{2j}(3/2)=0\) because \((2j)(3/2)=3j\). This proves Corollary 2. \(\square\)

---

## 6. Proofs of Theorems 2 and 3

Fix \(s\in(1,2)\), \(p=2s>2\), and \(t>0\). For any fixed \(z\in\mathbb R\), apply Poisson summation (2.1) to \(h(\xi):=f_t(\xi)e^{iz\xi}\), where \(f_t(\xi)=e^{-t|\xi|^p}\). As above \(\widehat h(y)=\widehat f_t(y-z)\), and \(\widehat f_t\in L^1\) by Lemma 2, so
\[
\begin{aligned}
k_s(t,z)
&=\frac1{2\pi}\sum_{m\in\mathbb Z}h(m)
=\sum_{n\in\mathbb Z}\widehat f_t(2\pi n-z)\\
&=t^{-1/p}\sum_{n\in\mathbb Z}\Phi_p\!\left((2\pi n-z)t^{-1/p}\right).
\end{aligned}
\tag{6.1}
\]
This generalizes (4.2).

### Proof of Theorem 2

Let \(z\in(0,2\pi)\) and \(d(z):=\min(z,2\pi-z)>0\). For every \(n\in\mathbb Z\), \(|2\pi n-z|\ge d(z)\). Hence for \(0<t\le d(z)^p\) all arguments in (6.1) have modulus at least \(1\). Applying Lemma 2 with \(N\) and summing, exactly as in (4.4)--(4.7), yields
\[
k_s(t,z)
=\sum_{k=1}^{N}a_{p,k}t^k
\sum_{n\in\mathbb Z}|2\pi n-z|^{-(kp+1)}
+O_{s,N,z}\!\left(t^{(m_{p,N}-1)/p}\right),
\tag{6.2}
\]
because the lattice sum \(\sum_{n\in\mathbb Z}|2\pi n-z|^{-m_{p,N}}\) converges (\(m_{p,N}>1\)). Since \(kp+1=2sk+1\), (6.2) is precisely (0.15) with \(\widetilde A_k(s,z)\) from (0.14). The identity (0.16) follows from
\[
\sum_{n\in\mathbb Z}|2\pi n-z|^{-q}
=(2\pi)^{-q}\sum_{n\in\mathbb Z}|n-z/(2\pi)|^{-q}
\]
and (2.6) with \(\theta=z/(2\pi)\in(0,1)\). At \(z=\pi\), using (2.5),
\[
\sum_{n\in\mathbb Z}|2\pi n-\pi|^{-q}
=\pi^{-q}\sum_{n\in\mathbb Z}|2n-1|^{-q}
=2\pi^{-q}\sum_{m=1}^{\infty}(2m-1)^{-q}
=2\pi^{-q}(1-2^{-q})\zeta(q),
\tag{6.3}
\]
so (0.14) gives
\[
\widetilde A_k(s,\pi)
=a_{2s,k}\,2\pi^{-(2sk+1)}(1-2^{-(2sk+1)})\zeta(2sk+1)
=A_k(s),
\]
proving (0.17). This proves Theorem 2. \(\square\)

### Proof of Theorem 3

Set \(z=0\) in (6.1). The \(n=0\) term has argument \(0\), while for \(n\ne0\) we combine \(\pm n\):
\[
k_s(t,0)
=t^{-1/p}\Phi_p(0)
+2t^{-1/p}\sum_{n=1}^{\infty}\Phi_p\!\left(2\pi n\,t^{-1/p}\right).
\tag{6.4}
\]
By (2.7),
\[
t^{-1/p}\Phi_p(0)
=\frac{\Gamma(1/p)}{\pi p}\,t^{-1/p}
=\frac{\Gamma(1/(2s))}{2\pi s}\,t^{-1/(2s)}.
\tag{6.5}
\]
For the series in (6.4), apply Lemma 2 for \(0<t\le(2\pi)^p\) (so \(2\pi n t^{-1/p}\ge2\pi>1\)):
\[
2t^{-1/p}\sum_{n=1}^{\infty}\Phi_p\!\left(2\pi n t^{-1/p}\right)
=\sum_{k=1}^{N}2a_{p,k}(2\pi)^{-(kp+1)}
\left(\sum_{n=1}^{\infty}n^{-(kp+1)}\right)t^k
+O\!\left(t^{(m_{p,N}-1)/p}\right).
\]
Using \(\sum_{n\ge1}n^{-(kp+1)}=\zeta(kp+1)\) gives (0.18)--(0.19), with the same exponent \(N+\gamma_{N,s}\). This proves Theorem 3. \(\square\)

---

## 7. Numerical verification

`verify.py` is deterministic: precision, grids, truncation thresholds and quadrature parameters are fixed in the script, and there is no randomness. It is corroborative, not a substitute for the proofs. Its saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

The script checks:

1. **Exact exponent bookkeeping.** For rational \(s\in(1,2)\) and \(N=1,\dots,5\), using exact `Fraction` arithmetic, it checks (3.3), namely
   \[
   Np+1<m_{p,N}\le Np+2<(N+1)p+1,\qquad 0<m_{p,N}-1-Np\le1,
   \]
   with \(p=2s\) and \(m_{p,N}=\lfloor Np+2\rfloor\); hence \(\gamma_{N,s}\in(0,1/(2s)]\).

2. **Exact coefficients at \(s=3/2\) and zeros.** Using `sympy`, it verifies symbolically (0.7) and (0.10), i.e.
   \[
   A_1(\tfrac32)=-\frac1{8\pi},\quad A_2(\tfrac32)=0,\quad
   A_3(\tfrac32)=\frac{31}{24\pi},\quad A_4(\tfrac32)=0,\quad
   A_5(\tfrac32)=-\frac{929569}{3840\pi},
   \]
   and the exact zeros \(A_3(4/3)=A_3(5/3)=0\).

3. **Generalized Fourier-transform lemma.** It evaluates \(\Phi_p(z)\) by oscillatory quadrature (`mpmath.quadosc`) at fixed points \((p,z)=(2.6,20),(3.4,30),(3.5,40)\) and checks that the residual after \(k=2\) terms is smaller than after \(k=1\), and the residual after \(k=3\) terms is smaller still and below \(10^{-3}|\Phi_p(z)|\), in agreement with (3.4).

4. **Antipodal kernel and coefficient extraction.** It evaluates
   \[
   k_s(t,\pi)=\frac1{2\pi}\left(1+2\sum_{m=1}^{\infty}(-1)^m e^{-tm^{2s}}\right)
   \]
   by direct summation for a fixed grid of \(s\in(1,2)\) and \(t\in\{10^{-3},10^{-4},10^{-5}\}\). The alternating-series tail is bounded by \(e^{-t(M+1)^{2s}}/\pi\) and is checked to be \(<10^{-40}\). For \(N=1,2,3\) it checks that
   \[
   \frac{k_s(t,\pi)-\sum_{k=1}^{N}A_k(s)t^k}{t^{N+1}}
   \longrightarrow A_{N+1}(s)
   \]
   along the fixed grid, with the error decreasing by at least a factor \(0.5\) when \(t\) is reduced by \(10\). At \(s=3/2\) it separately verifies (0.9), the convergence of \((k_{3/2}(t,\pi)-A_1t-A_3t^3)/t^5\) to \(A_5\), and the fact that all even terms vanish.

5. **Non-antipodal and origin formulas.** For \(z=2\pi/3\) and several \(s\), it evaluates the direct Fourier sum with a certified integral tail bound and checks (0.15) using the Hurwitz-zeta expression (0.16). It also verifies that \(\widetilde A_k(s,\pi)=A_k(s)\) and checks the origin formula (0.18) against direct summation.

---

## 8. Scope, limitations, and what is not claimed

* **Proved here.** For every \(s\in(1,2)\): the full all-order antipodal asymptotic series (0.4) with explicit coefficients \(A_k(s)\) and explicit positive remainder exponent \(\gamma_{N,s}\); the exact third term at \(s=3/2\), the vanishing of all even coefficients and the alternating sign structure there; the sign/zero criterion (0.12)--(0.13); the fixed-angle expansion (0.15) for every \(z\in(0,2\pi)\); and the origin expansion (0.18) with its singular leading term.
* **Archived input.** The operator and kernel definition, the Poisson method at \(z=\pi\), the first coefficient \(K_1^{\mathrm{arch}}\), and the second coefficient \(K_2^{\mathrm{arch}}\) are archived; they are recovered here for completeness but not claimed as new.
* **Not proved / not claimed.** Convergence of the formal series is not claimed: at \(s=3/2\) the coefficients in (0.8) grow super-exponentially, so the series (0.11) diverges for every \(t>0\) (it is only asymptotic). We also do not claim: uniformity of (0.15) as \(z\to0\) or \(z\to2\pi\) (the constants blow up), any expansion for \(z\) varying with \(t\), large-time behaviour, monotonicity in \(t\), derivative sign statements, the range \(s\le1\), or any higher-dimensional torus extension. No literature-priority claim is made.
