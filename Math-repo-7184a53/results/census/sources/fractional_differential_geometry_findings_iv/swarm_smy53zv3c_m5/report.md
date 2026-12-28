# Exact spectrum, non-compact spectral defect, and fractional heat-trace term for the geodesic-kernel fractional Laplacian on the circle

**Member:** `m5` — **swarm:** `smy53zv3c` — **direction:** `d8` (target DG10, Part VII open point 4).
**Status:** complete, self-contained theorem and proof with explicit constants; deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made. Provenance is separated in `sources.md`.

---

## 0. Result in one page

Let \(S^1=\mathbb R/2\pi\mathbb Z\) carry its round metric and geodesic distance
\[
d(\theta,\phi):=\min_{k\in\mathbb Z}|\theta-\phi+2\pi k|\in[0,\pi],
\qquad d\operatorname{Vol}=d\theta,\qquad \operatorname{Vol}(S^1)=2\pi .
\]
For \(0<s<1\), let
\[
C_{1,s}:=\frac{4^s\,s\,\Gamma\!\left(\frac12+s\right)}
 {\sqrt{\pi}\,\Gamma(1-s)}
 =\frac{4^s\Gamma(\frac12+s)}{\sqrt{\pi}\,|\Gamma(-s)|}>0
\tag{0.1}
\]
and define the **normalized geodesic-kernel fractional Laplacian**
\[
L_s f(x):=C_{1,s}\,\mathrm{PV}\!\int_{-\pi}^{\pi}
 \frac{f(x)-f(x+\theta)}{|\theta|^{1+2s}}\,d\theta .
\tag{0.2}
\]
This is exactly the archived normalized geodesic-distance Slobodeckij operator
\(L^{\mathrm{norm}}_{g,s}\) of Part VIII on a closed manifold in the case \(n=1\),
\((M,g)=(S^1,g_{\mathrm{round}})\). Let \((-\Delta)^s\) denote the **spectral**
fractional Laplacian on \(S^1\), diagonal on \(e^{inx}\) with eigenvalue \(|n|^{2s}\).

**Theorem A (exact Fourier spectrum of the geodesic-kernel operator).**
For every \(0<s<1\) and \(n\in\mathbb Z\),
\[
L_s e^{inx}=\Lambda_n(s)e^{inx},\qquad \Lambda_0(s)=0,\qquad
\Lambda_{-n}(s)=\Lambda_n(s)>0 \quad(n\ge1),
\tag{0.3}
\]
where, with
\[
\mathcal I_s(x):=\int_x^\infty(1-\cos u)\,u^{-1-2s}\,du \quad(x>0),
\qquad
C(s):=\frac{\pi}{2\,\Gamma(1+2s)\,\sin(\pi s)},
\tag{0.4}
\]
one has the exact identity
\[
\boxed{\;\Lambda_n(s)=2\,C_{1,s}\,n^{2s}\bigl[C(s)-\mathcal I_s(n\pi)\bigr]
      =n^{2s}-2\,C_{1,s}\,n^{2s}\,\mathcal I_s(n\pi)\;}
\tag{0.5}
\]
for \(n\ge1\). In particular
\[
0<\Lambda_n(s)<n^{2s}\qquad\text{for all }n\ge1,
\tag{0.6}
\]
so \(L_s<(-\Delta)^s\) on the orthogonal complement of constants.

**Theorem B (exact non-compact defect).**
For every \(0<s<1\), as \(n\to\infty\),
\[
\boxed{\;
\Lambda_n(s)=n^{2s}-D(s)+E(s)(-1)^n n^{-2}+O(n^{-4}),
\;}
\tag{0.7}
\]
where
\[
D(s):=\frac{4^s\,\Gamma\!\left(\frac12+s\right)}
 {\sqrt{\pi}\,\Gamma(1-s)\,\pi^{2s}}>0,
\qquad
E(s):=\frac{2(1+2s)\,C_{1,s}}{\pi^{2+2s}}>0 .
\tag{0.8}
\]
Consequently the eigenvalue defect satisfies
\[
n^{2s}-\Lambda_n(s)=D(s)+O(n^{-2})>0.
\tag{0.9}
\]
Thus on mean-zero functions the operator \((-\Delta)^s-L_s\) is bounded and
\[
(-\Delta)^s-L_s=D(s)\,(I-P_0)+K_s,
\tag{0.10}
\]
where \(P_0 f=\frac1{2\pi}\int_{S^1}f\) and \(K_s\) is trace class (its nonzero Fourier eigenvalues are \(O(n^{-2})\)). In particular \((-\Delta)^s-L_s\) is **not compact** on mean-zero functions; its spectral defect is the exact positive constant \(D(s)\).

**Theorem C (sharp fractional heat-trace term).**
Let
\[
Z_{\mathrm{geo}}(t):=\operatorname{Tr}e^{-tL_s}
 =1+2\sum_{n=1}^{\infty}e^{-t\Lambda_n(s)},
\qquad
Z_{\mathrm{spec}}(t):=\operatorname{Tr}e^{-t(-\Delta)^s}
 =1+2\sum_{n=1}^{\infty}e^{-t n^{2s}},
\tag{0.11}
\]
for \(t>0\). Then as \(t\downarrow0\),
\[
\boxed{\;
Z_{\mathrm{geo}}(t)-Z_{\mathrm{spec}}(t)
 =A(s)\,t^{\,1-\frac{1}{2s}}+o\!\left(t^{\,1-\frac{1}{2s}}\right),
\qquad
A(s):=D(s)\,\frac{\Gamma\!\left(\frac{1}{2s}\right)}{s}
 =\frac{4^s\,\Gamma(\frac12+s)\,\Gamma(\frac{1}{2s})}
 {s\sqrt{\pi}\,\Gamma(1-s)\,\pi^{2s}}>0 .
\;}
\tag{0.12}
\]
More precisely, writing \(W(s):=\Gamma(\frac{1}{2s})/s\),
\[
Z_{\mathrm{spec}}(t)=W(s)\,t^{-\frac{1}{2s}}
 +2\sum_{m=1}^{M}\frac{(-1)^m}{m!}\zeta(-2sm)\,t^m+O\!\left(t^{M+\frac12}\right)
\tag{0.13}
\]
for every integer \(M\ge1\); in particular \(Z_{\mathrm{spec}}(t)
=W(s)t^{-1/(2s)}-2\zeta(-2s)t+O(t^2)\). The exponent \(1-\frac{1}{2s}\) in (0.12) is neither the Weyl exponent \(-\frac{1}{2s}\) nor an integer \(m\ge1\), so the term \(A(s)t^{1-1/(2s)}\) is absent from the spectral expansion (0.13). Hence
\[
\lim_{t\downarrow0}t^{\,\frac{1}{2s}-1}
 \bigl(Z_{\mathrm{geo}}(t)-Z_{\mathrm{spec}}(t)\bigr)=A(s)>0.
\tag{0.14}
\]
At the threshold \(s=\frac12\) one has \(D(\frac12)=\frac{2}{\pi^2}\),
\(A(\frac12)=\frac{4}{\pi^2}\), and the exponent is \(0\):
\[
Z_{\mathrm{geo}}(t)=\frac{2}{t}+\frac{4}{\pi^2}+o(1),
\qquad
Z_{\mathrm{spec}}(t)=\frac{2}{t}+O(t).
\tag{0.15}
\]
Thus \(s=\frac12\) separates three regimes for the heat-trace difference: it vanishes as \(t\downarrow0\) for \(s>\frac12\), tends to the positive constant \(4/\pi^2\) at \(s=\frac12\), and diverges (subleading to the Weyl term) for \(0<s<\frac12\).

---

## 1. Setting and relation to the archive

On \(S^1=\mathbb R/2\pi\mathbb Z\) with the round metric \(d\theta^2\), the Laplace--Beltrami operator is \(\Delta=-d^2/d\theta^2\le0\), and the orthonormal Fourier basis of \(L^2(S^1,d\theta)\) is \(e_n(\theta)=(2\pi)^{-1/2}e^{in\theta}\), \(n\in\mathbb Z\). The nonnegative operator \(-\Delta\) has eigenvalues \(n^2\), and its spectral fractional power \((-\Delta)^s\) has eigenvalues \(|n|^{2s}\).

The archived Part VIII (Lemmas 3.1--3.2 and Theorem 3.5 of `results/fractional_differential_geometry_findings.tex`) defines on a closed Riemannian \(n\)-manifold
\[
C_{n,s}=\frac{4^s s\,\Gamma(\frac n2+s)}{\pi^{n/2}\Gamma(1-s)},
\qquad
L^{\mathrm{norm}}_{g,s}f(x)=C_{n,s}\,\mathrm{PV}\!\int_M
 \frac{f(x)-f(y)}{d_g(x,y)^{n+2s}}\,d\operatorname{Vol}_g(y).
\]
For \(n=1\) this is (0.2). The same archive proves that \(L^{\mathrm{norm}}_{g,s}\) and \(-\Delta_g^s\) have principal symbol \(|\xi|^{2s}\), while its Open point 4 asks about non-spectral fractional Laplacians and their different small-time heat asymptotics. The follow-up report `swarm_smy52qsdd_m4` computed the local lower-order symbol of \(L^{\mathrm{norm}}_{g,s}-(-\Delta)^s\) on \(n\ge2\) and recorded a nonzero global constant shift in the numerical spectrum on \(S^2,S^3\) (Remark 6.1 there), without evaluating it. The present report computes the spectrum and heat trace exactly in the basic curved compact model \(S^1\): on the circle the global constant shift is the exact number \(-D(s)\) of (0.8), and it produces the new fractional heat-trace term (0.12).

For \(0<s<1\), the integral (0.2) is well defined on \(C^2\) functions: near \(\theta=0\), \(f(x)-f(x+\theta)=-f'(x)\theta+O(\theta^2)\), the odd first term is killed by the symmetric principal value, and the even remainder is \(O(\theta^{1-2s})\), which is integrable because \(2-1-2s=1-2s>-1\) iff \(s<1\). All boundary contributions at \(\theta=\pm\pi\) are finite because \(|\pi|^{-1-2s}<\infty\).

---

## 2. Exact Fourier eigenvalues

### Lemma 2.1 (two classical integrals)

Let \(0<s<1\). Then
\[
\int_0^\infty(1-\cos u)\,u^{-1-2s}\,du
 =\frac{\pi}{2\,\Gamma(1+2s)\,\sin(\pi s)}=:C(s),
\tag{2.1}
\]
and
\[
2\,C_{1,s}\,C(s)=1.
\tag{2.2}
\]

*Proof.* Integrate by parts with \(v=-u^{-2s}/(2s)\) and \(f(u)=1-\cos u\):
\[
\int_0^\infty(1-\cos u)u^{-1-2s}\,du
 =\frac{1}{2s}\int_0^\infty u^{-2s}\sin u\,du .
\tag{2.3}
\]
The boundary terms vanish at both ends: at \(0\), \((1-\cos u)u^{-2s}=O(u^{2-2s})\to0\) because \(s<1\); at \(\infty\), \(u^{-2s}\to0\) because \(s>0\). The last integral is the classical sine integral
\[
\int_0^\infty u^{\mu-1}\sin u\,du=\Gamma(\mu)\sin\frac{\pi\mu}{2},
\qquad -1<\operatorname{Re}\mu<1,
\tag{2.4}
\]
with \(\mu=1-2s\in(-1,1)\), obtained for \(0<\mu<1\) by integration of \(e^{-au}\) and continuation in \(\mu\); at \(\mu=0\) it equals \(\pi/2\). Thus
\[
C(s)=\frac{1}{2s}\,\Gamma(1-2s)\cos(\pi s).
\tag{2.5}
\]
Using the reflection formula \(\Gamma(2s)\Gamma(1-2s)=\pi/\sin(2\pi s)=\pi/(2\sin(\pi s)\cos(\pi s))\) and \(\Gamma(1+2s)=2s\Gamma(2s)\) gives
\[
\Gamma(1-2s)\cos(\pi s)=\frac{\pi}{2\Gamma(2s)\sin(\pi s)}
 =\frac{\pi\,s}{\Gamma(1+2s)\sin(\pi s)},
\]
which inserted into (2.5) yields (2.1) (the value at \(s=\frac12\) follows by continuity and equals \(\pi/2\)).

For (2.2), by the duplication formula
\(\Gamma(1+2s)=2^{2s}\Gamma(\frac12+s)\Gamma(1+s)/\sqrt{\pi}\) together with
\(\sin(\pi s)=\pi/(\Gamma(s)\Gamma(1-s))\),
\[
2C_{1,s}C(s)
 =\frac{2\cdot 4^s s\,\Gamma(\frac12+s)}{\sqrt{\pi}\,\Gamma(1-s)}
 \cdot\frac{\pi}{2\,\Gamma(1+2s)\sin(\pi s)}
 =\frac{4^s s\,\Gamma(\frac12+s)\pi}
 {\sqrt{\pi}\,\Gamma(1-s)\Gamma(1+2s)\sin(\pi s)}
 =1 .
\]
One checks directly: \(\Gamma(1+2s)\sin(\pi s)=\frac{2^{2s}\Gamma(\frac12+s)\,\Gamma(1+s)}{\sqrt{\pi}}\cdot\frac{\pi}{\Gamma(s)\Gamma(1-s)}
=\frac{2^{2s}\Gamma(\frac12+s)\,s\,\pi}{\Gamma(1-s)}\); substituting cancels \(\Gamma(1-s)\), \(\sqrt\pi\), and \(4^s/2^{2s}=1\). \(\square\)

### Theorem 2.2 (eigenvalues)

For every \(0<s<1\), every \(n\in\mathbb Z\),
\[
L_s e_n=\Lambda_n(s)e_n,\qquad
\Lambda_0(s)=0,\qquad
\Lambda_n(s)=2C_{1,s}n^{2s}\bigl[C(s)-\mathcal I_s(n\pi)\bigr]\quad(n\ge1).
\tag{2.6}
\]
Equivalently,
\[
\Lambda_n(s)=n^{2s}-2C_{1,s}\,n^{2s}\mathcal I_s(n\pi),
\qquad
0<\Lambda_n(s)<n^{2s}.
\tag{2.7}
\]

*Proof.* For \(n=0\) the two terms in the integral cancel. For \(n\ge1\), write \(y=x+\theta\) in (0.2):
\[
L_s e_n(x)=C_{1,s}e^{inx}\int_{-\pi}^{\pi}
 (1-e^{in\theta})|\theta|^{-1-2s}\,d\theta .
\tag{2.8}
\]
The imaginary part \(\int_{-\pi}^{\pi}\sin(n\theta)|\theta|^{-1-2s}d\theta\) vanishes because the integrand is odd; hence the multiplier is real and equals
\[
C_{1,s}\cdot 2\int_0^\pi(1-\cos n\theta)\,\theta^{-1-2s}\,d\theta .
\tag{2.9}
\]
Split \(\int_0^\pi=\int_0^\infty-\int_\pi^\infty\) and substitute \(u=n\theta\):
\[
2\int_0^\pi(1-\cos n\theta)\theta^{-1-2s}\,d\theta
 =2n^{2s}\bigl[C(s)-\mathcal I_s(n\pi)\bigr],
\tag{2.10}
\]
which gives the first identity in (2.6). By (2.2), \(2C_{1,s}C(s)=1\), giving the first identity in (2.7).

Finally, \(\mathcal I_s(n\pi)>0\) because the integrand is nonnegative and positive on \((n\pi,n\pi+2\pi)\), while
\[
C(s)-\mathcal I_s(n\pi)=\int_0^{n\pi}(1-\cos u)\,u^{-1-2s}\,du>0,
\]
so \(0<\Lambda_n(s)<n^{2s}\). \(\square\)

Since the Fourier basis is complete and \(\Lambda_n(s)\to\infty\) (proved in Theorem 3.2 below), (2.6) identifies \(L_s\), initially defined on trigonometric polynomials, with its unique self-adjoint extension diagonal in the Fourier basis. Its heat operator \(e^{-tL_s}\) is trace class for every \(t>0\).

**Remark 2.3 (computational form of \(\mathcal I_s\)).** For numerical evaluation one may use
\[
\mathcal I_s(x)=\frac{x^{-2s}}{2s}
 -\operatorname{Re}\!\bigl[(-i)^{2s}\,\Gamma(-2s,-ix)\bigr],
\qquad x>0,
\tag{2.11}
\]
where \(\Gamma(\nu,z)\) is the upper incomplete Gamma function and the power \((-i)^{2s}\) is the principal branch. This follows by rotating the ray in \(\int_x^\infty e^{iu}u^{-1-2s}du\); it is used only in `verify.py`, not in the proofs.

---

## 3. Large-frequency asymptotic and the exact non-compact defect

### Lemma 3.1 (integration-by-parts expansion of \(\mathcal I_s\))

For \(0<s<1\) and \(x\to\infty\),
\[
\mathcal I_s(x)
 =\frac{x^{-2s}}{2s}
 +\frac{\sin x}{x^{1+2s}}
 -\frac{(1+2s)\cos x}{x^{2+2s}}
 -\frac{(1+2s)(2+2s)\sin x}{x^{3+2s}}
 +O(x^{-4-2s}).
\tag{3.1}
\]
In particular, at \(x=n\pi\) (\(n\ge1\)),
\[
\mathcal I_s(n\pi)
 =\frac{(n\pi)^{-2s}}{2s}
 -(1+2s)(-1)^n (n\pi)^{-2-2s}
 +O(n^{-4-2s}).
\tag{3.2}
\]

*Proof.* Write
\[
\mathcal I_s(x)=\int_x^\infty u^{-1-2s}du-\int_x^\infty \cos u\,u^{-1-2s}du
 =\frac{x^{-2s}}{2s}-I_c(x),
\]
where \(I_c(x):=\int_x^\infty\cos u\,u^{-1-2s}du\). Integration by parts with \(f(u)=u^{-1-2s}\) gives
\[
I_c(x)=-\frac{\sin x}{x^{1+2s}}+(1+2s)J_2(x),
\qquad
J_2(x)=\int_x^\infty\frac{\sin u}{u^{2+2s}}\,du .
\]
Integrating \(J_2\) by parts with \(\sin u=-(\cos u)'\),
\[
J_2(x)=\frac{\cos x}{x^{2+2s}}-(2+2s)J_3(x),
\qquad
J_3(x)=\int_x^\infty\frac{\cos u}{u^{3+2s}}\,du .
\]
A further integration by parts gives \(J_3(x)=-\sin x\,x^{-3-2s}+O(x^{-4-2s})\), hence
\[
J_2(x)=\frac{\cos x}{x^{2+2s}}+(2+2s)\frac{\sin x}{x^{3+2s}}+O(x^{-4-2s}),
\]
and inserting this into \(I_c\) yields
\[
I_c(x)=-\frac{\sin x}{x^{1+2s}}
+\frac{(1+2s)\cos x}{x^{2+2s}}
+\frac{(1+2s)(2+2s)\sin x}{x^{3+2s}}
+O(x^{-4-2s}).
\]
Thus \(\mathcal I_s=x^{-2s}/(2s)-I_c\) gives (3.1). At \(x=n\pi\), \(\sin(n\pi)=0\) and \(\cos(n\pi)=(-1)^n\), so (3.2) follows. All \(O\)-constants depend only on \(s\). \(\square\)

### Theorem 3.2 (spectral defect)

For every \(0<s<1\), as \(n\to\infty\),
\[
\Lambda_n(s)=n^{2s}-D(s)+E(s)(-1)^n n^{-2}+O(n^{-4}),
\tag{3.3}
\]
with \(D(s),E(s)\) as in (0.8), both strictly positive.

*Proof.* Multiply (3.2) by \(2C_{1,s}n^{2s}\) and subtract from \(n^{2s}\) using (2.7):
\[
n^{2s}-\Lambda_n(s)
 =2C_{1,s}n^{2s}\mathcal I_s(n\pi)
 =2C_{1,s}n^{2s}\left[\frac{(n\pi)^{-2s}}{2s}
 -(1+2s)(-1)^n(n\pi)^{-2-2s}+O(n^{-4-2s})\right].
\]
The first term is
\[
2C_{1,s}n^{2s}\frac{(n\pi)^{-2s}}{2s}=\frac{C_{1,s}}{s\pi^{2s}}
 =\frac{4^s\Gamma(\frac12+s)}
 {\sqrt{\pi}\,\Gamma(1-s)\,\pi^{2s}}=D(s).
\]
The second is
\[
-2C_{1,s}(1+2s)(-1)^n n^{2s}(n\pi)^{-2-2s}
 =-E(s)(-1)^n n^{-2}
 =E(s)(-1)^{n+1}n^{-2}.
\]
Hence \(n^{2s}-\Lambda_n=D(s)+E(s)(-1)^{n+1}n^{-2}+O(n^{-4})\), which is (3.3). Positivity of \(D,E\) is immediate from \(\Gamma>0\) and \(0<s<1\). \(\square\)

**Corollary 3.3 (non-compact spectral defect).**
Let \(P_0\) be the orthogonal projection onto constants in \(L^2(S^1)\). On the mean-zero subspace, the bounded self-adjoint operator
\[
B_s:=(-\Delta)^s-L_s
\tag{3.4}
\]
has eigenvalues \(n^{2s}-\Lambda_n(s)=D(s)+O(n^{-2})>0\), each of multiplicity two, and
\[
B_s=D(s)(I-P_0)+K_s,
\tag{3.5}
\]
where \(K_s\) is self-adjoint and trace class (its eigenvalues on the \(\pm n\) pair are \(-E(s)(-1)^n n^{-2}+O(n^{-4})\), summable). In particular \(B_s\) is not compact on the mean-zero subspace: the two operators \(L_s\) and \((-\Delta)^s\), despite having the same principal symbol and the same order, differ by a non-compact order-zero operator whose essential spectrum contains \(D(s)\).

*Proof.* Immediate from (3.3). Trace class follows from \(\sum_{n\ge1}n^{-2}<\infty\) with multiplicity two. \(\square\)

**Remark 3.4 (cut locus vs local symbol).** In dimension \(n\ge2\), the follow-up `swarm_smy52qsdd_m4` proved that the local Kohn--Nirenberg symbol of \(L^{\mathrm{norm}}_{g,s}-(-\Delta)^s\) has first lower-order term of order \(2s-2\), proportional to scalar/Ricci curvature, and noted a nonzero global constant \(C_0\) in numerical spectra on \(S^2,S^3\) not explained by the local symbol. On the circle \(n=1\) the local curvature terms vanish identically (flatness), and Theorem 3.2 exhibits the exact global defect: the constant \(C_0\) equals \(-D(s)\), accompanied by the alternating \(E(s)(-1)^n n^{-2}\) term generated by the antipodal cut-locus cusp of the geodesic distance. Thus the global defect is not a numerical artifact; it is an exact non-compact spectral shift.

---

## 4. Heat trace and the sharp fractional term

### Lemma 4.1 (Mellin expansion of the spectral heat trace)

Let \(0<s<1\) and \(M\ge1\). As \(t\downarrow0\),
\[
Z_{\mathrm{spec}}(t):=1+2\sum_{n=1}^\infty e^{-t n^{2s}}
 =\frac{\Gamma(\frac{1}{2s})}{s}\,t^{-\frac{1}{2s}}
 +2\sum_{m=1}^{M}\frac{(-1)^m}{m!}\zeta(-2sm)\,t^m
 +O\!\left(t^{M+\frac12}\right).
\tag{4.1}
\]
In particular,
\[
\sum_{n=1}^\infty e^{-t n^{2s}}
 =\frac{\Gamma(\frac{1}{2s})}{2s}\,t^{-\frac{1}{2s}}
 -\frac12+O(t),\qquad t\downarrow0.
\tag{4.2}
\]

*Proof.* For \(c>1/(2s)\), insert the Mellin representation
\(e^{-y}=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(z)y^{-z}dz\)
with \(y=t n^{2s}\) and sum absolutely (justified by
\(\int_{c-i\infty}^{c+i\infty}|\Gamma(z)|\,|t^{-z}|\sum_n n^{-2s\operatorname{Re}z}<\infty\)):
\[
S(t):=\sum_{n=1}^\infty e^{-t n^{2s}}
 =\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
 \Gamma(z)\,\zeta(2sz)\,t^{-z}\,dz .
\tag{4.3}
\]
Shift the contour to \(\operatorname{Re}z=-M-\frac12<0\). The poles crossed are \(z=\frac1{2s}\) (simple pole of \(\zeta(2sz)\) with residue \(\frac1{2s}\)) and \(z=0,-1,\dots,-M\) (simple poles of \(\Gamma\)). Their residues are:
\[
z=\frac1{2s}:\quad
 \Gamma\!\left(\frac1{2s}\right)t^{-1/(2s)}\frac{1}{2s};
\]
\[
z=-m\ (0\le m\le M):\quad
 \frac{(-1)^m}{m!}\,\zeta(-2sm)\,t^m
 \quad\text{(with }\zeta(0)=-\tfrac12\text{ for }m=0\text{)}.
\]
The remaining vertical integral is \(O(t^{M+1/2})\) by the standard polynomial growth of \(\zeta\) on vertical lines and exponential decay of \(\Gamma\). This gives (4.2) and, after multiplying by \(2\) and adding \(1\), (4.1). \(\square\)

### Theorem 4.2 (heat-trace difference)

Let \(0<s<1\). With \(Z_{\mathrm{geo}},Z_{\mathrm{spec}}\) as in (0.11) and \(A(s)\) as in (0.12), as \(t\downarrow0\),
\[
Z_{\mathrm{geo}}(t)-Z_{\mathrm{spec}}(t)
 =A(s)\,t^{\,1-\frac{1}{2s}}+O\!\left(t+t^{\,2-\frac{1}{2s}}\right).
\tag{4.4}
\]
Consequently
\[
\lim_{t\downarrow0}t^{\,\frac{1}{2s}-1}\bigl(Z_{\mathrm{geo}}(t)-Z_{\mathrm{spec}}(t)\bigr)
 =A(s)>0.
\tag{4.5}
\]

*Proof.* Put \(a_n:=a_n(s):=\Lambda_n(s)-n^{2s}\). By Theorem 3.2,
\[
a_n=-D(s)+r_n,\qquad r_n=O(n^{-2}),\qquad \sup_{n\ge1}|a_n|<\infty.
\tag{4.6}
\]
Then
\[
Z_{\mathrm{geo}}(t)-Z_{\mathrm{spec}}(t)
 =2\sum_{n=1}^\infty e^{-t n^{2s}}\bigl(e^{-t a_n}-1\bigr).
\tag{4.7}
\]
Since \(|a_n|\le M_0\), Taylor's formula gives
\(e^{-t a}-1=-ta+O(t^2)\) uniformly in \(|a|\le M_0\), for \(0<t\le1\). Thus
\[
Z_{\mathrm{geo}}(t)-Z_{\mathrm{spec}}(t)
 =-2t\sum_{n=1}^\infty e^{-t n^{2s}}a_n
 +O\!\left(t^2\sum_{n=1}^\infty e^{-t n^{2s}}\right).
\tag{4.8}
\]
Using \(a_n=-D(s)+r_n\) and \(|r_n|\le C_r n^{-2}\),
\[
-2t\sum_{n\ge1}e^{-t n^{2s}}a_n
 =2tD(s)\sum_{n\ge1}e^{-t n^{2s}}
 -2t\sum_{n\ge1}e^{-t n^{2s}}r_n .
\tag{4.9}
\]
By (4.2) the first term equals
\[
2tD(s)\left[\frac{\Gamma(\frac{1}{2s})}{2s}t^{-\frac{1}{2s}}-\frac12+O(t)\right]
 =A(s)\,t^{\,1-\frac{1}{2s}}+O(t),
\qquad
A(s)=\frac{D(s)\Gamma(\frac{1}{2s})}{s}.
\]
For the second term, \(\bigl|\sum_{n\ge1}e^{-t n^{2s}}r_n\bigr|\le C_r\sum_{n\ge1}n^{-2}=C_r\zeta(2)\), so it is \(O(t)\). Finally, by (4.2),
\[
t^2\sum_{n\ge1}e^{-t n^{2s}}
 =t^2\left[\frac{\Gamma(\frac{1}{2s})}{2s}t^{-\frac{1}{2s}}-\frac12+O(t)\right]
 =O\!\left(t^{\,2-\frac{1}{2s}}\right)+O(t^2).
\]
Collecting gives (4.4). Both error terms are \(o(t^{1-1/(2s)})\) as \(t\downarrow0\): \(t/t^{1-1/(2s)}=t^{1/(2s)}\to0\) and \(t^{2-1/(2s)}/t^{1-1/(2s)}=t\to0\). Hence (4.5) follows because \(A(s)>0\). \(\square\)

### Corollary 4.3 (sharpness: the term is absent in the spectral expansion)

For every \(0<s<1\), the exponent \(\theta(s):=1-\frac{1}{2s}\) is neither the Weyl exponent \(-\frac{1}{2s}\) nor an integer \(m\ge1\); it equals \(0\) precisely when \(s=\frac12\), and then the constant term of \(Z_{\mathrm{spec}}\) is zero by (4.1). Hence the term \(A(s)t^{\theta(s)}\) in (0.12) cannot be absorbed into the spectral expansion (4.1). It is a genuine non-spectral heat-trace coefficient, with the exact positive constant \(A(s)\). At \(s=\frac12\), \(D(\frac12)=2/\pi^2\), \(A(\frac12)=4/\pi^2\), and (4.4) gives \(Z_{\mathrm{geo}}(t)=Z_{\mathrm{spec}}(t)+4/\pi^2+O(t)=2/t+4/\pi^2+O(t)\).

*Proof.* The only explicitly occurring powers in (4.1) are \(t^{-1/(2s)}\) and \(t^m\) with integers \(m\ge1\); since the remainder is \(O(t^{M+1/2})\) for every \(M\), no other fixed exponent occurs in the asymptotic expansion. If \(1-1/(2s)=m\ge1\) then \(1/(2s)=1-m\le0\), impossible for \(s>0\). Equality \(1-1/(2s)=-1/(2s)\) would give \(1=0\). At \(s=\frac12\), (4.1) with \(M=1\) gives \(Z_{\mathrm{spec}}=2/t-2\zeta(-1)t+O(t^2)=2/t+O(t)\) (constant term cancels because \(1+2(-1/2)=0\)). The values \(D(\frac12),A(\frac12)\) follow from \(\Gamma(1)=1\), \(\Gamma(\frac12)=\sqrt\pi\), \(\Gamma(3/2)=\sqrt\pi/2\). \(\square\)

---

## 5. Deterministic verification

`verify.py` (Python 3 with SymPy and mpmath) checks, deterministically:

1. the symbolic identities \(2C_{1,s}C(s)=1\) and the equality of the two forms of \(D(s)\);
2. exact eigenvalue identity (2.6): for \(s\in\{\frac14,\frac12,\frac34\}\), \(n\in\{1,2,5,10\}\), it compares a direct high-precision quadrature of \(2C_{1,s}\int_0^\pi(1-\cos n\theta)\theta^{-1-2s}d\theta\) with the formula involving \(\mathcal I_s(n\pi)\), and checks \(0<\Lambda_n<n^{2s}\);
3. the asymptotic (3.3): for \(n=10,20,40,80\), it checks the alternating \(E(s)(-1)^n n^{-2}\) term and the \(O(n^{-4})\) remainder (observed remainder/n\(^{-4}\) is bounded);
4. the heat-trace law (4.5): for \(s\in\{0.6,0.75,0.85\}\) and decreasing \(t\), it sums (0.11) using the exact eigenvalues and verifies that \((Z_{\mathrm{geo}}-Z_{\mathrm{spec}})/(A(s)t^{1-1/(2s)})\) increases to \(1\) within \(2\%\); for \(s=\frac12\) it verifies the constant limit \(4/\pi^2\) within \(0.2\%\).

The saved output `verify_output.txt` ends in `ALL CHECKS PASSED`.

---

## 6. Scope and limitations

- The theorem is for the circle \(S^1\) and the geodesic-distance kernel, \(0<s<1\). It does not treat higher-dimensional global constant shifts \(C_0\), which remain open beyond the numerical fits of `swarm_smy52qsdd_m4`.
- The exact eigenvalue formula (0.5) is an integral/Gamma expression; no elementary closed form in \(n\) is claimed.
- No claim of literature priority is made, and no nonlinear/PDE consequence is claimed.
- The numerical part of `verify.py` is corroboration of identities proved analytically; the proofs are in Sections 2--4.

---

## 7. References to classical background

Standard inputs are Fourier analysis on the circle, the Gamma/Beta reflection and duplication formulas, the classical sine integral (2.4), the Mellin inversion formula and elementary analytic properties of the Riemann zeta function, and the standard equivalence between the principal symbol of (0.2) and \(|\xi|^{2s}\). See `sources.md` for the separation of classical, archived, and new material.
