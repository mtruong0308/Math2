# Exact integer-order spectral fractional resistance on the round two-sphere

**Member:** `m5` — **swarm:** `smy52qsdd` — **direction:** `d8` (target DG7 / DG10, Part VII).
**Status:** complete, self-contained theorem and proof with explicit constants; deterministic verification in `verify.py` (output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made; provenance is separated in `sources.md`.

---

## 0. Result in one page

Let \(S^2\subset\mathbb R^3\) be the unit round sphere, with geodesic distance \(d_{S^2}\), Laplace–Beltrami operator \(\Delta_{S^2}\le 0\), nonnegative operator \(L=-\Delta_{S^2}\), eigenvalues \(\lambda_l=l(l+1)\) \((l\ge 1)\), and spectral fractional Green resistance \(R_s\) of the archived Part VII. For \(\gamma=d_{S^2}(x,y)\in[0,\pi]\), the archived formula (6.4) is
$$
R_s^{S^2}(\gamma)=\frac{1}{2\pi}\sum_{l=1}^{\infty}
\frac{2l+1}{[l(l+1)]^s}\bigl(1-P_l(\cos\gamma)\bigr),
\qquad s>1,
\tag{0.1}
$$
where \(P_l\) is the Legendre polynomial.

The archived open points 2 and 3 of Part VII concern (i) the geometric tensor \(Q_s\) in the quadratic regime \(s>2=n/2+1\), and (ii) the next \(d^2\) constant at the critical value \(s=n/2+1=2\), together with the polyhomogeneous expansions when \(2s-n\) is an integer \(>2\). This report settles these points explicitly on \(S^2\) at integer orders.

**Theorem A (exact critical resistance at \(s=2\)).** For every \(\gamma\in[0,\pi]\),
$$
\boxed{\ R_2^{S^2}(\gamma)
 =\frac{1}{2\pi}\left(\frac{\pi^2}{6}-\operatorname{Li}_2\!\left(\cos^2\frac{\gamma}{2}\right)\right)\ }
\tag{A.1}
$$
and, equivalently, with \(u=\sin^2(\gamma/2)\in[0,1]\),
$$
R_2^{S^2}(\gamma)=\frac{1}{2\pi}\sum_{k=1}^{\infty}\frac{u^k}{k}
\left(\frac1k-\log u\right)
\tag{A.2}
$$
(the value at \(u=1\) is the limit \(\pi/12\)). In particular,
$$
R_2^{S^2}(\pi/2)=\frac{\pi}{24}+\frac{(\log 2)^2}{4\pi},
\qquad R_2^{S^2}(\pi)=\frac{\pi}{12},
\qquad R_2^{S^2}(0)=0,
\tag{A.3}
$$
and the exact small-distance expansion is
$$
\boxed{\ 
R_2^{S^2}(\gamma)
 =\frac{\gamma^2}{4\pi}\log\frac1\gamma
 +\frac{1+2\log 2}{8\pi}\,\gamma^2
 +\frac{\gamma^4}{96\pi}\log\frac1\gamma
 +\frac{3+4\log 2}{384\pi}\,\gamma^4
 +O\!\left(\gamma^6\log\frac1\gamma\right).
\ }
\tag{A.4}
$$
Thus the archived leading coefficient \(C_2=1/(4\pi)\) is recovered and the next \(d^2\) constant is exactly \((1+2\log 2)/(8\pi)\).

**Theorem B (quadratic tensor \(Q_s\) on \(S^2\) at integer orders).** For every real \(s>2\),
$$
\boxed{\ Q_s^{S^2}(x)=\frac{\Sigma(s-1)}{8\pi}\,g_{S^2}\ },
\qquad
\Sigma(\sigma):=\sum_{l=1}^{\infty}\frac{2l+1}{[l(l+1)]^\sigma}.
\tag{B.1}
$$
In particular \(Q_s\) has no traceless part on \(S^2\), and at integer orders
$$
\Sigma(2)=1,\qquad
\Sigma(3)=2\zeta(3)-2,\qquad
\Sigma(4)=5-4\zeta(3),
\tag{B.2}
$$
so that
$$
Q_3=\frac{1}{8\pi}\,g_{S^2},\qquad
Q_4=\frac{2\zeta(3)-2}{8\pi}\,g_{S^2},\qquad
Q_5=\frac{5-4\zeta(3)}{8\pi}\,g_{S^2}.
\tag{B.3}
$$

**Theorem C (polyhomogeneous expansion at \(s=3\), where \(2s-n=4\)).** For every \(\gamma\in(0,\pi]\),
$$
\boxed{\ 
R_3^{S^2}(\gamma)=\frac{1}{2\pi}\int_{\cos^2(\gamma/2)}^{1}
\left[
\frac{\frac{\pi^2}{6}-\operatorname{Li}_2(v)}{1-v}
+\frac{\log(1-v)}{v}
\right]\,dv\ }
\tag{C.1}
$$
(and \(R_3(0)=0\)). Consequently, as \(\gamma\downarrow0\),
$$
\boxed{\ 
R_3^{S^2}(\gamma)
 =\frac{\gamma^2}{8\pi}
 -\frac{\gamma^4}{64\pi}\log\frac1\gamma
 -\frac{2+3\log 2}{192\pi}\,\gamma^4
 +O\!\left(\gamma^6\log\frac1\gamma\right).
\ }
\tag{C.2}
$$
The coefficient \(1/(8\pi)\) of \(\gamma^2\) agrees with \(Q_3\) in (B.3); the first non-smooth term occurs at order \(\gamma^4=(2s-n)\), with exact coefficient \(-1/(64\pi)\).

---

## 1. Setting, conventions and archived inputs

We work on the unit sphere \(S^2\) with its standard round metric. The Laplace–Beltrami operator is nonpositive, \(\Delta_{S^2}\le 0\); we write \(L=-\Delta_{S^2}\ge0\). Its spectrum is
$$
L\,Y_l= l(l+1)\,Y_l,\qquad l=0,1,2,\dots,
\qquad \dim\{Y_l\}=2l+1,
$$
and the zonal addition theorem gives, for \(x,y\in S^2\) at distance \(\gamma=d_{S^2}(x,y)\),
$$
\sum_{m=1}^{2l+1} Y_{lm}(x)Y_{lm}(y)=\frac{2l+1}{4\pi}P_l(\cos\gamma)
\tag{1.1}
$$
for an \(L^2\)-orthonormal real spherical-harmonic basis. For \(s>1=n/2\), the archived Part VII (equation (2.1) and Proposition 5(2), equation (6.4)) defines
$$
G_s(x,y)=\sum_{l=1}^{\infty}\sum_{m=1}^{2l+1}
\frac{Y_{lm}(x)Y_{lm}(y)}{[l(l+1)]^s}
=\frac{1}{4\pi}\sum_{l=1}^{\infty}
\frac{2l+1}{[l(l+1)]^s}P_l(\cos\gamma)
\tag{1.2}
$$
and \(R_s(x,y)=G_s(x,x)+G_s(y,y)-2G_s(x,y)\). Rotational invariance makes \(G_s(x,x)=G_s(\gamma=0)\) and \(R_s(x,y)=R_s(\gamma)\) functions of \(\gamma\) only; in particular, for \(s>1\),
$$
R_s^{S^2}(\gamma)=2\bigl(G_s(0)-G_s(\gamma)\bigr),
\qquad
R_s^{S^2}(\gamma)=\frac{1}{2\pi}\sum_{l=1}^{\infty}
\frac{2l+1}{[l(l+1)]^s}\bigl(1-P_l(\cos\gamma)\bigr).
\tag{1.3}
$$
This is exactly the archived formula (6.4). We also use the archived local asymptotics (Part VII, Theorem 2):
* for \(s>n/2+1=2\), \(R_s(x,\exp_x v)=Q_s(x)(v,v)+o(|v|^2)\), with
  \(Q_s(x)(v,v)=\sum_{l\ge1,m}\lambda_l^{-s}(dY_{lm}(x)(v))^2\);
* at \(s=n/2+1=2\), the leading term is \(C_2\gamma^2\log(1/\gamma)\) with
  \(C_2=1/(4^{1}\pi^{1}\Gamma(2))=1/(4\pi)\).

Both statements are inputs; the new content is the exact evaluation and the next coefficients.

---

## 2. The order-one and order-two Green kernels on \(S^2\)

Put \(z=\cos\gamma\in[-1,1]\). The radial Laplacian on zonal functions of \(\gamma\) is the Legendre operator
$$
\Delta_{S^2} f(z)
 = f''(\gamma)+\cot\gamma\,f'(\gamma)
 = \frac{d}{dz}\bigl[(1-z^2)\,\frac{d}{dz}f(z)\bigr]
 =: \mathcal L f(z).
\tag{2.1}
$$
Indeed, with \(z=\cos\gamma\), \(d/d\gamma=-\sin\gamma\,d/dz\), and a direct computation gives (2.1). Note that \(\mathcal L P_l=-l(l+1)P_l\).

### Lemma 2.1 (first Green kernel)
Define, for \(z\in[-1,1)\) and \(z\ne 1\),
$$
\mathcal G_1(z)
 :=-\frac{1}{4\pi}\Bigl(\log(1-z)-(\log 2-1)\Bigr).
\tag{2.2}
$$
Then:
1. \(\mathcal G_1\) is the unique mean-zero solution on \(\mathbb S^2\) of
   \[
   -\Delta_{S^2}\mathcal G_1=\delta_{\{y\}}-\frac{1}{4\pi},
   \qquad \int_{S^2}\mathcal G_1(z)\,d\operatorname{vol}=0,
   \tag{2.3}
   \]
   and therefore \(\mathcal G_1(\cos d(x,y))\) equals the spectral Green kernel
   \(\frac{1}{4\pi}\sum_{l=1}^{\infty}\frac{2l+1}{l(l+1)}P_l(\cos d(x,y))=G_1(x,y)\).
2. With \(z=\cos\gamma\),
   \[
   \Delta_{S^2}\mathcal G_1(z)=\frac{1}{4\pi}
   \quad\text{for }z\in(-1,1),
   \qquad
   \mathcal G_1(z)=-\frac{1}{2\pi}\log\gamma+O(1)
   \quad(\gamma\downarrow0).
   \tag{2.4}
   \]

**Proof.** Using \(\frac{d}{dz}\log(1-z)=-\frac1{1-z}\), one has
\[
\mathcal L\log(1-z)
 =\frac{d}{dz}\left[(1-z^2)\left(-\frac1{1-z}\right)\right]
 =\frac{d}{dz}[-(1+z)]=-1.
\]
Hence, for \(z\in(-1,1)\),
\[
\Delta_{S^2}\mathcal G_1(z)
 =-\frac{1}{4\pi}\,\mathcal L\log(1-z)
 =\frac{1}{4\pi}.
\]
Near \(z=1\), \(1-\cos\gamma=2\sin^2(\gamma/2)=\frac{\gamma^2}{2}(1+O(\gamma^2))\), so
\(\log(1-z)=2\log\gamma-\log 2+O(\gamma^2)\) and
\(\mathcal G_1(z)=-\frac1{2\pi}\log\gamma+O(1)\). In two dimensions
\(\Delta\log|v|=2\pi\delta_0\) distributionally; hence
\(\Delta\mathcal G_1=\frac{1}{4\pi}-\delta\) on \(S^2\). Moreover,
\[
\frac12\int_{-1}^{1}\log(1-z)\,dz
=\frac12\int_0^2\log t\,dt
=\frac12(2\log2-2)=\log2-1,
\tag{2.5}
\]
since \(t=1-z\) and \(\int_0^2\log t\,dt=[t\log t-t]_0^2=2\log2-2\). Thus the constant in (2.2) makes the spherical mean of \(\mathcal G_1\) equal to zero. Uniqueness of the mean-zero solution of (2.3) (the kernel of \(\Delta_{S^2}\) consists of constants) identifies \(\mathcal G_1\) with the spectral Green kernel \(G_1\). ∎

### Lemma 2.2 (second Green kernel)
Define
$$
\mathcal G_2(z)
 :=\frac{1}{4\pi}\left[
   \operatorname{Li}_2\!\left(\frac{1+z}{2}\right)
   -\left(\frac{\pi^2}{6}-1\right)
 \right],\qquad z\in[-1,1],
\tag{2.6}
$$
where \(\operatorname{Li}_2(u)=\sum_{k\ge1}u^k/k^2\) is the dilogarithm. Then
$$
-\Delta_{S^2}\mathcal G_2=\mathcal G_1
\quad\text{on }(-1,1),
\qquad
\int_{S^2}\mathcal G_2(z)\,d\operatorname{vol}=0,
\tag{2.7}
$$
and \(\mathcal G_2\) is the spectral Green kernel \(G_2\). In particular
$$
\mathcal G_2(1)=\frac{1}{4\pi}.
\tag{2.8}
$$

**Proof.** Let \(u=(1+z)/2\in[0,1]\). Since
\(\operatorname{Li}_2'(u)=-\log(1-u)/u\), we have
\[
\frac{d}{dz}\operatorname{Li}_2\!\left(\frac{1+z}{2}\right)
 =\frac12\left(-\frac{\log((1-z)/2)}{(1+z)/2}\right)
 =\frac{\log\frac{2}{1-z}}{1+z}.
\tag{2.9}
\]
Therefore
\[
(1-z^2)\frac{d}{dz}\operatorname{Li}_2\!\left(\frac{1+z}{2}\right)
 =(1-z)\log\frac{2}{1-z},
\]
and differentiating in \(z\),
\[
\mathcal L\operatorname{Li}_2\!\left(\frac{1+z}{2}\right)
 =\frac{d}{dz}\left[(1-z)\log\frac{2}{1-z}\right]
 =-\log\frac{2}{1-z}+1
 =\log(1-z)-\log2+1.
\tag{2.10}
\]
Multiplying by \(1/(4\pi)\) and comparing with (2.2) gives
\[
\Delta_{S^2}\mathcal G_2(z)
 =\frac{1}{4\pi}\bigl(\log(1-z)-\log2+1\bigr)
 =-\mathcal G_1(z).
\]
The mean of \(\mathcal G_2\) vanishes because, with \(u=(1+z)/2\),
\[
\frac12\int_{-1}^{1}\operatorname{Li}_2\!\left(\frac{1+z}{2}\right)dz
 =\int_0^1\operatorname{Li}_2(u)\,du
 =\Bigl[u\operatorname{Li}_2(u)\Bigr]_0^1+\int_0^1\log(1-u)\,du
 =\frac{\pi^2}{6}-1,
\tag{2.11}
\]
using integration by parts and \(\int_0^1\log(1-u)\,du=-1\). Hence (2.7) holds. The right-hand side \(\mathcal G_1\) has zero mean by Lemma 2.1, so the mean-zero solution of \(-\Delta_{S^2}f=\mathcal G_1\) is unique; by the spectral expansion of the inverse Laplacian it equals \(G_2\). Finally (2.8) is immediate from \(\operatorname{Li}_2(1)=\pi^2/6\). ∎

---

## 3. Proof of Theorem A: exact \(R_2\) and its expansion

By (1.3) and Lemma 2.2,
\[
R_2^{S^2}(\gamma)
 =2\left[\mathcal G_2(1)-\mathcal G_2(\cos\gamma)\right]
 =\frac{1}{2\pi}\left[
   \frac{\pi^2}{6}-\operatorname{Li}_2\!\left(\cos^2\frac{\gamma}{2}\right)
 \right],
\]
because \(\frac{1+\cos\gamma}{2}=\cos^2(\gamma/2)\). This proves (A.1).

For (A.2), put \(u=\sin^2(\gamma/2)=1-\cos^2(\gamma/2)\). The Euler dilogarithm identity
\[
\operatorname{Li}_2(1-u)+\operatorname{Li}_2(u)
 =\frac{\pi^2}{6}-\log u\,\log(1-u)
 \qquad(0<u<1)
\tag{3.1}
\]
gives
\[
\frac{\pi^2}{6}-\operatorname{Li}_2(1-u)
 =\operatorname{Li}_2(u)+\log u\,\log(1-u).
\]
Expanding \(\operatorname{Li}_2(u)=\sum_{k\ge1}u^k/k^2\) and
\(\log(1-u)=-\sum_{k\ge1}u^k/k\) yields (A.2) for \(0<u<1\); at \(u=1\) (that is \(\gamma=\pi\)) the right-hand side is \(\sum_{k\ge1}1/k^2=\pi^2/6\), while (A.1) gives \(\pi^2/6-0\). Continuity at \(u=1\) follows from (A.1) or Abel's theorem. The special values (A.3) follow from \(\operatorname{Li}_2(1/2)=\pi^2/12-(\log2)^2/2\), \(\operatorname{Li}_2(0)=0\), and \(\operatorname{Li}_2(1)=\pi^2/6\).

For the local expansion (A.4), start from (A.2). For small \(\gamma>0\),
\[
u=\sin^2\frac{\gamma}{2}=\frac{\gamma^2}{4}\left(1-\frac{\gamma^2}{12}+O(\gamma^4)\right),
\qquad
\log u=2\log\frac{\gamma}{2}+O(\gamma^2).
\tag{3.2}
\]
Separating the \(k=1\) and \(k=2\) terms of (A.2) and using the geometric series for the rest gives
\[
\begin{aligned}
R_2^{S^2}(\gamma)
&=\frac{1}{2\pi}\left[
 u(1-\log u)+u^2\left(\frac14-\frac12\log u\right)+O(u^3|\log u|)
 \right]  \\
&=\frac{1}{2\pi}\left[
 u+\frac{u^2}{4}
 -\Bigl(u+\frac{u^2}{2}\Bigr)\log u
 +O(\gamma^6|\log\gamma|)
 \right].
\end{aligned}
\tag{3.3}
\]
Substituting (3.2), and writing \(L=\log(1/\gamma)\), we have \(\log u=2\log(\gamma/2)-\gamma^2/12+O(\gamma^4)=-2L-2\log2-\gamma^2/12+O(\gamma^4)\) and
\[
u=\frac{\gamma^2}{4}-\frac{\gamma^4}{48}+O(\gamma^6),\qquad
\frac{u^2}{4}=\frac{\gamma^4}{64}+O(\gamma^6),\qquad
u+\frac{u^2}{2}=\frac{\gamma^2}{4}+\frac{\gamma^4}{96}+O(\gamma^6).
\]
Hence
\[
\begin{aligned}
-\Bigl(u+\frac{u^2}{2}\Bigr)\log u
&=\left(\frac{\gamma^2}{4}+\frac{\gamma^4}{96}\right)
  \left(2L+2\log2+\frac{\gamma^2}{12}+O(\gamma^4)\right)+O(\gamma^6 L)\\
&=\frac{\gamma^2}{2}L+\frac{\log2}{2}\gamma^2
 +\frac{\gamma^4}{48}L+\frac{\log2}{48}\gamma^4
 +\frac{\gamma^4}{48}+O(\gamma^6 L).
\end{aligned}
\]
Adding \(u+u^2/4=\gamma^2/4-\gamma^4/192+O(\gamma^6)\) inside the bracket of (3.3) gives
\[
R_2^{S^2}(\gamma)
 =\frac{1}{2\pi}\left[
 \gamma^2\left(\frac{L}{2}+\frac{1+2\log2}{4}\right)
 +\gamma^4\left(\frac{L}{48}+\frac{3+4\log2}{192}\right)
 +O(\gamma^6 L)
 \right],
\]
which is exactly (A.4). This proves (A.4). ∎

**Remark 3.1 (explicit triangle violation at \(s=2\)).** Since \(R_2\) is known not to be a metric on \(S^2\) for \(s>(n+1)/2=3/2\), formula (A.1) provides an explicit witness. On a geodesic triple with distances \(\varepsilon,\varepsilon,2\varepsilon\) one has \(R_2(2\varepsilon)>2R_2(\varepsilon)\) for small \(\varepsilon\); at \(\varepsilon=\pi/4\) the exact bound
\[
R_2(\pi/2)-2R_2(\pi/4)\approx 0.02385984>0
\]
already exhibits the failure (verified numerically in `verify.py`). This is only a corollary and is not counted as a new threshold; the general failure is archived.

---

## 4. Proof of Theorem B: the quadratic tensor \(Q_s\) on \(S^2\)

Let \(s>2\). The spectral series
\[
\Sigma(s-1)=\sum_{l=1}^{\infty}\frac{2l+1}{[l(l+1)]^{s-1}}
\tag{4.1}
\]
converges absolutely because its general term is \(O(l^{1-2(s-1)})=O(l^{3-2s})\) and \(3-2s<-1\) for \(s>2\). For each \(l\ge1\), the zonal eigenfunction \(P_l(\cos\gamma)\) satisfies
\[
P_l(\cos\gamma)=1-\frac{l(l+1)}{4}\,\gamma^2+O_l(\gamma^4)
\qquad(\gamma\to0).
\tag{4.2}
\]
Indeed, writing \(f(\gamma)=P_l(\cos\gamma)=1+a\gamma^2+O(\gamma^4)\), the radial Laplacian (2.1) gives \(\Delta_{S^2}f(0)=4a\) (since \(f''(0)=2a\) and \(\cot\gamma f'(\gamma)=2a+O(\gamma^2)\)), while the eigenfunction equation gives \(\Delta_{S^2}f(0)=-\lambda_l f(0)=-l(l+1)\). Hence \(a=-l(l+1)/4\).

From (1.2),
\[
G_s(\gamma)=\frac{1}{4\pi}\sum_{l=1}^{\infty}\frac{2l+1}{\lambda_l^s}P_l(\cos\gamma).
\]
Differentiating twice with respect to \(\gamma\) at \(\gamma=0\), using the standard Legendre estimate \(|d^2P_l(\cos\gamma)/d\gamma^2|\le C\lambda_l\) (one may take \(C=1\)), the series of second derivatives is dominated uniformly by
\(C\sum_{l\ge1}(2l+1)\lambda_l/\lambda_l^s=C\Sigma(s-1)<\infty\), so termwise differentiation is justified. Using (4.2),
\[
G_s''(0)
 =\frac{1}{4\pi}\sum_{l=1}^{\infty}\frac{2l+1}{\lambda_l^s}
   \left(-\frac{\lambda_l}{2}\right)
 =-\frac{1}{8\pi}\Sigma(s-1).
\tag{4.3}
\]
Since \(G_s'(0)=0\) by evenness and \(G_s\) is \(C^2\) near \(\gamma=0\),
\[
R_s^{S^2}(\gamma)=2(G_s(0)-G_s(\gamma))
 =-G_s''(0)\gamma^2+o(\gamma^2)
 =\frac{\Sigma(s-1)}{8\pi}\gamma^2+o(\gamma^2).
\tag{4.4}
\]
On the other hand, the archived quadratic expansion says \(R_s(x,\exp_x v)=Q_s(x)(v,v)+o(|v|^2)\). Taking \(v=\gamma e\) with \(\gamma>0\) and \(|e|_g=1\) gives \(Q_s(x)(e,e)=\Sigma(s-1)/(8\pi)\). Since \(S^2\) is isotropic, \(Q_s\) is a scalar multiple of the round metric, so (B.1) follows.

For the integer values in (B.2), partial fractions give
\[
\frac{2l+1}{[l(l+1)]^2}
 =\frac{1}{l^2}-\frac{1}{(l+1)^2},
\tag{4.5}
\]
hence \(\Sigma(2)=1\) by telescoping. Next,
\[
\frac{2l+1}{[l(l+1)]^3}
 =\frac{1}{l^3}-\frac{1}{l^2}
  +\frac{1}{(l+1)^2}+\frac{1}{(l+1)^3},
\tag{4.6}
\]
and summing over \(l\ge1\) gives
\(\zeta(3)+(\zeta(3)-1)+(-\zeta(2))+(\zeta(2)-1)=2\zeta(3)-2\).
Similarly,
\[
\frac{2l+1}{[l(l+1)]^4}
 =\frac{2}{l^2}-\frac{2}{l^3}+\frac{1}{l^4}
 -\frac{2}{(l+1)^2}-\frac{2}{(l+1)^3}-\frac{1}{(l+1)^4},
\tag{4.7}
\]
whose sum over \(l\ge1\) is
\[
(2\zeta(2)-2\zeta(3)+\zeta(4))
 -2(\zeta(2)-1)-2(\zeta(3)-1)-(\zeta(4)-1)
 =5-4\zeta(3).
\]
This proves (B.2)–(B.3). ∎

---

## 5. Proof of Theorem C: the \(s=3\) integral representation and expansion

Let \(R_3\) be given by (0.1) at \(s=3\). For \(0<\gamma<\pi\), \(\Delta(1-P_l(\cos\gamma))=\lambda_l P_l(\cos\gamma)\), and the differentiated series is absolutely convergent:
\[
\Delta_{S^2}R_3(\gamma)
 =\frac{1}{2\pi}\sum_{l=1}^{\infty}
   \frac{2l+1}{\lambda_l^3}\,\Delta\bigl(1-P_l(\cos\gamma)\bigr)
 =\frac{1}{2\pi}\sum_{l=1}^{\infty}
   \frac{2l+1}{\lambda_l^2}P_l(\cos\gamma)
 =2G_2(\gamma).
\tag{5.1}
\]
In terms of \(z=\cos\gamma\) and the operator (2.1),
\[
\frac{d}{dz}\left[(1-z^2)\frac{d}{dz}R_3\right]=2G_2(z).
\tag{5.2}
\]
The series for \(R_3\) converges uniformly on \([-1,1]\) since its terms are \(O(l^{-5})\), so \(R_3(0)=0\) (all \(1-P_l(1)=0\)) and \(R_3\) is continuous. Differentiating in \(\gamma\) is also uniformly convergent: by the classical Legendre derivative bound \(|P_l'(x)|\le l(l+1)/2\) on \([-1,1]\), the derivative series is dominated by \(\sum (2l+1)\lambda_l/(2\lambda_l^3)=\frac12\sum(2l+1)/\lambda_l^2<\infty\). Hence \(R_3\) is \(C^1\) in \(\gamma\); since \(R_3\) is even in \(\gamma\), this implies \((1-z^2)R_3'(z)\to0\) as \(z\to\pm1\). Integrating (5.2) from \(z\) to \(1\) therefore gives
\[
(1-z^2)\frac{dR_3}{dz}(z)
 =-2\int_z^1 G_2(t)\,dt.
\tag{5.3}
\]
Put \(u=(1+z)/2\in[0,1]\). By (2.6),
\[
G_2(z)=\frac{1}{4\pi}\left[\operatorname{Li}_2(u)-\frac{\pi^2}{6}+1\right].
\]
With \(t=2v-1\), \(dt=2\,dv\), and the antiderivative
\[
\int_0^u\operatorname{Li}_2(v)\,dv
 =u\operatorname{Li}_2(u)-(1-u)\log(1-u)-u
\tag{5.4}
\]
(verified by differentiating both sides), a direct calculation gives
\[
\int_z^1 G_2(t)\,dt
 =\frac{1}{2\pi}\left[
   u\left(\frac{\pi^2}{6}-\operatorname{Li}_2(u)\right)
   +(1-u)\log(1-u)
 \right].
\tag{5.5}
\]
Substituting (5.5) into (5.3), using \(1-z^2=4u(1-u)\), dividing by \(1-z^2\), and changing variable from \(z\) to \(u\) (with \(R_3(1)=0\)) yields
\[
R_3(u)=\frac{1}{2\pi}\int_u^1
\left[
\frac{\frac{\pi^2}{6}-\operatorname{Li}_2(v)}{1-v}
+\frac{\log(1-v)}{v}
\right]\,dv,
\]
which is exactly (C.1) since \(u=\cos^2(\gamma/2)\).

For (C.2), let \(\varepsilon=1-u=\sin^2(\gamma/2)\). Writing
\(A(u)=\frac{\pi^2}{6}-\operatorname{Li}_2(u)\), we have
\(A(1-\varepsilon)=\operatorname{Li}_2(\varepsilon)+\log\varepsilon\log(1-\varepsilon)\), because of the dilogarithm identity (3.1). Using
\(\operatorname{Li}_2(\varepsilon)=\varepsilon+\frac{\varepsilon^2}{4}+O(\varepsilon^3)\) and
\(\log(1-\varepsilon)=-\varepsilon-\frac{\varepsilon^2}{2}+O(\varepsilon^3)\),
\[
A(1-\varepsilon)
 =\varepsilon(1-\log\varepsilon)
  +\varepsilon^2\left(\frac14-\frac12\log\varepsilon\right)
  +O(\varepsilon^3|\log\varepsilon|).
\]
Therefore the integrand in (C.1), evaluated at \(v=1-\eta\), is
\[
\frac{A(1-\eta)}{\eta}+\frac{\log\eta}{1-\eta}
 =1+\eta\left(\frac14+\frac12\log\eta\right)
  +O(\eta^2|\log\eta|).
\tag{5.6}
\]
Integrating from \(\eta=0\) to \(\eta=\varepsilon\) (the substitution \(v=1-\eta\) reverses the interval and cancels the minus sign) gives
\[
R_3(\gamma)=\frac{1}{2\pi}\left[
 \varepsilon+\int_0^\varepsilon \eta\left(\frac14+\frac12\log\eta\right)d\eta
 +O(\varepsilon^3|\log\varepsilon|)
 \right].
\]
Since
\[
\int_0^\varepsilon \eta\left(\frac14+\frac12\log\eta\right)d\eta
 =\frac{\varepsilon^2}{8}+\frac12\left(\frac{\varepsilon^2}{2}\log\varepsilon-\frac{\varepsilon^2}{4}\right)
 =\frac{\varepsilon^2}{4}\log\varepsilon,
\]
we obtain
\[
R_3(\gamma)=\frac{1}{2\pi}\left[
 \varepsilon+\frac{\varepsilon^2}{4}\log\varepsilon
 +O(\varepsilon^3|\log\varepsilon|)
 \right].
\tag{5.7}
\]
Now \(\varepsilon=\sin^2(\gamma/2)=\frac{\gamma^2}{4}-\frac{\gamma^4}{48}+O(\gamma^6)\) and
\(\log\varepsilon=2\log(\gamma/2)+O(\gamma^2)=-2\log(1/\gamma)-2\log2+O(\gamma^2)\). Substitution into (5.7) gives
\[
R_3(\gamma)=\frac{1}{2\pi}\left[
 \frac{\gamma^2}{4}-\frac{\gamma^4}{48}
 +\frac{\gamma^4}{64}\bigl(-2\log(1/\gamma)-2\log2\bigr)
 +O(\gamma^6|\log\gamma|)
 \right],
\]
which simplifies to (C.2):
\[
R_3^{S^2}(\gamma)
 =\frac{\gamma^2}{8\pi}
 -\frac{\gamma^4}{64\pi}\log\frac1\gamma
 -\frac{2+3\log 2}{192\pi}\,\gamma^4
 +O\!\left(\gamma^6\log\frac1\gamma\right).
\]
This completes the proof of Theorem C. ∎

---

## 6. Remarks on scope and relation to the open points

1. **Critical \(d^2\) constant (open point 3, first part).** For \(n=2\), \(s=n/2+1=2\), the archived leading term is \(C_2\gamma^2\log(1/\gamma)=\gamma^2/(4\pi)\log(1/\gamma)\). Formula (A.4) supplies the next coefficient exactly: \(\frac{1+2\log2}{8\pi}\gamma^2\). It is finite and local on \(S^2\), and its value is consistent with the circle formula at \(n=1,s=3/2\) recorded in the archived volume: there the corresponding constant is \(3/(2\pi)\), whereas here the curvature and higher heat coefficients produce \( (1+2\log2)/(8\pi)\).

2. **Quadratic tensor \(Q_s\) (open point 2).** On \(S^2\), \(Q_s\) is proportional to the round metric for \(s>2\) by isotropy, and (B.1) gives the exact proportionality constant in terms of the spectral sum \(\Sigma(s-1)\). In particular there is no traceless part; at integer orders the constant is explicit in zeta values. This computes the geometric decomposition of \(Q_s\) on the homogeneous model.

3. **Integer higher-order exponent \(2s-n=4\) (open point 3, second part).** At \(s=3\), the first non-smooth term is \(\gamma^4\log(1/\gamma)\), with the exact coefficient \(-1/(64\pi)\), followed by the exact \(\gamma^4\) constant \(-(2+3\log2)/(192\pi)\) in (C.2). This is the concrete \(S^2\) instance of the polyhomogeneous expansion left open in Part VII. Notice the sign alternation relative to \(s=2\): the coefficient of the leading logarithmic power is \(1/(4\pi)\) at \(s=2\) and \(-1/(64\pi)\) at \(s=3\).

4. **What is not claimed.** We do not prove global metricity of \(R_s\) on \(S^2\) in \(1<s\le 3/2\), nor do we treat \(T^2\) or non-integer orders beyond the explicit spectral series. The results here are limited to the round \(S^2\) and integer orders \(2,3\), together with the general \(s>2\) formula for \(Q_s\).

---

## 7. Verification

The deterministic script `verify.py` performs:
* symbolic checks of \(\Delta\mathcal G_2=-\mathcal G_1\), \(\Delta R_2=2\mathcal G_1\),
  the expansion coefficients in (A.4), (C.2), the antiderivative (5.4), and the partial-fraction sums (4.5)–(4.7);
* high-precision numerical comparison of the Legendre spectral series (0.1) with the closed formula (A.1) for \(R_2\) and with the integral representation (C.1) for \(R_3\), including rigorous geometric tail bounds;
* numerical checks of the small-distance expansions (A.4), (C.2), positivity, and the special values (A.3).

The output is saved in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
