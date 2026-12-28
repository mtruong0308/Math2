# Exact global constant shift for the geodesic-kernel fractional Laplacian on \(S^3\)

**Member:** `m8` — **swarm:** `smy55f1fh` — **direction:** `d5` (target P9, higher-dimensional non-spectral Laplacian).
**Status:** complete, self-contained theorem and proof with explicit constants; deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made. Provenance is separated in `sources.md`.

---

## 0. Result in one page

Let \(S^3=\{x\in\mathbb R^4:|x|=1\}\) carry its round metric, geodesic distance
\[
d(x,y)=\arccos(x\cdot y)\in[0,\pi],\qquad d\sigma\ \text{the round surface measure},\qquad |S^3|=2\pi^2,\quad |S^2|=4\pi .
\]
For \(0<s<1\) set
\[
C_{3,s}:=\frac{4^s s\,\Gamma\!\left(\frac32+s\right)}{\pi^{3/2}\Gamma(1-s)}>0
\tag{0.1}
\]
and define the **normalized geodesic-distance Slobodeckij operator**
\[
L_s^{\mathrm{geo}}f(x):=C_{3,s}\,\mathrm{PV}\!\int_{S^3}
 \frac{f(x)-f(y)}{d(x,y)^{3+2s}}\,d\sigma(y).
\tag{0.2}
\]
This is precisely the archived operator \(L^{\mathrm{norm}}_{g,s}\) of Part VIII on the unit round sphere \(S^3\). Let \((-\Delta_{S^3})^s\) be the **spectral** fractional Laplacian: if \(H_l\) is the space of spherical harmonics of degree \(l\) on \(S^3\) (dimension \((l+1)^2\)), then
\[
(-\Delta_{S^3})^s\big|_{H_l}=[l(l+2)]^s\,\mathrm{Id}.
\tag{0.3}
\]
The operator \(L_s^{\mathrm{geo}}\) is rotation invariant, hence acts on each \(H_l\) by a scalar; write \(\Lambda_l(s)\) for that scalar (so \(\Lambda_0(s)=0\)).

Define, for \(K>0\),
\[
H_s(K):=\int_0^K\bigl(1-\cos u-\tfrac{u^2}{2}\bigr)u^{-3-2s}\,du,
\qquad
\mathcal J_s(K):=\int_K^\infty \cos u\,u^{-3-2s}\,du .
\tag{0.4}
\]
Both integrals converge absolutely (for \(0<s<1\)). Put
\[
H_s(\infty):=\lim_{K\to\infty}H_s(K)
 =-\frac{\pi}{4(1+s)(1+2s)\Gamma(1+2s)\sin(\pi s)} .
\tag{0.5}
\]

**Theorem A (exact zonal eigenvalues and their closed form).**
For every \(0<s<1\) and every integer \(l\ge1\), with \(L:=l+1\),
\[
\Lambda_l(s)=C_{3,s}|S^2|\int_0^\pi
 \bigl(1-Z_l(\theta)\bigr)\,\theta^{-3-2s}\,\sin^2\theta\,d\theta,
 \qquad
Z_l(\theta):=\frac{\sin((l+1)\theta)}{(l+1)\sin\theta}.
\tag{0.6}
\]
Equivalently, with \(F_s(k):=\int_0^\pi\bigl[(1-\cos k\theta)-(k\theta)^2/2\bigr]\theta^{-3-2s}\,d\theta\),
\[
\boxed{\;
\Lambda_l(s)=2\pi C_{3,s}\left[F_s(2)-\frac{F_s(L+1)-F_s(L-1)}{L}\right],
\qquad F_s(k)=k^{2+2s}H_s(k\pi),
\;}
\tag{0.7}
\]
and, using (0.5) and \(\mathcal J_s\),
\[
\boxed{\;
\begin{aligned}
\Lambda_l(s)=2\pi C_{3,s}\Bigg[
&H_s(\infty)\left(2^{2+2s}-\frac{(L+1)^{2+2s}-(L-1)^{2+2s}}{L}\right)
 +2^{2+2s}\mathcal J_s(2\pi)-\frac{\pi^{-2-2s}}{2+2s}\\
&-\frac{(L+1)^{2+2s}\mathcal J_s((L+1)\pi)-(L-1)^{2+2s}\mathcal J_s((L-1)\pi)}{L}
\Bigg].
\end{aligned}
\;}
\tag{0.8}
\]

**Theorem B (exact global constant shift and sharp asymptotic expansion).**
Let \(0<s<1\) and \(L=l+1\). As \(l\to\infty\),
\[
\boxed{\;
\Lambda_l(s)-[l(l+2)]^s
=C_0(s)+\frac{2s(s+2)}{3}\,L^{2s-2}
+\frac{2}{15}s(s-1)(s^2-4)\,L^{2s-4}+O_s(L^{-4}),
\;}
\tag{0.9}
\]
where the **global constant shift** is
\[
\boxed{\;
C_0(s):=-\frac{2^{2s}}{1+s}
 +2\pi C_{3,s}\left(2^{2+2s}\mathcal J_s(2\pi)-\frac{\pi^{-2-2s}}{2+2s}\right).
\;}
\tag{0.10}
\]
Here \(\mathcal J_s(2\pi)=\int_{2\pi}^\infty\cos u\,u^{-3-2s}\,du\), which also equals
\[
\mathcal J_s(2\pi)=\operatorname{Re}\!\bigl[-e^{-i\pi s}\Gamma(-2-2s,-2\pi i)\bigr]
\tag{0.11}
\]
(upper incomplete gamma). In particular,
\[
\boxed{\;\lim_{l\to\infty}\bigl(\Lambda_l(s)-[l(l+2)]^s\bigr)=C_0(s).\;}
\tag{0.12}
\]
Moreover
\[
\boxed{\;C_0(s)<-\frac{2^{2s}}{1+s}<0\qquad(0<s<1).\;}
\tag{0.13}
\]
At \(s=\frac12\) the oscillatory integral is elementary in the sine integral
\(\operatorname{Si}(x)=\int_0^x \frac{\sin t}{t}\,dt\):
\[
\boxed{\;
C_0\!\left(\tfrac12\right)
=-\frac{4}{3\pi^2}-\frac{8}{3\pi}\operatorname{Si}(2\pi)
=-1.338859356296824530986\ldots
\;}
\tag{0.14}
\]
For comparison, the leading term in (0.9) agrees with the local symbol result of
`swarm_smy52qsdd_m4` (Corollary 4.1 there): their coefficient
\(c_{S^3}(s)=2s(s+2)/3\) is exactly the \(L^{2s-2}\) coefficient in (0.9).
The new content is the exact value (0.10) of the global constant \(C_0(s)\) and the
sharp remainder in (0.9).

**Corollary C (essential spectral defect).**
Let \(B_s:=(-\Delta_{S^3})^s-L_s^{\mathrm{geo}}\) on the orthogonal complement of the constants in \(L^2(S^3)\). Then \(B_s\) is bounded and self-adjoint, its eigenvalues on \(H_l\), \(l\ge1\), are
\[
\mu_l-\Lambda_l(s)
= -C_0(s)-\frac{2s(s+2)}{3}L^{2s-2}+O_s(L^{-2})
\longrightarrow -C_0(s)>0
\]
(each with multiplicity \((l+1)^2\to\infty\)). Consequently
\[
B_s+C_0(s)\,\mathrm{Id}\quad\text{is compact on the mean-zero subspace},
\qquad
\sigma_{\mathrm{ess}}(B_s)=\{-C_0(s)\}\subset(0,\infty).
\tag{0.15}
\]
Thus on \(S^3\) the geodesic-kernel fractional Laplacian and the spectral fractional Laplacian, although they have the same principal symbol and the same order, differ by a non-compact order-zero operator whose essential spectrum is the single explicit positive number \(-C_0(s)\).

---

## 1. Setting and exact eigenvalue reduction

### 1.1 The zonal harmonic on \(S^3\)

Identify \(S^3\subset\mathbb R^4\) with unit quaternions or simply with the unit sphere in \(\mathbb R^4\). The Laplace--Beltrami operator on functions of the geodesic polar angle \(\theta=d(x_0,\cdot)\) around a fixed pole \(x_0\in S^3\) is
\[
\Delta_{S^3}f(\theta)=f''(\theta)+2\cot\theta\,f'(\theta).
\tag{1.1}
\]
For \(l\ge0\) put \(L:=l+1\) and
\[
Z_l(\theta):=\frac{\sin((l+1)\theta)}{(l+1)\sin\theta}.
\tag{1.2}
\]
At \(\theta=0\) the continuous extension is \(Z_l(0)=1\); at \(\theta=\pi\) the extension is \(Z_l(\pi)=(-1)^l\). Direct differentiation gives
\[
Z_l''+2\cot\theta\,Z_l'+l(l+2)Z_l=0
\tag{1.3}
\]
(the identity is checked symbolically in `verify.py` for \(l=1,2,3,4\), and follows for all integer \(l\) by the same elementary computation). Hence \(Z_l(\theta)\) is the \(SO(3)\)-invariant (around \(x_0\)) eigenfunction of \(-\Delta_{S^3}\) with eigenvalue \(l(l+2)\), normalized by \(Z_l(0)=1\). The space \(H_l\) of spherical harmonics of degree \(l\) has dimension \((l+1)^2\); \(Z_l(x_0\cdot y)\) is the normalized zonal element of \(H_l\).

### 1.2 Funk--Hecke reduction

For a zonal kernel \(\Phi(x\cdot y)\), the classical Funk--Hecke formula on \(S^3\) says that on \(H_l\), \(l\ge1\),
\[
\int_{S^3}\Phi(x\cdot y)Y(y)\,d\sigma(y)=\kappa_l\,Y(x),
\qquad
\kappa_l=|S^2|\int_0^\pi \Phi(\cos\theta)\,Z_l(\theta)\sin^2\theta\,d\theta .
\tag{1.4}
\]
Here \(d\sigma(y)=\sin^2\theta\,d\theta\,d\sigma_{S^2}(v)\) in geodesic polar coordinates around \(x\), so integrating over the direction \(v\in S^2\) gives the factor \(|S^2|=4\pi\). We apply this to the truncated kernel \(\Phi_\varepsilon(\cos\theta)=\mathbf 1_{\theta\ge\varepsilon}\theta^{-3-2s}\), subtract the \(l\)-independent constant term, and let \(\varepsilon\downarrow0\); for \(l\ge1\) the difference integrand is
\[
\bigl(1-Z_l(\theta)\bigr)\theta^{-3-2s}\sin^2\theta
 =\left(\frac{L^2-1}{6}+O(\theta^2)\right)\theta^{1-2s}\ \ \text{as }\theta\downarrow0,
\tag{1.5}
\]
which is integrable because \(s<1\). Therefore \(L_s^{\mathrm{geo}}\) acts on \(H_l\) as the scalar (0.6):
\[
\Lambda_l(s)=C_{3,s}|S^2|\int_0^\pi
 \bigl(1-Z_l(\theta)\bigr)\theta^{-3-2s}\sin^2\theta\,d\theta,
 \qquad |S^2|=4\pi.
\tag{1.6}
\]
This also shows \(\Lambda_0(s)=0\) because \(Z_0\equiv1\). The scalar is independent of the choice of \(Y\in H_l\) by (1.4) and rotation invariance.

---

## 2. Exact reduction to one-dimensional integrals \(F_s\)

For \(k>0\) define
\[
F_s(k):=\int_0^\pi \Bigl[(1-\cos(k\theta))-\frac{(k\theta)^2}{2}\Bigr]\theta^{-3-2s}\,d\theta .
\tag{2.1}
\]
Near \(\theta=0\),
\[
1-\cos(k\theta)-\frac{(k\theta)^2}{2}
 =-\frac{(k\theta)^4}{24}+O(\theta^6),
\tag{2.2}
\]
so the integrand is \(O(\theta^{1-2s})\), integrable for \(0<s<1\); no divergence at \(\theta=\pi\) either. Hence \(F_s(k)\) is well defined.

### Lemma 2.1 (trigonometric reduction)

For every \(0<s<1\), every \(l\ge1\) and \(L=l+1\),
\[
\int_0^\pi\bigl(1-Z_l(\theta)\bigr)\theta^{-3-2s}\sin^2\theta\,d\theta
 =\frac12\left[F_s(2)-\frac{F_s(L+1)-F_s(L-1)}{L}\right].
\tag{2.3}
\]

*Proof.* Using \(Z_l(\theta)=\sin(L\theta)/(L\sin\theta)\),
\[
\sin^2\theta\,\bigl(1-Z_l(\theta)\bigr)
=\sin^2\theta-\frac1L\sin\theta\sin(L\theta).
\]
The elementary identities
\[
\sin^2\theta=\frac{1-\cos(2\theta)}2,
\qquad
\sin\theta\sin(L\theta)
=\frac{\cos((L-1)\theta)-\cos((L+1)\theta)}2
\]
give
\[
\sin^2\theta\,\bigl(1-Z_l(\theta)\bigr)
=\frac12\Bigl[(1-\cos(2\theta))-\frac1L\bigl((1-\cos((L+1)\theta))-(1-\cos((L-1)\theta))\bigr)\Bigr].
\]
Subtracting the quadratic terms \((k\theta)^2/2\) inside each \(F_s(k)\) adds to the integrand the quantity
\[
\frac{\theta^2}{2}\cdot\frac12\left[4-\frac{(L+1)^2-(L-1)^2}{L}\right]
=\frac{\theta^2}{4}\,[4-4]=0.
\]
Hence (2.3) follows by linearity. \(\square\)

---

## 3. Exact evaluation and asymptotics of \(F_s\)

### Lemma 3.1 (scaling)

For \(k>0\) and \(0<s<1\),
\[
F_s(k)=k^{2+2s}H_s(k\pi),
\tag{3.1}
\]
where \(H_s(K)=\int_0^K\bigl(1-\cos u-u^2/2\bigr)u^{-3-2s}\,du\) as in (0.4).

*Proof.* Substitute \(u=k\theta\) in (2.1):
\(d\theta=du/k\), \(\theta^{-3-2s}=k^{3+2s}u^{-3-2s}\); the total factor is
\(k^{3+2s}\cdot k^{-1}=k^{2+2s}\). \(\square\)

### Lemma 3.2 (exact split of \(H_s\))

For every \(K>0\) and \(0<s<1\),
\[
H_s(K)=H_s(\infty)+\frac{K^{-2s}}{4s}-\frac{K^{-2-2s}}{2+2s}+\mathcal J_s(K),
\tag{3.2}
\]
with \(H_s(\infty)\) and \(\mathcal J_s(K)\) as in (0.4), and
\[
H_s(\infty)=-\frac{\pi}{4(1+s)(1+2s)\Gamma(1+2s)\sin(\pi s)}.
\tag{3.3}
\]

*Proof.* Write
\[
1-\cos u-\frac{u^2}{2}
=-\frac{u^2}{2}+1-\cos u,
\]
so
\[
\bigl(1-\cos u-\tfrac{u^2}{2}\bigr)u^{-3-2s}
=-\frac12u^{-1-2s}+u^{-3-2s}-\cos u\,u^{-3-2s}.
\tag{3.4}
\]
Integrating from \(K\) to \(\infty\) and using \(H_s(\infty)=\int_0^\infty\cdots\) gives (3.2):
\[
\int_K^\infty \Bigl(-\frac12u^{-1-2s}+u^{-3-2s}-\cos u\,u^{-3-2s}\Bigr)du
=-\frac{K^{-2s}}{4s}+\frac{K^{-2-2s}}{2+2s}-\mathcal J_s(K).
\]
To compute \(H_s(\infty)\), integrate by parts twice. For \(0<s<1\) the boundary terms vanish:
\[
H_s(\infty)
=\frac{1}{2+2s}\int_0^\infty(\sin u-u)u^{-2-2s}\,du
=\frac{1}{(2+2s)(1+2s)}\int_0^\infty(\cos u-1)u^{-1-2s}\,du .
\tag{3.5}
\]
Indeed, at the first integration by parts \(f(u)=1-\cos u-u^2/2\), \(dv=u^{-3-2s}du\), \(v=-u^{-2-2s}/(2+2s)\); \(f(u)v(u)\sim u^{-2s}\to0\) at \(0\) (since \(s<1\)) and \(\sim -u^{-2s}/2\to0\) at \(\infty\) (since \(s>0\)). At the second, \(f(u)=\sin u-u\), \(v=-u^{-1-2s}/(1+2s)\), with boundary values \(\sim u^{2-2s}\to0\) at \(0\) and \(-u^{-2s}\to0\) at \(\infty\). Combining (3.5) with the classical integral
\[
\int_0^\infty(1-\cos u)u^{-1-2s}\,du
=\frac{\pi}{2\,\Gamma(1+2s)\sin(\pi s)}
\tag{3.6}
\]
(proved by one integration by parts and \(\int_0^\infty u^{\mu-1}\sin u\,du=\Gamma(\mu)\sin(\pi\mu/2)\) at \(\mu=1-2s\)) gives (3.3). \(\square\)

### Lemma 3.3 (bounds on the oscillatory tail)

Let \(m:=3+2s>3\) and \(\mathcal J_s(K)=\int_K^\infty\cos u\,u^{-m}\,du\). For \(K>0\),
\[
|\mathcal J_s(K)|\le 2K^{-m}.
\tag{3.7}
\]
Moreover, for integer \(k\ge1\),
\[
\mathcal J_s(k\pi)=m(-1)^k(k\pi)^{-m-1}+O_s(k^{-m-2}).
\tag{3.8}
\]

*Proof.* One integration by parts gives
\[
\mathcal J_s(K)=-\sin K\,K^{-m}+m\int_K^\infty \sin u\,u^{-m-1}\,du .
\]
Since \(m+1>1\), \(\left|\int_K^\infty\sin u\,u^{-m-1}du\right|\le\int_K^\infty u^{-m-1}du=K^{-m}/m\), proving (3.7). A second integration by parts gives
\[
\int_K^\infty\sin u\,u^{-m-1}\,du
=\cos K\,K^{-m-1}-(m+1)\int_K^\infty\cos u\,u^{-m-2}\,du .
\]
At \(K=k\pi\), \(\sin K=0\) and \(\cos K=(-1)^k\); together with (3.7) applied to \(m+2\), this yields (3.8). \(\square\)

### Corollary 3.4 (exact formula for \(F_s\))

For every integer \(k\ge1\) and \(0<s<1\),
\[
\boxed{\;
F_s(k)=k^{2+2s}H_s(\infty)+\frac{k^2\pi^{-2s}}{4s}
-\frac{\pi^{-2-2s}}{2+2s}+k^{2+2s}\mathcal J_s(k\pi).
\;}
\tag{3.9}
\]
In particular,
\[
F_s(k)=k^{2+2s}H_s(\infty)+\frac{k^2\pi^{-2s}}{4s}
-\frac{\pi^{-2-2s}}{2+2s}+O_s(k^{-2}).
\tag{3.10}
\]

*Proof.* Combine (3.1) and (3.2) with \(K=k\pi\):
\[
k^{2+2s}\cdot\frac{(k\pi)^{-2s}}{4s}
=\frac{k^2\pi^{-2s}}{4s},
\qquad
k^{2+2s}\cdot\frac{(k\pi)^{-2-2s}}{2+2s}
=\frac{\pi^{-2-2s}}{2+2s}.
\]
The last term is \(k^{2+2s}\mathcal J_s(k\pi)\); by (3.8),
\(k^{2+2s}\mathcal J_s(k\pi)=m(-1)^k\pi^{-m-1}k^{-2}+O(k^{-3})=O(k^{-2})\). \(\square\)

---

## 4. Proof of Theorems A and B

### 4.1 Proof of Theorem A

Equation (0.6) is (1.6). Combining (1.6) with Lemma 2.1 gives (0.7) since
\(C_{3,s}|S^2|=4\pi C_{3,s}\) and
\[
4\pi C_{3,s}\cdot\frac12[\cdots]=2\pi C_{3,s}[\cdots].
\]
Finally, inserting (3.9) into (0.7): the \(k^2\)-terms give
\[
\frac{\pi^{-2s}}{4s}\Bigl[4-\frac{(L+1)^2-(L-1)^2}{L}\Bigr]
=\frac{\pi^{-2s}}{4s}(4-4)=0,
\]
the constant term \(-\pi^{-2-2s}/(2+2s)\) appears only from \(F_s(2)\) because it cancels in \(F_s(L+1)-F_s(L-1)\), and the \(H_s(\infty)\) and \(\mathcal J_s\)-terms give exactly (0.8). \(\square\)

### 4.2 The normalization identity

In (4.1) below we use
\[
\boxed{\;-4\pi C_{3,s}\,(2+2s)\,H_s(\infty)=1.\;}
\tag{4.1}
\]
Let us verify it algebraically. With \(p:=2+2s\) and (3.3),
\[
-4\pi C_{3,s}\,p\,H_s(\infty)
=-4\pi C_{3,s}\cdot 2(1+s)\cdot
\left(-\frac{\pi}{4(1+s)(1+2s)\Gamma(1+2s)\sin(\pi s)}\right)
=\frac{2\pi^2C_{3,s}}{\Gamma(2+2s)\sin(\pi s)}.
\]
Substituting \(C_{3,s}=4^s s\,\Gamma(\frac32+s)/(\pi^{3/2}\Gamma(1-s))\) and using the duplication formula
\(\Gamma(2+2s)=2^{1+2s}\pi^{-1/2}\Gamma(1+s)\Gamma(\frac32+s)\) gives
\[
\frac{2\pi^2 C_{3,s}}{\Gamma(2+2s)\sin(\pi s)}
=\frac{\pi s}{\Gamma(1-s)\Gamma(1+s)\sin(\pi s)}=1,
\]
because \(\Gamma(1+s)=s\Gamma(s)\) and \(\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)\). This proves (4.1); it is also checked symbolically in `verify.py`.

### 4.3 Proof of Theorem B

Let \(p:=2+2s\). Insert (3.9) at \(k=2,L+1,L-1\) into (0.7). We already noted that the \(k^2\)-terms cancel exactly. The remaining terms are:
\[
\begin{aligned}
\Lambda_l(s)=2\pi C_{3,s}\Bigg\{&
H_s(\infty)\left[2^p-\frac{(L+1)^p-(L-1)^p}{L}\right]
+2^p\mathcal J_s(2\pi)-\frac{\pi^{-2-2s}}{2+2s}\\
&-\frac{(L+1)^p\mathcal J_s((L+1)\pi)-(L-1)^p\mathcal J_s((L-1)\pi)}{L}
\Bigg\}.
\end{aligned}
\tag{4.2}
\]
The Taylor expansion of \((L\pm1)^p\), keeping odd powers up to \(p-7\), gives
\[
\frac{(L+1)^p-(L-1)^p}{L}
=2pL^{p-2}+2\binom{p}{3}L^{p-4}+2\binom{p}{5}L^{p-6}+O(L^{p-8}),
\tag{4.3}
\]
where \(p-8=2s-6<-4\) because \(s<1\). By (3.8), the last term in (4.2) satisfies
\[
\frac{(L+1)^p\mathcal J_s((L+1)\pi)-(L-1)^p\mathcal J_s((L-1)\pi)}{L}=O_s(L^{-4}):
\tag{4.4}
\]
indeed, by (3.8), \(k^{2+2s}\mathcal J_s(k\pi)\) has leading term
\(m(-1)^k\pi^{-m-1}k^{-2}\) with \(m=3+2s\), and the difference of these
terms at \(L+1\) and \(L-1\) is \(O(L^{-3})\); dividing by \(L\) gives
\(O(L^{-4})\).
Using (4.1), i.e. \(4\pi C_{3,s}H_s(\infty)=-1/p\), formula (4.2) becomes
\[
\begin{aligned}
\Lambda_l(s)
&=L^{2s}+\frac{1}{p}\binom{p}{3}L^{2s-2}
 +\frac{1}{p}\binom{p}{5}L^{2s-4}\\
&\quad+2\pi C_{3,s}\left[2^pH_s(\infty)+2^p\mathcal J_s(2\pi)-\frac{\pi^{-2-2s}}{2+2s}\right]
+O_s(L^{-4}).
\end{aligned}
\tag{4.5}
\]
Here we used \(2\pi C_{3,s}\cdot(-2pH_s(\infty))L^{2s}
=(-4\pi C_{3,s}pH_s(\infty))L^{2s}=L^{2s}\),
and similarly the \(L^{2s-2}\) and \(L^{2s-4}\) coefficients are
\(2\pi C_{3,s}\cdot(-2H_s(\infty)\binom{p}{3})=\frac1p\binom{p}{3}\) and
\(\frac1p\binom{p}{5}\). In the constant term, the part \(2\pi C_{3,s}2^pH_s(\infty)\) equals
\[
\frac{2^p}{2}\bigl(2\pi C_{3,s}H_s(\infty)\bigr)
=\frac{2^p}{2}\cdot\left(-\frac{1}{2p}\right)
=-\frac{2^{p-1}}{p}=-\frac{2^{2s}}{1+s},
\]
so the constant term in (4.5) is exactly \(C_0(s)\) of (0.10).

Next,
\[
\frac1p\binom{p}{3}=\frac{(p-1)(p-2)}{6}
=\frac{(1+2s)(2s)}{6}=\frac{s(1+2s)}{3},
\tag{4.6}
\]
\[
\frac1p\binom{p}{5}
=\frac{(p-1)(p-2)(p-3)(p-4)}{120}
=\frac{s(1+2s)(2s-1)(s-1)}{30}.
\tag{4.7}
\]
On the other hand, by the binomial theorem,
\[
[l(l+2)]^s=(L^2-1)^s
=L^{2s}-sL^{2s-2}+\frac{s(s-1)}{2}L^{2s-4}+O_s(L^{2s-6}),
\tag{4.8}
\]
and \(L^{2s-6}=O_s(L^{-4})\) since \(2s-6<-4\). Subtracting (4.8) from (4.5)
gives the coefficients
\[
\frac{s(1+2s)}{3}+s=\frac{2s(s+2)}{3},
\]
and
\[
\frac{s(1+2s)(2s-1)(s-1)}{30}-\frac{s(s-1)}{2}
=\frac{s(s-1)\bigl((1+2s)(2s-1)-15\bigr)}{30}
=\frac{s(s-1)(4s^2-16)}{30}
=\frac{2}{15}s(s-1)(s^2-4).
\]
Together with the remainder \(O_s(L^{-4})\) (the oscillatory term (4.4) and the \(O(L^{2s-6})\) terms), this is exactly (0.9).

The representation (0.11) follows from the standard incomplete-gamma formula
\(\int_K^\infty e^{iu}u^{-\nu}\,du=i e^{-i\pi\nu/2}\Gamma(1-\nu,-iK)\) with
\(\nu=3+2s\): \(i e^{-i\pi(3+2s)/2}=-e^{-i\pi s}\). Taking real parts gives (0.11). This proves Theorem B. \(\square\)

### 4.4 Proof of the sign bound (0.13)

Since \(\cos u\le 1\), with strict inequality on a set of positive measure,
\[
\mathcal J_s(2\pi)
=\int_{2\pi}^\infty\cos u\,u^{-3-2s}\,du
<\int_{2\pi}^\infty u^{-3-2s}\,du
=\frac{(2\pi)^{-2-2s}}{2+2s}.
\tag{4.9}
\]
Multiplying by \(2^{2+2s}\) yields
\[
2^{2+2s}\mathcal J_s(2\pi)-\frac{\pi^{-2-2s}}{2+2s}<0.
\]
Since \(2\pi C_{3,s}>0\), formula (0.10) gives (0.13). \(\square\)

### 4.5 Proof of Corollary C

By (0.9)–(0.10), the numbers \(\mu_l-\Lambda_l(s)=-(\Lambda_l(s)-\mu_l)\) are bounded and tend to \(-C_0(s)>0\) as \(l\to\infty\). Each occurs with multiplicity \(\dim H_l=(l+1)^2<\infty\). Hence \(B_s\) is a bounded self-adjoint operator on the mean-zero subspace, and
\[
B_s+C_0(s)\mathrm{Id}
\]
has eigenvalues \(C_0(s)-(\Lambda_l(s)-\mu_l)\to0\) with finite multiplicities, so it is compact (limit of finite-rank operators, or directly: for every \(\varepsilon>0\) only finitely many eigenvalues lie outside \((-\varepsilon,\varepsilon)\)). Its essential spectrum is therefore \(\{0\}\), and \(\sigma_{\mathrm{ess}}(B_s)=\{-C_0(s)\}\). The value \(-C_0(s)\) is positive by (0.13). \(\square\)

---

## 5. The special value \(s=\tfrac12\)

At \(s=\tfrac12\), \(p=3\), \(C_{3,1/2}=1/\pi^2\), and
\[
\mathcal J_{1/2}(2\pi)=\int_{2\pi}^\infty \cos u\,u^{-4}\,du .
\]
Let \(I_n(x):=\int_x^\infty\cos u\,u^{-n}\,du\). Integration by parts gives
\[
I_2(x)=\frac{\cos x}{x}-\Bigl(\frac\pi2-\operatorname{Si}(x)\Bigr),
\qquad
I_2(x)=-\frac{\sin x}{x^2}+\frac{2\cos x}{x^3}-6I_4(x).
\]
At \(x=2\pi\) (so \(\sin x=0,\cos x=1\)):
\[
I_4(2\pi)=\frac16\left(\frac{2}{(2\pi)^3}-I_2(2\pi)\right)
=\frac16\left(\frac{1}{4\pi^3}-\frac{1}{2\pi}+\frac{\pi}{2}-\operatorname{Si}(2\pi)\right).
\]
Therefore
\[
8I_4(2\pi)-\frac{\pi^{-3}}{3}
=-\frac{2}{3\pi}+\frac{2\pi}{3}-\frac{4}{3}\operatorname{Si}(2\pi),
\]
and (0.10) becomes
\[
C_0\!\left(\tfrac12\right)
=-\frac43+\frac2\pi\left(-\frac{2}{3\pi}+\frac{2\pi}{3}
-\frac43\operatorname{Si}(2\pi)\right)
=-\frac{4}{3\pi^2}-\frac{8}{3\pi}\operatorname{Si}(2\pi),
\]
which is (0.14). Numerically,
\[
C_0\!\left(\tfrac12\right)=-1.338859356296824530986\ldots
\]
The formula (0.14) and the numerical value are checked in `verify.py`.

For orientation, formula (0.10) gives (to 12 digits)
\[
C_0(0.3)=-1.172012499769\ldots,\qquad
C_0(0.5)=-1.338859356297\ldots,\qquad
C_0(0.7)=-1.555920396811\ldots .
\]

---

## 6. Deterministic verification

`verify.py` (Python 3, SymPy and mpmath) performs the following deterministic checks.

1. **Symbolic identities.**
   - the leading-coefficient Gamma identity (4.1), via `sympy.gammasimp`;
   - the coefficient formulas (4.6), (4.7), \(c_{S^3}(s)=2s(s+2)/3\), and
     \(d_{S^3}(s)=\frac{2}{15}s(s-1)(s^2-4)\);
   - the ODE (1.3) for \(Z_l\) for \(l=1,2,3,4\);
   - the special-value simplification at \(s=\frac12\) (0.14).
2. **Numerical identities at 60-digit precision.**
   - the incomplete-gamma representation (0.11) against direct oscillatory quadrature of \(\mathcal J_s(2\pi)\) for \(s=0.3,0.5,0.7\);
   - the scaling identity (3.1) \(F_s(k)=k^{2+2s}H_s(k\pi)\) for \(k=2,3,5\) and \(s=0.3,0.6\), comparing the defining integral with the closed expression (3.9);
   - the exact eigenvalue reduction (0.6)–(0.7) against direct quadrature of the defining integral (1.6) for \(s=0.3,0.5,0.7\) and \(l=1,2,3,5\);
   - the closed expression (0.8) against (0.7) for several \(s,l\);
   - the asymptotic expansion (0.9): for \(s=0.3,0.5,0.7\) and \(l=100,400,1600\) it checks that
     \(\Lambda_l(s)-[l(l+2)]^s\) approaches \(C_0(s)\) from above with the predicted
     \(L^{2s-2}\) correction and that
     \[
     \Lambda_l(s)-[l(l+2)]^s-C_0(s)-c_{S^3}(s)L^{2s-2}-d_{S^3}(s)L^{2s-4}
     =O(L^{-4}),
     \]
     with \(|\text{remainder}|\cdot L^4<0.05\) in the tested range;
   - the strict inequality \(C_0(s)<-2^{2s}/(1+s)<0\) for \(s=0.1,0.3,0.5,0.7,0.9\).

All checks pass; see `verify_output.txt`.

---

## 7. Scope and limitations

- **Geometry.** The theorem is for the unit round \(3\)-sphere \(S^3\) and the normalization \(C_{3,s}\) of the archived Part VIII. It does not compute the exact constant shift on \(S^2\) or on \(S^n\) for \(n\ge4\), nor on flat tori, and it does not address noncompact manifolds.
- **Order.** Only \(0<s<1\) is treated, and only the spectral fractional Laplacian and the geodesic-distance Slobodeckij operator in the precise normalization (0.1)–(0.2).
- **Nature of the constant.** For general \(s\in(0,1)\), \(C_0(s)\) is expressed through the absolutely convergent integral \(\mathcal J_s(2\pi)\) (equivalently an incomplete-gamma value); at \(s=\frac12\) it reduces to \(\operatorname{Si}(2\pi)\). No simpler elementary closed form for general \(s\) is claimed.
- **Heat trace.** The report proves the eigenvalue constant shift and its spectral consequence (Corollary C); a full small-time heat-trace expansion on \(S^3\) (including subtraction of the local \(L^{2s-2}\) contribution) is not carried out here.
- The numerical part of `verify.py` is corroboration of identities proved analytically; the proofs are in Sections 1–5.
- No claim of literature priority is made.

---

## 8. Classical background

The proof uses only standard spherical harmonic analysis on \(S^3\) (the zonal harmonic \(Z_l\), the Funk--Hecke formula), the classical Gamma/Beta reflection and duplication formulas, the elementary Fourier integrals (3.6), integration by parts, the binomial theorem, elementary properties of the upper incomplete gamma function, Schur's lemma for rotation invariance, and standard spectral theory of bounded self-adjoint operators (compactness and essential spectrum). See `sources.md` for the separation of classical, archived, and new material.
