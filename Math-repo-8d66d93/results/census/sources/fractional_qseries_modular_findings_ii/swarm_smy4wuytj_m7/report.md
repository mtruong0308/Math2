# Fractional Landen–Hecke correspondences: general rational levels, complex time, and the complex fractional AGM

*Swarm `smy4wuytj`, member `m7`, direction `d6`.*

## Summary

This report settles the four parts of Open Question 4 of the first volume (`smy4v4gqj`):

1. **Fractional iterates of \(N\)-isogenies/Hecke correspondences for general rational \(N\).**
   For every real \(a>0\) the lifted Landen operator is the dilation \(z\mapsto a z\) on the upper half-plane. For rational \(a=p/q\) (lowest terms) the multivalued functions \(\lambda(a\tau)\) and \(k(a\tau)\) carry finite algebraic correspondences of degree \(d(a)=\psi^*(p)\psi^*(q)\); for irrational \(a\) they have infinitely many monodromy branches and are transcendental. Consequently the fractional iterate of level \(N\) at time \(s\) is algebraic **iff** \(N^s\in\mathbb Q_{>0}\), with degree \(d(N^s)\) (Theorem 2). This includes the no-go statement that a non-integral fractional \(N\)-isogeny such as \(N=3,\ s=\tfrac12\) is not an algebraic correspondence.

2. **Factorization of modular equations.** Let \(\Phi_a(U,Y)\) be the irreducible modular equation of level \(a=p/q\) for \(\lambda\). We determine the exact branch stabilizers in \(\Gamma(2)\) and in \(H=\mathrm{Stab}(k)\subset\Gamma(2)\) (index \(2\)) and prove:
   - if the numerator \(p\) is odd, \(\Phi_a(X^2,Y)\) is irreducible over \(\mathbb C(Y)\) of degree \(2d(a)\), and splits over \(\mathbb C(k)\) into two conjugate irreducible factors of degree \(d(a)\);
   - if \(p\) is even, \(\Phi_a(X^2,Y)\) already splits over \(\mathbb C(Y)\) as \(P_a(X,Y)P_a(-X,Y)\) with \(P_a\) irreducible of degree \(d(a)\), and \(P_a\) remains irreducible over \(\mathbb C(k)\); in particular \(k(a\tau)\in\mathbb C(\lambda(\tau),\lambda(a\tau))\).
   The level-\(2\) coefficient identity is displayed explicitly (Theorem 3).

3. **Analytic continuation of \(L_s(k)\) to complex \(s\).** For fixed \(z\in\mathbb H\) and \(N>1\), the function \(s\mapsto k(N^s z)\) is holomorphic exactly on the horizontal strip
   \[
     -\arg z<(\operatorname{Im}s)\log N<\pi-\arg z
   \]
   of width \(\pi/\log N\), and both boundary lines are natural boundaries (no holomorphic continuation across any boundary point). Thus every real \(s\) is admissible, but there is no global meromorphic continuation in \(s\). Exact cusp asymptotics as \(\operatorname{Re}s\to\pm\infty\) inside the strip are proved (Theorem 1).

4. **Fractional AGM for complex modulus with error bounds.** On the universal cover \(\tau\in\mathbb H\) we define the fractional AGM \(\mathcal A_s^{(N)}(\tau)=\vartheta_3(N^s\tau)^{-2}\) for \(s\) in the same strip. It satisfies the semigroup law, its integer-\(2\) iterates are the classical AGM recurrence with the canonical theta branch, and we prove explicit bounds: with \(r_s=\exp(-\pi\operatorname{Im}(N^s\tau))\) and \(E_s=2r_s/(1-r_s)\),
   \[
     |\mathcal A_s^{(N)}(\tau)-1|\le \frac{E_s(2+E_s)}{(1-E_s)^2}\quad(E_s<1),
     \qquad
     \left|\frac{\mathcal A_0(\tau)}{\mathcal A_s^{(N)}(\tau)}-\mathcal A_0(\tau)\right|
       \le |\mathcal A_0(\tau)|\,E_s(2+E_s).
   \]
   For \(N=2,\ s=n\in\mathbb Z_{\ge0}\) the second inequality is the explicit doubly-exponential error bound for the \(n\)-th AGM iterate at arbitrary complex modulus (Theorem 4).

All new results below are proved unconditionally. Classical inputs are explicitly listed in §1 and in `sources.md`; numerical checks are in `verify.py` and `verify_output.txt`. The archived results of the first volume (`m4` in particular) are used only as stated starting points and are not re-proved.

---

## 1. Conventions, theta constants, and the stabilizer of \(k\)

Throughout \(\mathbb H=\{z\in\mathbb C:\operatorname{Im}z>0\}\), \(\tau,z\in\mathbb H\), and
\[
  q=e^{\pi i\tau}\qquad (|q|<1).
\]
Define the Jacobi theta constants with the branch \(q^{1/2}=e^{\pi i\tau/2}\) (so all are holomorphic on \(\mathbb H\)):
\[
  \vartheta_2(\tau)=2e^{\pi i\tau/4}\sum_{n=0}^{\infty}q^{n(n+1)},\qquad
  \vartheta_3(\tau)=\sum_{n\in\mathbb Z}q^{n^2},\qquad
  \vartheta_4(\tau)=\sum_{n\in\mathbb Z}(-1)^n q^{n^2},
\]
and
\[
  k(\tau)=\frac{\vartheta_2(\tau)^2}{\vartheta_3(\tau)^2},\qquad
  k'(\tau)=\frac{\vartheta_4(\tau)^2}{\vartheta_3(\tau)^2},\qquad
  \lambda(\tau)=k(\tau)^2.
\]
For \(\tau=iy\), \(y>0\), one has \(0<k(\tau)<1\) and \(k'(\tau)=\sqrt{1-k(\tau)^2}>0\); this agrees with DLMF §22.2 and with the conventions of archive `m4`.

We use the following classical facts, all verified numerically in `verify.py`.

* **(T1) Theta transformations and duplication** (DLMF §20.2, §20.7):
  \[
    \vartheta_2(\tau+1)=e^{\pi i/4}\vartheta_2(\tau),\quad
    \vartheta_3(\tau+1)=\vartheta_4(\tau),\quad
    \vartheta_4(\tau+1)=\vartheta_3(\tau),
  \]
  \[
    \vartheta_2(-1/\tau)=(-i\tau)^{1/2}\vartheta_4(\tau),\quad
    \vartheta_3(-1/\tau)=(-i\tau)^{1/2}\vartheta_3(\tau),\quad
    \vartheta_4(-1/\tau)=(-i\tau)^{1/2}\vartheta_2(\tau),
  \]
  the square root being principal, and
  \[
    \vartheta_3(\tau)^2=\vartheta_3(2\tau)^2+\vartheta_2(2\tau)^2,
    \qquad
    \vartheta_4(\tau)^2=\vartheta_3(2\tau)^2-\vartheta_2(2\tau)^2.
  \]
  From these one obtains \(k^2+k'^2=1\),
  \[
    \lambda(-1/\tau)=1-\lambda(\tau),\qquad
    \lambda(\tau+1)=\frac{\lambda(\tau)}{\lambda(\tau)-1},
  \]
  and the Landen transformation
  \[
    k(2\tau)=\frac{1-k'(\tau)}{1+k'(\tau)},\qquad
    k(\tau/2)=\frac{2\sqrt{k(\tau)}}{1+k(\tau)} .
  \tag{1.1}
  \]
  (For the first formula: \(k(2\tau)^2=\bigl(\frac{1-k'}{1+k'}\bigr)^2\); both sides are holomorphic on \(\mathbb H\) and positive on the imaginary axis, hence equal.)

* **(T2) Product formula** (DLMF §20.5, as in `m4`):
  \[
    k(\tau)=4q^{1/2}\prod_{n\ge1}\left(\frac{1+q^{2n}}{1+q^{2n-1}}\right)^4
    =4q^{1/2}\bigl(1-4q+O(q^2)\bigr),\qquad q\to0.
  \tag{1.2}
  \]

* **(T3) Modular lambda uniformization.** \(\lambda:\mathbb H\to\mathbb C\setminus\{0,1\}\) is the universal covering with deck group \(\Gamma(2)/\{\pm I\}\), where
  \[
    \Gamma(2)=\left\{\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
      a\equiv d\equiv1\ (2),\ b\equiv c\equiv0\ (2)\right\}.
  \]
  This is standard (Shimura; see `sources.md`). We use it through the monodromy lemma below.

* **(T4) Gauss's AGM theorem** for real \(k\in(0,1)\): \(\mathrm{AGM}(1,k')=\pi/(2K(k))=\vartheta_3(\tau)^{-2}\) (Borwein–Borwein, Ch. 2). The complex extension proved here is Theorem 4.

* **(T5) Group theory.** \(|\mathrm{SL}_2(\mathbb Z/L)|=L^3\prod_{\ell\mid L}(1-\ell^{-2})\) and reduction \(\mathrm{SL}_2(\mathbb Z)\to\mathrm{SL}_2(\mathbb Z/L)\) is onto for every \(L\ge1\). Also \(\Gamma(2)\) is generated by \(-I\), \(T^2=\begin{pmatrix}1&2\\0&1\end{pmatrix}\) and \(U=\begin{pmatrix}1&0\\2&1\end{pmatrix}\).

### Lemma 1 (the character and the stabilizer of \(k\))

Let \(\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\Gamma(2)\). Then
\[
  k(\gamma\tau)=\varepsilon(\gamma)\,k(\tau),\qquad
  \varepsilon(\gamma)=(-1)^{b/2}.
  \tag{1.3}
\]
Consequently \(k:\mathbb H\to\mathbb C\setminus\{0,\pm1\}\) is a universal covering with deck group
\[
  H:=\{\gamma\in\Gamma(2):k(\gamma\tau)=k(\tau)\}
   =\left\{\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
      a,d\ \text{odd},\ b\equiv0\ (4),\ c\equiv0\ (2)\right\},
  \tag{1.4}
\]
and \([\mathrm{SL}_2(\mathbb Z):H]=12\).

**Proof.** First check \(\varepsilon\) is a homomorphism on \(\Gamma(2)\): if \(\gamma_1,\gamma_2\in\Gamma(2)\), the upper-right entry of \(\gamma_1\gamma_2\) is \(a_1b_2+b_1d_2\), and since \(a_1,d_2\) are odd,
\[
  \frac{a_1b_2+b_1d_2}{2}\equiv \frac{b_1}{2}+\frac{b_2}{2}\pmod 2.
\]
On the generators \(T^2\) and \(U\) we compute directly:
\(T^2\) sends \(\tau\mapsto\tau+2\), so \(q\) is unchanged but \(e^{\pi i(\tau+2)/4}=i e^{\pi i\tau/4}\); hence \(\vartheta_2\mapsto i\vartheta_2\), \(\vartheta_3\mapsto\vartheta_3\), and \(k\mapsto-k\), so \(\varepsilon(T^2)=-1=(-1)^{2/2}\).
For \(U=STS^{-1}\) with \(S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}\) (i.e. \(U=\begin{pmatrix}1&0\\2&1\end{pmatrix}=S T^{-2} S^{-1}\)): using the \(S\)-laws and the \(T^{-2}\)-invariance of \(\vartheta_3,\vartheta_4\) one gets
\[
  k(U\tau)=k'(T^{-2}S^{-1}\tau)=k'(S^{-1}\tau)=k(\tau),
\]
so \(\varepsilon(U)=1=(-1)^{0/2}\). Since \(\Gamma(2)\) is generated by \(-I,T^2,U\) and \(-I\) acts trivially, (1.3) follows.

Thus \(H=\ker\varepsilon\supset\Gamma(2)\). Its index in \(\mathrm{SL}_2(\mathbb Z)\) is \(6\cdot2=12\), and the congruence description (1.4) follows from \(b\equiv0\pmod4\) together with \(a,d\) odd and \(c\) even (which are the conditions of \(\Gamma(2)\)). Finally, \(\lambda=k^2:\mathbb H\to\mathbb C\setminus\{0,1\}\) is a universal covering with deck \(\Gamma(2)/\{\pm I\}\); the map \(k\) is the composition of \(\lambda\) with the twofold branched cover, and it takes values in \(\mathbb C\setminus\{0,\pm1\}\). Given \(w\in\mathbb C\setminus\{0,\pm1\}\), choose \(\tau\) with \(\lambda(\tau)=w^2\); replacing \(\tau\) by \(T^2\tau\) changes \(k(\tau)\) to \(-k(\tau)\), so one of the two choices has \(k(\tau)=w\). Hence \(k\) is onto, and since it is a locally univalent covering (a composition of the universal covering \(\lambda\) with the local square root away from \(0,\infty\)) with deck group \(H\), it is a universal covering. \(\square\)

The next lemma records the maximal analyticity of \(\lambda\) and \(k\).

### Lemma 2 (natural boundary on the real axis)

Neither \(\lambda\) nor \(k\) admits a holomorphic continuation across any point of \(\mathbb R\). In fact, for every real \(t\) there is a sequence \(\tau_n\in\mathbb H\), \(\tau_n\to t\), with \(|\lambda(\tau_n)|\to\infty\).

**Proof.** For \(r\in\mathbb Q\), choose \(\gamma_r\in\mathrm{SL}_2(\mathbb Z)\) with \(\gamma_r\infty=r\). As \(y\to+\infty\),
\[
  \lambda(\gamma_r(iy))=\text{one of }0,1,\infty
\]
because modulo \(\Gamma(2)\) the cusps fall into the three orbits of the anharmonic group generated by \(\lambda\mapsto1-\lambda\) (\(S\)) and \(\lambda\mapsto\lambda/(\lambda-1)\) (\(T\)); at \(\infty\), \(\lambda(iy)\sim16e^{-\pi y}\to0\). In every real interval there are rationals in the cusp orbit that maps to \(\infty\) (the denominator/numerator parity class of the cusp). Therefore, near every real \(t\), values of \(\lambda\) become arbitrarily large in modulus. A holomorphic extension across \(t\) would be bounded in a neighbourhood of \(t\), a contradiction. Since \(k^2=\lambda\), \(k\) has the same natural boundary. \(\square\)

---

## 2. Complex time: maximal domain and asymptotics

Let \(a\in\mathbb C\) and \(z\in\mathbb H\). The point \(az\) lies in \(\mathbb H\) exactly when
\[
  a\in\mathcal H_z:=\{a\in\mathbb C:\operatorname{Im}(az)>0\},
\]
an open half-plane bounded by the line through \(0\) in direction \(-iz\). Put
\[
  F_z(a):=k(az),\qquad a\in\mathcal H_z .
 \tag{2.1}
\]

### Proposition 1 (complex dilation variable)

For fixed \(z\in\mathbb H\), \(F_z\) is holomorphic on \(\mathcal H_z\) and its boundary line \(\partial\mathcal H_z=\{a:az\in\mathbb R\}\) is a natural boundary: no point of \(\partial\mathcal H_z\setminus\{0\}\) admits a holomorphic continuation.

**Proof.** Holomorphy is immediate from \(k\) holomorphic on \(\mathbb H\). If \(a_0\ne0\) lies on the boundary and \(F_z\) continued holomorphically to a neighbourhood of \(a_0\), then the local biholomorphism \(a\mapsto az\) (derivative \(z\ne0\)) would make \(k\) continue holomorphically across the nonzero real point \(a_0z\), contradicting Lemma 2. \(\square\)

For fractional iterates it is convenient to parametrize \(a=N^s\). Let \(N>0\), \(N\ne1\). Write \(z=|z|e^{i\varphi}\) with \(\varphi\in(0,\pi)\). Since
\[
  N^s=e^{s\log N}=e^{(\operatorname{Re}s)\log N}e^{i(\operatorname{Im}s)\log N},
\]
we have
\[
  \operatorname{Im}(N^s z)
    =|z|\,e^{(\operatorname{Re}s)\log N}\sin\bigl(\varphi+(\operatorname{Im}s)\log N\bigr).
  \tag{2.2}
\]
For \(N>1\) define the open horizontal strip
\[
  \mathcal S_{N,z}:=\left\{s\in\mathbb C:
     -\varphi<(\operatorname{Im}s)\log N<\pi-\varphi\right\}.
  \tag{2.3}
\]
It has width \(\pi/\log N\) and contains the whole real axis. (For \(0<N<1\), \(\mathcal S_{N,z}\) is defined by the same inequalities; it is still a strip of width \(\pi/|\log N|\), with the endpoints reversed in order.)

### Theorem 1 (maximal domain in complex fractional time)

Let \(N>1\) and \(z\in\mathbb H\). Then:
1. \(N^s z\in\mathbb H\) for all \(s\in\mathcal S_{N,z}\); equivalently, \(\mathcal S_{N,z}\) is exactly the component containing \(\mathbb R\) of \(\{s\in\mathbb C:\operatorname{Im}(N^s z)>0\}\).
2. The function
   \[
     \Phi_{N,z}(s):=k(N^s z)
   \]
   is holomorphic on \(\mathcal S_{N,z}\). Both boundary lines of \(\mathcal S_{N,z}\) are natural boundaries: \(\Phi_{N,z}\) admits no holomorphic continuation across any point of either line. Thus \(\mathcal S_{N,z}\) is the maximal domain of holomorphy containing the real axis.
3. For real \(z=iy\) (\(y>0\), \(N=2\)) \(\mathcal S_{N,z}\) is the strip \(|\operatorname{Im}s|<\pi/(2\log 2)\), so all real \(s\) are admissible and the strip is optimal.
4. Inside any closed substrip \(\delta\le\varphi+(\operatorname{Im}s)\log N\le\pi-\delta\), one has the exact asymptotics
   \[
     k(N^s z)=4e^{\pi iN^s z/2}\bigl(1-4e^{\pi iN^s z}+O(e^{2\pi iN^s z})\bigr),
     \qquad \operatorname{Re}s\to+\infty,
     \tag{2.4}
   \]
   \[
     k(N^s z)=1-8e^{-\pi i/(N^s z)}+O(e^{-2\pi i/(N^s z)}),
     \qquad \operatorname{Re}s\to-\infty.
     \tag{2.5}
   \]

**Proof.**
1. By (2.2), \(\operatorname{Im}(N^s z)>0\) iff \(\sin(\varphi+\operatorname{Im}(s)\log N)>0\), i.e.
\(\varphi+(\operatorname{Im}s)\log N\in(0,\pi)\pmod{2\pi}\). The interval \((0,\pi)\) gives (2.3), which contains \(\operatorname{Im}s=0\); the other intervals are translates by \(2\pi/\log N\), separated from the real axis.
2. Holomorphy follows since \(N^s z\in\mathbb H\). If \(s_0\) lies on a boundary line, then \(w_0:=N^{s_0}z\in\mathbb R\setminus\{0\}\). The map \(s\mapsto N^s z\) is holomorphic with derivative \(w_0\log N\ne0\), hence a local biholomorphism near \(s_0\). A holomorphic continuation of \(\Phi_{N,z}\) across \(s_0\) would give one of \(k\) across \(w_0\), contradicting Lemma 2.
3. For \(z=iy\), \(\varphi=\pi/2\), so (2.3) becomes \(-\pi/2<(\operatorname{Im}s)\log N<\pi/2\).
4. For \(\operatorname{Re}s\to+\infty\) in the substrip, \(\operatorname{Im}(N^s z)\to+\infty\), so \(q_s:=e^{\pi iN^s z}\to0\). Apply (1.2) at \(\tau=N^s z\):
\[
  k(N^s z)=4q_s^{1/2}(1-4q_s+O(q_s^2))
  \]
with \(q_s^{1/2}=e^{\pi iN^s z/2}\), giving (2.4).
For \(\operatorname{Re}s\to-\infty\), write \(w=N^s z\to0\) in \(\mathbb H\). Since \(-1/w\in\mathbb H\) and
\(\operatorname{Im}(-1/w)=\operatorname{Im}w/|w|^2\to+\infty\) (the angle stays bounded away from \(0,\pi\) in the substrip), the transformations give
\[
  1-\lambda(w)=\lambda(-1/w)=16e^{\pi i(-1/w)}+O(e^{2\pi i(-1/w)}).
\]
Also \(k(w)\to1\): on the simply connected half-disc \(\{0<|w|<\varepsilon,\ \operatorname{Im}w>0\}\), \(k\) has no zero and \(k^2=\lambda(w)\to1\) at \(0\); the branch with value \(1\) on the positive imaginary axis is therefore \(k(w)\to1\). Taking the square root,
\[
  k(w)=\sqrt{1-\lambda(-1/w)}
      =1-8e^{-\pi i/w}+O(e^{-2\pi i/w}),
\]
which is (2.5). \(\square\)

**Remark 2.1.** In the real variable \(s\) of archive `m4` one has \(L_s(k)=k(2^s z)=\Phi_{2,z}(s)\); Theorem 1 shows that this function is holomorphic on the strip \(|\operatorname{Im}s|<\pi/(2\log 2)\) and cannot be continued past its boundary. In particular, \(L_s(k)\) is not entire in \(s\).

---

## 3. General fractional Landen/Hecke correspondences and modular equations

Let \(a>0\) be real. For \(a\in\mathbb R\), the transformation \(\tau\mapsto a\tau\) is the lifted Landen correspondence: for \(k\in(0,1)\) with \(\tau(k)=iy\), \(L_a(k):=k(a\tau(k))\) is real analytic and \(L_a\circ L_b=L_{ab}\) (this is the substitution group of `m4`, now with the general parameter \(a\) rather than \(a=2^s\)). We use the action of \(\mathrm{SL}_2(\mathbb Z)\) on \(\mathbb H\) and write
\[
  M_a:=\begin{pmatrix}a&0\\0&1\end{pmatrix},\qquad
  M_a\begin{pmatrix}A&B\\C&D\end{pmatrix}M_a^{-1}
    =\begin{pmatrix}A&aB\\ C/a&D\end{pmatrix}.
  \tag{3.1}
\]
The action of \(M_a\) on \(\mathbb H\) is \(M_a\tau=a\tau\).

Recall from `m4` that the **modular equation of level \(a=p/q\)** for \(\lambda\) is the (irreducible) minimal polynomial \(\Phi_a(U,Y)\) of \(\lambda(a\tau)\) over \(\mathbb C(Y)\), where \(Y=\lambda(\tau)\). Its degree in \(U\) is
\[
  d(a)=d(p/q)=\psi^*(p)\psi^*(q),\qquad
  \psi^*(n)=n\prod_{\substack{\ell\mid n\\ \ell\ \mathrm{odd\ prime}}}\left(1+\frac1\ell\right),
  \tag{3.2}
\]
and \(\lambda(a\tau)\) is algebraic over \(\mathbb C(\lambda(\tau))\) iff \(a\in\mathbb Q_{>0}\) (`m4`, Theorem 3). We now determine the square-root variable \(k\).

### Lemma 3 (exact branch stabilizers)

Let \(a=p/q\) with \(\gcd(p,q)=1\), \(p,q\ge1\), and let
\[
  \Gamma(2)=\left\{\begin{pmatrix}A&B\\C&D\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z):
   A,D\ \mathrm{odd},\ B,C\ \mathrm{even}\right\},
\]
\[
  H=\left\{\begin{pmatrix}A&B\\C&D\end{pmatrix}\in\Gamma(2):B\equiv0\ (4)\right\}.
\]
Then:
1. The stabilizer in \(\Gamma(2)\) of the branch \(\lambda(a\tau)\) is
   \[
     G_a^\lambda=\{\gamma\in\Gamma(2):M_a\gamma M_a^{-1}\in\Gamma(2)\}
       =\{\gamma\in\Gamma(2):B\equiv0\ (2q),\ C\equiv0\ (2p)\}.
     \tag{3.3}
   \]
   Hence \([\Gamma(2):G_a^\lambda]=d(a)\).
2. The stabilizer in \(H\) of the branch \(k(a\tau)\) is
   \[
     G_a^k=\{\gamma\in H:M_a\gamma M_a^{-1}\in H\}
       =\{\gamma\in H:B\equiv0\ (4q),\ C\equiv0\ (2p)\}.
     \tag{3.4}
   \]
   Hence \([H:G_a^k]=d(a)\).
3. The stabilizer in \(\Gamma(2)\) of \(k(a\tau)\) is
   \[
     \widetilde G_a=\{\gamma\in\Gamma(2):M_a\gamma M_a^{-1}\in H\}
     =\begin{cases}
        \{\gamma\in\Gamma(2):B\equiv0\ (4q),\ C\equiv0\ (2p)\},&p\ \mathrm{odd},\\[2mm]
        \{\gamma\in\Gamma(2):B\equiv0\ (2q),\ C\equiv0\ (2p)\},&p\ \mathrm{even}.
      \end{cases}
     \tag{3.5}
   \]
   Hence \([\Gamma(2):\widetilde G_a]=2d(a)\) if \(p\) is odd, and \(=d(a)\) if \(p\) is even.

**Proof.** The branch of \(\lambda(a\tau)\) over \(\lambda(\tau)\) is \(\lambda(a\gamma\tau)\), \(\gamma\in\Gamma(2)\); two branches coincide iff \(M_a\gamma_1\gamma_2^{-1}M_a^{-1}\in\Gamma(2)\). Similarly for \(k\), whose deck group is \(H\) (Lemma 1), with \(H\) replacing \(\Gamma(2)\).

Let \(\gamma\in\Gamma(2)\): \(B=2b\), \(C=2c\) with \(b,c\in\mathbb Z\). By (3.1),
\[
  M_a\gamma M_a^{-1}=\begin{pmatrix}A&\frac{p}{q}B\\[1mm] \frac{q}{p}C&D\end{pmatrix}.
\]
The condition to lie in \(\Gamma(2)\) is that \(\frac{p}{q}B\) and \(\frac{q}{p}C\) are even:
\[
  \frac{p}{q}2b\in2\mathbb Z\iff \frac{pb}{q}\in\mathbb Z\iff q\mid b
   \iff B\equiv0\ (2q),
\]
and
\[
  \frac{q}{p}2c\in2\mathbb Z\iff \frac{qc}{p}\in\mathbb Z\iff p\mid c
   \iff C\equiv0\ (2p).
\]
This is (3.3). For \(\gamma\in H\) we have \(B=4b\); the condition \(M_a\gamma M_a^{-1}\in H\) consists of \(\frac pq B\equiv0\ (4)\) and \(\frac qp C\equiv0\ (2)\), i.e. \(pb/q\in\mathbb Z\) (so \(q\mid b\), \(B\equiv0\ (4q)\)) and \(p\mid c\) (so \(C\equiv0\ (2p)\)), giving (3.4).

For \(\widetilde G_a\), with \(\gamma\in\Gamma(2)\) write \(B=2b,C=2c\). The condition \(M_a\gamma M_a^{-1}\in H\) is
\[
  \frac{p}{q}B\equiv0\ (4)\iff \frac{2pb}{q}\equiv0\ (4)\iff \frac{pb}{q}\in2\mathbb Z,
  \qquad
  \frac qp C\equiv0\ (2)\iff p\mid c.
\]
If \(p\) is odd, \(\gcd(p,q)=1\) gives \(q\mid b\) and \(b/q\) even, i.e. \(B\equiv0\ (4q)\). If \(p\) is even (so \(q\) is odd), the condition is \(q\mid b\), i.e. \(B\equiv0\ (2q)\). This gives (3.5).

It remains to compute the indices. For positive integers \(A,B_{\rm mod}\), set
\[
  \Gamma(A,B_{\rm mod}):=\{\gamma\in\mathrm{SL}_2(\mathbb Z):b_\gamma\equiv0\ (A),\ c_\gamma\equiv0\ (B_{\rm mod})\}.
\]
The image modulo \(L:=\operatorname{lcm}(A,B_{\rm mod})\) consists of matrices with \(L/A\) choices for \(b\), \(L/B_{\rm mod}\) choices for \(c\), and \(\varphi(L)\) choices for \(a\) (with \(d\) determined by \(ad\equiv1\pmod L\)); since \(b c\equiv0\pmod L\), the reduction is onto the image, and
\[
  [\mathrm{SL}_2(\mathbb Z):\Gamma(A,B_{\rm mod})]
   =\frac{L^3\prod_{\ell\mid L}(1-\ell^{-2})}
          {\frac{L}{A}\frac{L}{B_{\rm mod}}\,L\prod_{\ell\mid L}(1-\ell^{-1})}
   =A B_{\rm mod}\prod_{\ell\mid L}\Bigl(1+\frac1\ell\Bigr).
  \tag{3.6}
\]
Also \([\mathrm{SL}_2(\mathbb Z):\Gamma(2)]=6\) and \([\mathrm{SL}_2(\mathbb Z):H]=12\). Applying (3.6):
- to (3.3) with \(A=2q\), \(B_{\rm mod}=2p\), \(L=2pq\) (since \(\gcd(p,q)=1\)), gives
  \[
    [\Gamma(2):G_a^\lambda]=\frac{1}{6}\cdot 4pq\cdot\frac32\prod_{\substack{\ell\mid pq\\ \ell\ \mathrm{odd}}}\left(1+\frac1\ell\right)
     =pq\prod_{\substack{\ell\mid pq\\ \ell\ \mathrm{odd}}}\left(1+\frac1\ell\right)=d(a);
  \]
- to (3.4) with \(A=4q\), \(B_{\rm mod}=2p\), \(L=\operatorname{lcm}(4q,2p)\) (whose prime divisors are exactly \(2\) and the odd primes dividing \(pq\)) gives
  \[
    [H:G_a^k]=\frac{1}{12}\cdot 8pq\cdot\frac32\prod_{\substack{\ell\mid pq\\ \ell\ \mathrm{odd}}}\left(1+\frac1\ell\right)=d(a);
  \]
- to (3.5) with \(A=4q\) (if \(p\) odd) or \(A=2q\) (if \(p\) even), \(B_{\rm mod}=2p\): for \(p\) odd the index is \(12d(a)\), for \(p\) even it is \(6d(a)\); dividing by \([\mathrm{SL}_2:\Gamma(2)]=6\) yields \(2d(a)\) and \(d(a)\), respectively. \(\square\)

**Remark 3.1 (a small correction to the archived subgroup display).** In archive `m4` the stabilizer of \(\lambda(N\tau)\) was displayed as \(\Gamma^0(2p)\cap\Gamma_0(2q)\) (i.e. \(B\equiv0\ (2p)\), \(C\equiv0\ (2q)\)). The exact condition (3.3) has the two off-diagonal moduli interchanged: \(B\equiv0\ (2q)\), \(C\equiv0\ (2p)\). The index formula (3.6) is symmetric in \(A,B_{\rm mod}\), so the degree formula \(d(p/q)=\psi^*(p)\psi^*(q)\) of `m4` is unaffected; only the displayed congruence description needed correction.

### Theorem 2 (fractional \(N\)-correspondences and algebraicity)

Let \(a>0\).
1. **(Semigroup.)** For \(k\in(0,1)\), \(L_a(k):=k(a\tau(k))\) satisfies \(L_a\circ L_b=L_{ab}\) for all \(a,b>0\), and \(L_a(0^+)=0,\ L_a(1^-)=1\).
2. **(General rational level.)** If \(a=p/q\in\mathbb Q_{>0}\) in lowest terms, the multivalued function \(\lambda(a\tau)\) has \(d(a)\) branches over \(\mathbb C(\lambda(\tau))\), and \(k(a\tau)\) has \(d(a)\) branches over \(\mathbb C(k(\tau))\); both are algebraic of degree \(d(a)\). More precisely, \(\deg_{\mathbb C(\lambda)}k(a\tau)=d(a)\) if \(p\) is even and \(2d(a)\) if \(p\) is odd.
3. **(Hecke correspondence.)** The branches \(\{\lambda(a\gamma\tau):\gamma\in\Gamma(2)\}\) define an irreducible algebraic correspondence on \(X(2)\) of degree \(d(a)\), namely the double-coset correspondence \(\Gamma(2)M_a\Gamma(2)\); for an integer \(N\ge2\) coprime to \(2\) this is the classical level-\(N\) Hecke correspondence on \(X(2)\), and for general even integer \(N\) it is the component generated by \(\operatorname{diag}(N,1)\) of the level-\(N\) Hecke correspondence. The branches \(\{k(a\gamma\tau):\gamma\in H\}\) define an irreducible algebraic correspondence on the \(k\)-line of degree \(d(a)\).
4. **(No-go for irrational levels and fractional iterates.)** If \(a\notin\mathbb Q\) is a positive real number, then \(k(a\tau)\) and \(\lambda(a\tau)\) have infinitely many distinct branches over \(\mathbb C(k(\tau))\) and over \(\mathbb C(\lambda(\tau))\), respectively; in particular they are transcendental over these fields. Hence for integer \(N\ge2\) and \(s\in\mathbb R\), the fractional iterate \(L_s^{(N)}:=L_{N^s}\) is algebraic over \(\mathbb C(k)\) **if and only if** \(N^s\in\mathbb Q_{>0}\); then its degree is \(d(N^s)\). For example:
   - \(N=4,\ s=\tfrac12\): \(4^{1/2}=2\), so \(L_{1/2}^{(4)}\) is the level-\(2\) correspondence, algebraic of degree \(2\);
   - \(N=9,\ s=\tfrac12\): level \(3\), degree \(4\);
   - \(N=2,\ s=\tfrac12\), or \(N=3,\ s=\tfrac12\): \(N^s\notin\mathbb Q\), so the half-iterate is transcendental with infinitely many branches.

**Proof.**
1. For \(k\in(0,1)\) let \(\tau=i y\) be the unique purely imaginary point with \(k(\tau)=k\). Then \(L_b(k)=k(b\tau)\) has nome representation at \(b\tau\), and \(k(b\tau)\in(0,1)\) again has purely imaginary inverse \(b\tau\); hence \(L_a(L_b(k))=k(a(b\tau))=k(ab\tau)\). The endpoint limits follow from \(k(iy)\to0\) as \(y\to\infty\) and \(k(iy)\to1\) as \(y\to0^+\).
2. The branch count is the index of the stabilizers computed in Lemma 3:
\[
  [\Gamma(2):G_a^\lambda]=d(a),\qquad [H:G_a^k]=d(a),\qquad [\Gamma(2):\widetilde G_a]=\begin{cases}2d(a),&p\ \text{odd},\\ d(a),&p\ \text{even}.\end{cases}
\]
A standard monodromy argument (as in `m4`, Step 1–2) shows that if an analytic function on \(\mathbb H\) has \(m<\infty\) branches over a base function field, then its minimal polynomial over that field has degree \(m\) and its coefficients are the elementary symmetric functions of the branches, which are single-valued; if there are infinitely many branches, it cannot be algebraic. Here the function field of \(X(2)\) is \(\mathbb C(\lambda)\) and, since \(H\) has index \(2\) in \(\Gamma(2)\) and \(k^2=\lambda\), the function field of \(X_H\) is \(\mathbb C(k)\); hence the elementary symmetric functions of the \(H\)-branches lie in \(\mathbb C(k)\). This gives the stated degrees and the assertion for rational \(a\). The \(\lambda\)-degree \(d(a)\) is the archived theorem of `m4`, reproduced here by the index computation (3.3); the new statements are the \(k\)-degrees and the exact stabilizers.
3. Irreducibility of the correspondence is equivalent to transitivity of the monodromy action of \(\Gamma(2)\) (respectively \(H\)) on the cosets \(\Gamma(2)/G_a^\lambda\) (respectively \(H/G_a^k\)); this is immediate since the deck group acts transitively on its own cosets. For integer \(N\), the double coset \(\Gamma(2)\operatorname{diag}(N,1)\Gamma(2)\) gives the level-\(N\) Hecke correspondence on \(X(2)\) (or its \(\operatorname{diag}(N,1)\)-component when \(N\) is even), of degree \(d(N)\).
4. Suppose \(a\notin\mathbb Q\) and two branches \(k(a\gamma_1\tau)\), \(k(a\gamma_2\tau)\) with \(\gamma_1,\gamma_2\in H\) coincide. Then \(M_a\gamma_1\gamma_2^{-1}M_a^{-1}\in H\), so the matrix
\[
  \begin{pmatrix}A&aB\\ C/a&D\end{pmatrix}\in H\subset\mathrm{SL}_2(\mathbb Z)
\]
for some \(\delta=\gamma_1\gamma_2^{-1}\in H\) with integer entries \(A,B,C,D\). Since \(aB\) and \(C/a\) are integers and \(a\) is irrational, necessarily \(B=C=0\). Then \(AD=1\), so \(\delta=\pm I\). Thus the only coincidences are \(\gamma_1=\gamma_2\) in \(\mathrm{PSL}_2(\mathbb Z)\), and there are infinitely many distinct branches. The same argument with \(\Gamma(2)\) in place of \(H\) applies to \(\lambda(a\tau)\). For the final statement take \(a=N^s\). \(\square\)

### Theorem 3 (factorization of the \(k\)-modular equation)

Let \(a=p/q\) with \(\gcd(p,q)=1\), \(d=d(a)\), and let \(\Phi_a(U,Y)\in\mathbb C(Y)[U]\) be the monic minimal polynomial of \(\lambda(a\tau)\) over \(\mathbb C(Y)\), \(Y=\lambda(\tau)\). Let \(k^2=Y\) and regard \(\Phi_a(X^2,Y)\) as a polynomial in \(X\) over \(\mathbb C(Y)=\mathbb C(\lambda)\).

1. If \(p\) is **odd**, then \(\Phi_a(X^2,Y)\) is irreducible over \(\mathbb C(Y)\) of degree \(2d\). Over \(\mathbb C(k)\) it factors into two distinct conjugate irreducible polynomials of degree \(d\):
   \[
     \Phi_a(X^2,k^2)=P_a(X,k)\,P_a^\sigma(X,k),
     \tag{3.7}
   \]
   where \(\sigma\) is the nontrivial automorphism of \(\mathbb C(k)/\mathbb C(\lambda)\) (\(k\mapsto-k\)), and \(P_a(X,k)\) is the minimal polynomial of \(k(a\tau)\) over \(\mathbb C(k)\).
2. If \(p\) is **even**, then \(\Phi_a(X^2,Y)\) is reducible over \(\mathbb C(Y)\):
   \[
     \Phi_a(X^2,Y)=P_a(X,Y)\,P_a(-X,Y),
     \tag{3.8}
   \]
   where \(P_a(X,Y)\in\mathbb C(Y)[X]\) is irreducible of degree \(d\), is the minimal polynomial of \(k(a\tau)\) over \(\mathbb C(\lambda)\) and remains irreducible over \(\mathbb C(k)\). In particular \(k(a\tau)\in\mathbb C(\lambda(\tau),\lambda(a\tau))\).
3. For \(a=2\) one has explicitly (up to a nonzero factor in \(\mathbb C(Y)\))
   \[
     \Phi_2(U,Y)=Y^2(U+1)^2-4(Y-2)^2U,
     \tag{3.9}
   \]
   and
   \[
     \Phi_2(X^2,Y)=\bigl(YX^2+2(Y-2)X+Y\bigr)
                    \bigl(YX^2-2(Y-2)X+Y\bigr).
     \tag{3.10}
   \]

**Proof.** The polynomial \(\Phi_a(X^2,Y)\) has degree \(2d\) in \(X\) and has \(k(a\tau)\) as a root (since \(k(a\tau)^2=\lambda(a\tau)\)). By Lemma 3 and Theorem 2, the minimal polynomial of \(k(a\tau)\) over \(\mathbb C(Y)\) has degree \(2d\) if \(p\) is odd and \(d\) if \(p\) is even.

If \(p\) is odd, the minimal polynomial over \(\mathbb C(Y)\) is therefore \(\Phi_a(X^2,Y)\) itself (monic after normalization), so it is irreducible. Let \(P_a(X,k)\in\mathbb C(k)[X]\) be the minimal polynomial of \(k(a\tau)\) over \(\mathbb C(k)\), of degree \(d\) by Theorem 2. Its norm under the quadratic extension \(\mathbb C(k)/\mathbb C(Y)\) is, up to a scalar, \(P_a(X,k)\sigma(P_a)(X,k)\in\mathbb C(Y)[X]\), of degree \(2d\), and it has \(k(a\tau)\) as a root; hence it is a scalar multiple of the irreducible polynomial \(\Phi_a(X^2,Y)\). Since \(P_a\in\mathbb C(k)[X]\) is irreducible and \(\sigma(P_a)\ne P_a\) (otherwise \(P_a\in\mathbb C(Y)[X]\) would give a polynomial of degree \(d<2d\) for \(k(a\tau)\) over \(\mathbb C(Y)\)), (3.7) follows.

If \(p\) is even, the minimal polynomial \(P_a(X,Y)\in\mathbb C(Y)[X]\) of \(k(a\tau)\) over \(\mathbb C(Y)\) has degree \(d\). Since \(\Phi_a(X^2,Y)\) is even in \(X\), \(P_a(-X,Y)\) also divides it. The two factors are distinct up to scalar: equality \(P_a(-X,Y)=\lambda P_a(X,Y)\) (with \(\lambda=\pm1\)) would make \(P_a\) even or odd; then \(P_a(X)=Q(X^2)\) or \(P_a(X)=X Q(X^2)\), so \(k(a\tau)^2=\lambda(a\tau)\) would have degree at most \(d/2\) over \(\mathbb C(Y)\), contradicting that \(\lambda(a\tau)\) has degree \(d\). Their product is monic of degree \(2d\), hence equals \(\Phi_a(X^2,Y)\) up to scalar, proving (3.8). Since \(\deg_{\mathbb C(Y)}P_a=d=\deg_{\mathbb C(k)}P_a\), \(P_a\) remains irreducible over the quadratic extension \(\mathbb C(k)\). Finally \(k(a\tau)^2=\lambda(a\tau)\in\mathbb C(Y)(\lambda(a\tau))\) and both extensions of \(\mathbb C(Y)\) have degree \(d\), so \(\mathbb C(Y)(k(a\tau))=\mathbb C(Y)(\lambda(a\tau))\).

For \(a=2\), Landen's transformation (1.1) gives \(k(2\tau)=(1-k')/(1+k')\). Put \(X=k(2\tau)\) and \(Y=\lambda(\tau)=k(\tau)^2\), so \(k'^2=1-Y\). From \(X(1+k')=1-k'\) we get \(k'=(1-X)/(1+X)\) and hence
\[
  (1-Y)=\frac{(1-X)^2}{(1+X)^2}
  \iff (1-Y)(1+X)^2-(1-X)^2=0.
\]
Expanding gives
\[
  -Y X^2+2(2-Y)X-Y=0
  \iff Y X^2+2(Y-2)X+Y=0,
\]
which is \(P_2(X,Y)=0\). Eliminating the sign of \(X\) (or multiplying by \(P_2(-X,Y)\)) yields
\[
  \bigl(Y(X^2+1)\bigr)^2-4(Y-2)^2X^2=0,
\]
i.e. \(Y^2(X^2+1)^2-4(Y-2)^2X^2=0\). Writing \(U=X^2\) gives (3.9); (3.10) is the displayed factorization. \(\square\)

**Remark 3.2.** Theorem 3 shows a genuine parity dichotomy: for odd numerator the square-root variable \(k(a\tau)\) requires the quadratic extension \(\mathbb C(k)/\mathbb C(\lambda)\) (so the \(k\)-modular equation splits only after adjoining \(k\)), whereas for even numerator \(k(a\tau)\) is already rational in \(\lambda(a\tau)\) over \(\mathbb C(\lambda)\), so the \(k\)-modular equation splits over \(\mathbb C(\lambda)\) itself. The level-\(2\) identity (3.10) is the first instance of the second case.

---

## 4. The fractional AGM at complex modulus and explicit error bounds

For \(\tau\in\mathbb H\) put
\[
  q:=e^{\pi i\tau},\qquad r:=|q|=e^{-\pi\operatorname{Im}\tau}\in(0,1).
\]
Let \(N>1\) and \(s\in\mathcal S_{N,\tau}\) (Theorem 1), so \(w:=N^s\tau\in\mathbb H\). Define
\[
  \mathcal A_s^{(N)}(\tau):=\vartheta_3(w)^{-2}
   =\left(\sum_{n\in\mathbb Z}e^{\pi i n^2N^s\tau}\right)^{-2}.
  \tag{4.1}
\]
At \(s=0\) we abbreviate \(\mathcal A_0(\tau):=\vartheta_3(\tau)^{-2}\). For real \(\tau=iy\) this is Gauss's AGM \(\mathcal A_0(\tau)=\mathrm{AGM}(1,k'(\tau))\).

### Theorem 4 (complex fractional AGM, semigroup, and error bounds)

Let \(\tau\in\mathbb H\), \(N>1\).
1. **(Semigroup.)** For \(s,t\in\mathbb C\) such that the arguments lie in the respective strips,
   \[
     \mathcal A_s^{(N)}(N^t\tau)=\mathcal A_{s+t}^{(N)}(\tau).
     \tag{4.2}
   \]
2. **(Classical AGM recurrence on the universal cover.)** Assume \(N=2\) and \(n\in\mathbb Z_{\ge0}\). Set \(k_n:=k(2^n\tau)\), \(k_n':=k'(2^n\tau)\) and
   \[
     a_n:=\frac{\mathcal A_0(\tau)}{\vartheta_3(2^n\tau)^{-2}}
        =\frac{\vartheta_3(2^n\tau)^2}{\vartheta_3(\tau)^2},
     \qquad
     b_n:=a_n k_n'.
     \tag{4.3}
   \]
   Then \(a_0=1,\ b_0=k'(\tau)\), and
   \[
     a_{n+1}=\frac{a_n+b_n}{2},\qquad b_{n+1}^2=a_nb_n,
     \tag{4.4}
   \]
   with \(b_{n+1}=a_{n+1}k_{n+1}'\). Moreover, as \(n\to\infty\),
   \[
     a_n\longrightarrow \mathcal A_0(\tau)=\vartheta_3(\tau)^{-2}
     =\mathrm{AGM}\bigl(1,k'(\tau)\bigr)
     \tag{4.5}
   \]
   (the last identity for real \(\tau=iy\) is Gauss's theorem; for complex \(\tau\) it defines the canonical branch of the complex AGM).
3. **(Explicit error bounds.)** Let
   \[
     r_s:=|e^{\pi iN^s\tau}|=e^{-\pi\operatorname{Im}(N^s\tau)}<1,
     \qquad
     E_s:=\frac{2r_s}{1-r_s}.
   \]
   Then
   \[
     \left|\vartheta_3(N^s\tau)^2-1\right|
        \le E_s(2+E_s),
     \tag{4.6}
   \]
   and if \(E_s<1\),
   \[
     \left|\mathcal A_s^{(N)}(\tau)-1\right|
       \le \frac{E_s(2+E_s)}{(1-E_s)^2}.
     \tag{4.7}
   \]
   Consequently, with \(a_s(\tau):=\mathcal A_0(\tau)/\mathcal A_s^{(N)}(\tau)
        =\vartheta_3(\tau)^{-2}\vartheta_3(N^s\tau)^2\),
   \[
     \left|a_s(\tau)-\mathcal A_0(\tau)\right|
       \le |\mathcal A_0(\tau)|\,E_s(2+E_s)
     \tag{4.8}
   \]
   for all \(s\in\mathcal S_{N,\tau}\). In particular, for \(N=2\) and \(s=n\in\mathbb Z_{\ge0}\),
   \[
     |a_n-\mathcal A_0(\tau)|
       \le |\mathcal A_0(\tau)|\,
          \frac{2r_n}{1-r_n}\left(2+\frac{2r_n}{1-r_n}\right),
     \qquad r_n=e^{-2^n\pi\operatorname{Im}\tau},
     \tag{4.9}
   \]
   a doubly exponential convergence rate in \(n\). Inside any closed substrip \(\delta\le\arg\tau+(\operatorname{Im}s)\log N\le\pi-\delta\), as \(\operatorname{Re}s\to+\infty\),
   \[
     |a_s(\tau)-\mathcal A_0(\tau)|
       =O\left(\exp\left(-\pi N^{\operatorname{Re}s}|\tau|\sin\delta\right)\right),
     \tag{4.10}
   \]
   while \(\mathcal A_s^{(N)}(\tau)\to1\) with
   \[
     \mathcal A_s^{(N)}(\tau)
       =1-4e^{\pi iN^s\tau}+O(e^{2\pi iN^s\tau}).
     \tag{4.11}
   \]
   As \(\operatorname{Re}s\to-\infty\) in the same substrip, \(\mathcal A_s^{(N)}(\tau)=-iN^s\tau+O(|N^s\tau|^2)\to0\).

**Proof.**
1. Equation (4.2) is immediate:
\(\mathcal A_s^{(N)}(N^t\tau)=\vartheta_3(N^s(N^t\tau))^{-2}=\vartheta_3(N^{s+t}\tau)^{-2}=\mathcal A_{s+t}^{(N)}(\tau)\).

2. We use the duplication identities (T1) and the Landen transformation (1.1). For \(\tau_n:=2^n\tau\),
\[
  \vartheta_3(\tau_n)^2=\vartheta_3(2\tau_n)^2+\vartheta_2(2\tau_n)^2,
  \qquad
  \vartheta_4(\tau_n)^2=\vartheta_3(2\tau_n)^2-\vartheta_2(2\tau_n)^2.
\]
Dividing by \(\vartheta_3(\tau_n)^2\) and writing \(k_n=k(\tau_n)=\vartheta_2(\tau_n)^2/\vartheta_3(\tau_n)^2\),
\(k_n'=\vartheta_4(\tau_n)^2/\vartheta_3(\tau_n)^2\), we get
\[
  \frac{\vartheta_3(2\tau_n)^2}{\vartheta_3(\tau_n)^2}
    =\frac{1+k_n'}{2},
  \qquad
  k_{n+1}=\frac{\vartheta_2(2\tau_n)^2}{\vartheta_3(2\tau_n)^2}
         =\frac{1-k_n'}{1+k_n'}.
\]
Hence, with \(a_n=\vartheta_3(2^n\tau)^2/\vartheta_3(\tau)^2\),
\[
  \frac{a_{n+1}}{a_n}
    =\frac{\vartheta_3(2^{n+1}\tau)^2}{\vartheta_3(2^n\tau)^2}
    =\frac{1+k_n'}{2},
\]
so \(a_{n+1}=a_n(1+k_n')/2=(a_n+b_n)/2\). Also
\[
  (k_{n+1}')^2=1-k_{n+1}^2
   =1-\left(\frac{1-k_n'}{1+k_n'}\right)^2
   =\frac{4k_n'}{(1+k_n')^2},
\]
and therefore
\[
  b_{n+1}^2=a_{n+1}^2(k_{n+1}')^2
   =a_n^2\frac{(1+k_n')^2}{4}\cdot\frac{4k_n'}{(1+k_n')^2}
   =a_n^2k_n'=a_nb_n.
\]
The identities \(a_0=1\), \(b_0=k_0'=k'(\tau)\) are immediate. Since \(r=|e^{\pi i\tau}|<1\), we have \(|e^{\pi i2^n\tau}|=r^{2^n}\to0\), so \(\vartheta_3(2^n\tau)\to1\) and \(a_n=\vartheta_3(2^n\tau)^2/\vartheta_3(\tau)^2\to\vartheta_3(\tau)^{-2}=\mathcal A_0(\tau)\). For real \(\tau=iy\), (4.3)–(4.5) reduce to the classical Gauss AGM iteration with positive square roots.

3. For any \(w\in\mathbb H\) with \(r_w:=|e^{\pi iw}|<1\),
\[
  \vartheta_3(w)-1=2\sum_{n\ge1}e^{\pi i n^2w},
  \qquad
  |\vartheta_3(w)-1|\le2\sum_{n\ge1}r_w^n=\frac{2r_w}{1-r_w}=:E(r_w).
\]
Therefore
\[
  |\vartheta_3(w)^2-1|
   =|\vartheta_3(w)-1|\,|\vartheta_3(w)+1|
   \le E(r_w)(2+E(r_w)),
\]
which gives (4.6) with \(w=N^s\tau\). Moreover, if \(E(r_w)<1\), then \(|\vartheta_3(w)|\ge1-E(r_w)>0\), and
\[
  |\vartheta_3(w)^{-2}-1|
   =\frac{|\vartheta_3(w)^2-1|}{|\vartheta_3(w)|^2}
   \le\frac{E(r_w)(2+E(r_w))}{(1-E(r_w))^2},
\]
which is (4.7). For (4.8), note that
\[
  a_s(\tau)-\mathcal A_0(\tau)
   =\mathcal A_0(\tau)\bigl(\vartheta_3(N^s\tau)^2-1\bigr),
\]
so (4.6) applies. For \(N=2,\ s=n\), \(r_n=e^{-2^n\pi\operatorname{Im}\tau}\), yielding (4.9). As \(\operatorname{Re}s\to+\infty\) in a closed substrip, (2.2) gives
\[
  r_s=\exp\bigl(-\pi |\tau|\,N^{\operatorname{Re}s}\sin(\arg\tau+(\operatorname{Im}s)\log N)\bigr)
      \le\exp\bigl(-\pi|\tau|\sin\delta\,N^{\operatorname{Re}s}\bigr),
\]
and since \(E_s\sim2r_s\), (4.8) gives (4.10). Formula (4.11) follows from \(\vartheta_3(w)=1+2e^{\pi iw}+O(e^{4\pi iw})\) and squaring. The last assertion follows from \(\vartheta_3(-1/w)=(-iw)^{1/2}\vartheta_3(w)\); for \(w=N^s\tau\to0\) in \(\mathbb H\), \(-1/w\in\mathbb H\) escapes to \(\infty\), so \(\vartheta_3(-1/w)\to1\) and \(\vartheta_3(w)^{-2}\sim(-iw)\), i.e. \(\mathcal A_s^{(N)}(\tau)\sim -iN^s\tau\). \(\square\)

**Remark 4.1.** The bounds (4.7)–(4.9) are uniform in \(\tau\) on compact subsets of \(\mathbb H\). For \(\tau\) approaching the real boundary (\(\operatorname{Im}\tau\to0\)) the rate degenerates because \(r=e^{-\pi\operatorname{Im}\tau}\to1\); this is unavoidable since \(\mathcal A_0(\tau)=\vartheta_3(\tau)^{-2}\) has a natural boundary on \(\mathbb R\). For real \(\tau=iy\), \(r_s\in(0,1)\), and the two-sided positivity bounds of `m4` are recovered; (4.9) is the complex-modulus extension with explicit constant.

**Remark 4.2 (branch dependence of the complex AGM).** The function \(\mathcal A_0(\tau)=\vartheta_3(\tau)^{-2}\) is a function on the universal cover \(\mathbb H\), not on the \(k\)-plane alone: the deck transformation \(U=\begin{pmatrix}1&0\\2&1\end{pmatrix}\in H\) fixes \(k\) but sends \(k'\mapsto-k'\) and \(\mathcal A_0\mapsto(2\tau+1)^{-1}\mathcal A_0\). Thus for complex modulus the AGM naturally depends on the chosen branch of \(k'=\sqrt{1-k^2}\); Theorem 4 is stated on the universal cover (equivalently for a chosen \(\tau\in\mathbb H\)), which removes any ambiguity. For real \(k\in(0,1)\) there is a unique positive branch and \(L_s(k)\), \(\mathcal A_0\) are single-valued.

---

## 5. Proof status and verification

### New results proved in this report

* **Lemma 1** (stabilizer \(H\) of \(k\), character \((-1)^{b/2}\), index 12) — proved.
* **Lemma 2** (natural boundary of \(\lambda\) and \(k\) on \(\mathbb R\)) — proved.
* **Proposition 1** (maximal half-plane of \(a\mapsto k(az)\)) — proved.
* **Theorem 1** (maximal strip in complex \(s\), natural boundary, cusp asymptotics (2.4)–(2.5)) — proved.
* **Lemma 3** (exact branch stabilizers in \(\Gamma(2)\) and \(H\), index computations) — proved; includes the correction recorded in Remark 3.1.
* **Theorem 2** (general rational \(N\) fractional Landen/Hecke correspondences, degree \(d(a)\) in \(k\) and \(\lambda\), irrational no-go, algebraic fractional iterates iff \(N^s\in\mathbb Q\)) — proved, using the archived \(\lambda\)-degree theorem of `m4` for the \(\lambda\)-part and proving the new \(k\)-part.
* **Theorem 3** (parity-dependent factorization of \(\Phi_a(X^2,Y)\), explicit level-2 identity) — proved.
* **Theorem 4** (complex fractional AGM, semigroup, AGM recurrence on the universal cover, explicit error bounds and asymptotics) — proved.

### Imported classical facts

All are listed in `sources.md`: Jacobi theta transformations, duplication and product formulae (DLMF §20.2, §20.5, §20.7; archive `m4`), modular lambda uniformization (Shimura), Gauss's AGM theorem (Borwein–Borwein), and elementary group theory of \(\mathrm{SL}_2(\mathbb Z/L)\). The archived results of `m4` used are the algebraicity criterion/degree \(d(a)\) for \(\lambda(a\tau)\). No external unverified claim is used.

### Numerical verification

`verify.py` is deterministic (mpmath with working precision 60 decimal digits, explicit branches for \(\vartheta_2\)), and its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. It checks, among other things:
* theta identities, \(k(2\tau)=(1-k'(\tau))/(1+k'(\tau))\) at complex \(\tau\);
* \(k(T^2\tau)=-k(\tau)\), \(k(U\tau)=k(\tau)\), and the character \(k(\gamma\tau)=(-1)^{b/2}k(\tau)\) on random \(\gamma\in\Gamma(2)\);
* the strip condition (2.2), boundary mapping to the real axis, the group law for \(L_a\), and the asymptotic expansions (2.4), (2.5) at complex \(s\);
* the index formulas (3.3)–(3.6) by exact finite enumeration for many rational levels \(p/q\), including the parity dichotomy of Lemma 3;
* the exact level-2 factorization (3.9)–(3.10) symbolically in SymPy and the root identity \(P_2(k(2\tau),k(\tau))=0\) to high precision; membership tests for the stabilizer congruences;
* the theta duplication and Landen identities, the AGM recurrence (4.4) at complex \(\tau\), convergence to \(\vartheta_3(\tau)^{-2}\), and the error bounds (4.6), (4.8), (4.9) at complex \(\tau\) and fractional \(s\).

Numerical checks confirm but do not replace the proofs above.

### What remains open

The results here settle the four items of Open Question 4 of the first volume in the form stated there. Natural further questions not addressed here include: explicit formulas for the coefficients of the factors \(P_a(X,k)\) for general \(a\); the arithmetic of the branch values at CM points for general rational \(a\) (beyond the \(a=2\) examples of `m4`); and the analogous fractional Landen calculus in finite characteristic or for higher-rank isogeny correspondences.
