# Fractional Laplacian on flat elliptic curves: shifted Epstein fractional Green kernels, CM determinants, and a meromorphic no-go theorem

**Member m5, swarm smy4yer44 (direction d3).**

All assertions below are unconditional unless explicitly marked as an imported classical fact (listed in §2 and in `sources.md`). Complete proofs are given in §§1–5; deterministic numerical checks are in `verify.py` with saved output `verify_output.txt` whose final line is `ALL CHECKS PASSED`. Nothing in this report re-proves archived results; the relation to the archive is stated in §2.4.

---

## 0. Main results at a glance

Let $\tau=\tau_1+i\tau_2\in\mathbb H$, $A=\operatorname{Im}\tau$, and let
\[
  E_\tau=\mathbb C/\Lambda_\tau,\qquad \Lambda_\tau=\mathbb Z+\tau\mathbb Z,
\]
be the flat complex torus (elliptic curve) of area $A$ with the Euclidean metric $|dz|^2$ induced from $\mathbb C$. Let $\Delta$ be its Laplace–Beltrami operator and, for $s>0$, let
\[
  L_s:=(-\Delta)^{s/2}
\]
be the spectral fractional Laplacian on functions (zero mode annihilated).

**Theorem A (spectral zeta, fractional determinant, CM values).**
1. For $\Re w>1$,
   \[
     \zeta_\tau(w):=\sum_{(m,n)\in\mathbb Z^2\setminus\{(0,0)\}}
        \lambda_{m,n}^{-w}
     =2(4\pi^2)^{-w}A^{w}\,\zeta_R(2w)\,E(\tau,w),
   \tag{A.1}
   \]
   where $\lambda_{m,n}=4\pi^2|m\tau-n|^2/A^2$ and $E(\tau,w)=\frac12\sum_{(c,d)=1}A^w/|c\tau+d|^{2w}$ is the standard nonholomorphic Eisenstein series. The right side gives the meromorphic continuation: $\zeta_\tau$ is regular except for a simple pole at $w=1$ with
   \[
      \operatorname{Res}_{w=1}\zeta_\tau(w)=\frac{A}{4\pi},
      \qquad \zeta_\tau(0)=-1,\qquad \zeta_\tau(-k)=0\quad(k\ge1).
   \tag{A.2}
   \]
2. With $\eta$ the Dedekind eta function,
   \[
     \zeta_\tau'(0)=-\log\bigl(A^2|\eta(\tau)|^4\bigr),
     \qquad
     \det\nolimits_\zeta(-\Delta)=e^{-\zeta_\tau'(0)}=A^2|\eta(\tau)|^4.
   \tag{A.3}
   \]
   Consequently, for every real $s>0$,
   \[
     \det\nolimits_\zeta(L_s)
       =\exp\!\Bigl(-\frac{d}{dw}\Big|_{w=0}\zeta_\tau(sw/2)\Bigr)
       =\bigl(A^2|\eta(\tau)|^4\bigr)^{s/2}
       =A^{s}|\eta(\tau)|^{2s}.
   \tag{A.4}
   \]
3. For $\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$,
   \[
      \zeta_{\gamma\tau}(w)=|c\tau+d|^{-2w}\zeta_\tau(w),\qquad
      \det\nolimits_\zeta(L_s|_{\gamma\tau})=|c\tau+d|^{-s}\det\nolimits_\zeta(L_s|_\tau).
   \tag{A.5}
   \]
4. At the CM points $\tau=i$ and $\tau=\rho:=e^{2\pi i/3}$,
   \[
     \det\nolimits_\zeta(L_s|_{E_i})
       =\left(\frac{\Gamma(\frac14)^4}{16\pi^3}\right)^{s/2},
     \qquad
     \det\nolimits_\zeta(L_s|_{E_\rho})
       =\left(\frac{3^{3/2}\Gamma(\frac13)^6}{64\pi^4}\right)^{s/2}.
   \tag{A.6}
   \]

**Theorem B (fractional Green kernel = shifted Epstein zeta).**
For $0<s<2$ put $w:=1-s/2\in(0,1)$ and
\[
   c_s:=\frac{\Gamma(1-s/2)}{2^{s}\pi\,\Gamma(s/2)}>0.
\tag{B.1}
\]
Let $G_{\tau,s}$ be the zero-mean Green kernel of $L_s$:
\[
   L_s G_{\tau,s}=\delta_0-\frac1A,\qquad \int_{E_\tau}G_{\tau,s}\,dA=0.
\tag{B.2}
\]
1. For $z\in\mathbb C\setminus\Lambda_\tau$,
   \[
     \boxed{\;
       G_{\tau,s}(z)=c_s\sum_{\omega\in\Lambda_\tau}|z+\omega|^{-2w}
       =c_s\,\sum_{\omega\in\Lambda_\tau}|z+\omega|^{s-2}
     \;}
\tag{B.3}
   \]
   where the lattice sum is understood by analytic continuation (it is the shifted Epstein zeta function $K_w(z;\tau)$); as a periodic distribution it is the Fourier series
   \[
     G_{\tau,s}(z)=\frac1A\sum_{(m,n)\ne(0,0)}
        \frac{e^{2\pi i(mx+ny)}}{\lambda_{m,n}^{s/2}},
        \qquad z=x+\tau y,\quad x,y\in\mathbb R/\mathbb Z .
   \tag{B.4}
   \]
2. At the source,
   \[
     G_{\tau,s}(z)=c_s|z|^{s-2}+c_s Z_\tau(1-s/2)+O(|z|^2)
     \qquad(z\to0),
   \tag{B.5}
   \]
   where
   \[
      Z_\tau(w):=\sum_{\omega\in\Lambda_\tau\setminus\{0\}}|\omega|^{-2w}
      \quad(\Re w>1,\ \text{analytic continuation})
   \tag{B.6}
   \]
   is the Epstein zeta function of $\Lambda_\tau$. In particular the regular part is
   \[
      R_s(\tau):=\lim_{z\to0}\bigl(G_{\tau,s}(z)-c_s|z|^{s-2}\bigr)
      =\frac{\Gamma(1-s/2)}{2^{s}\pi\,\Gamma(s/2)}\,Z_\tau(1-s/2).
   \tag{B.7}
   \]
3. Modular law: for $\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$,
   \[
     G_{\gamma\tau,s}(z)=|c\tau+d|^{2-s}\,G_{\tau,s}\bigl((c\tau+d)z\bigr),
     \qquad
     R_s(\gamma\tau)=|c\tau+d|^{2-s}R_s(\tau).
   \tag{B.8}
   \]
4. Classical limit $s\to2$: for fixed $z\notin\Lambda_\tau$,
   \[
     \lim_{s\to2^-}G_{\tau,s}(z)=G_{\tau,2}(z),
   \qquad
   G_{\tau,2}(z)=-\frac1{2\pi}\log|z|+R_2(\tau)+O(|z|^2)\quad(z\to0),
   \]
   with
   \[
     R_2(\tau)=\frac{Z_\tau'(0)}{4\pi}
       =-\frac1{4\pi}\log\bigl(4\pi^2|\eta(\tau)|^4\bigr).
   \tag{B.9}
   \]
   (The individual $R_s(\tau)$ has a simple pole at $s=2$ with residue $1/(2\pi)$; it cancels the diverging constant term $c_s|z|^{s-2}$ in (B.5).)
5. Arithmetic CM specializations: with $\beta$ the Dirichlet beta function and $L(w,\chi_{-3})$ the Dirichlet $L$-function of the nontrivial character modulo $3$,
   \[
     Z_i(w)=4\zeta_R(w)\beta(w),\qquad
     Z_\rho(w)=6\zeta_R(w)L(w,\chi_{-3}),
   \tag{B.10}
   \]
   and hence for $0<s<2$,
   \[
     R_s(i)=\frac{4\,\Gamma(1-s/2)}{2^{s}\pi\,\Gamma(s/2)}
        \,\zeta_R(1-s/2)\beta(1-s/2),
     \qquad
     R_s(\rho)=\frac{6\,\Gamma(1-s/2)}{2^{s}\pi\,\Gamma(s/2)}
        \,\zeta_R(1-s/2)L(1-s/2,\chi_{-3}).
   \tag{B.11}
   \]

**Theorem C (sharp no-go: no nonconstant meromorphic function has meromorphic fractional Laplacian).**
Let $f$ be meromorphic on $E_\tau$ and let $L_s f$ be understood in the distributional sense (spectral extension from $C^\infty(E_\tau)$).
1. If $0<s<2$ and $p$ is a pole of $f$ of order $m\ge1$ with Laurent coefficient $c_{-m}\ne0$, then, in the local coordinate $z$ around $p$,
   \[
     \boxed{\;
       L_s f(z)=c_{-m}\,C_m(s)\,(z-p)^{-m}|z-p|^{-s}
                 +O\bigl(|z-p|^{-m-s+1}\bigr),
       \qquad
       C_m(s)=\frac{2^{s}\Gamma(m+s/2)}{\Gamma(m)\Gamma(1-s/2)}>0.
     \;}
   \tag{C.1}
   \]
   In particular $L_s f$ is not real-analytic at $p$ when $s\notin2\mathbb Z$ and is not holomorphic on any punctured neighbourhood of $p$ for any $s\in(0,2)$.
2. The same formula (as an equality of homogeneous distributions/finite parts, with the same nonzero coefficient $C_m(s)$) holds for every $s>0$ with $s\notin 2\mathbb Z_{\ge1}$.
3. If $s=2^k$ is a positive even integer, then $L_s f=(-\Delta)^k f$ is a distribution supported on the poles of $f$; it is nonzero whenever $f$ is nonconstant.
4. Consequently, for every $s>0$:
   \[
     \bigl\{\,f\in \mathcal M(E_\tau): L_s f\in\mathcal M(E_\tau)\,\bigr\}
       =\mathbb C\cdot 1 .
   \tag{C.2}
   \]
   For constants $L_s1=0$; for every nonconstant meromorphic $f$, $L_s f$ is not a meromorphic function.
5. Corollary (no fractional divisor/theta interpretation): for every $0<s<2$, the fractional Green kernel $G_{\tau,s}$ is not meromorphic and is not an algebraic function over $\mathbb C(E_\tau)$; its singularity at $0$ is radial $c_s|z|^{s-2}$, not a holomorphic/Puiseux singularity. Only the limit $s\to2$ has the logarithmic singularity of a theta/Green function.

---

## 1. Geometry and spectral setup

We use the uniformization $z=x+\tau y$ with $x,y\in\mathbb R/\mathbb Z$. Then $dA(z)=A\,dx\,dy$, $A=\operatorname{Im}\tau$, and the flat Laplacian is
\[
  \Delta=\partial_u^2+\partial_v^2=4\partial_z\partial_{\bar z}
  \qquad(z=u+iv).
\]
The characters of $E_\tau$ are $e_{m,n}(z)=e^{2\pi i(mx+ny)}$, $m,n\in\mathbb Z$. In terms of the Euclidean coordinate $z$, $m x+n y=\operatorname{Re}(k_{m,n}\bar z)$ with
\[
   k_{m,n}=\frac{i}{A}(n-m\tau)\in\Lambda_\tau^*,
   \qquad |k_{m,n}|=\frac{|n-m\tau|}{A}.
\]
Hence
\[
   -\Delta e_{m,n}=(2\pi|k_{m,n}|)^2e_{m,n},
   \qquad
   \lambda_{m,n}:=4\pi^2\frac{|m\tau-n|^2}{A^2},\qquad \lambda_{0,0}=0.
\tag{1.1}
\]
The measure-normalized eigenbasis is $\phi_{m,n}=e_{m,n}/\sqrt A$, and the spectral fractional Laplacian acts by
\[
   L_s e_{m,n}=\lambda_{m,n}^{s/2}e_{m,n}\quad((m,n)\ne(0,0)),
   \qquad L_s 1=0.
\tag{1.2}
\]
For $s>0$ this defines a positive elliptic pseudodifferential operator of order $s$ on $E_\tau$; for $0<s<2$ on functions it also has the Riesz representation used only qualitatively in §5 (see (I.5) and (I.6) in §2).

The spectral zeta function is
\[
   \zeta_\tau(w)=\sum_{(m,n)\ne(0,0)}\lambda_{m,n}^{-w}
      =(4\pi^2)^{-w}A^{2w}\sum_{(m,n)\ne(0,0)}|m\tau-n|^{-2w}.
\tag{1.3}
\]
By the change $(m,n)\mapsto(m,-n)$ (the lattice is symmetric),
\[
   Z_\tau(w):=\sum_{\omega\in\Lambda_\tau\setminus\{0\}}|\omega|^{-2w}
      =\sum_{(m,n)\ne(0,0)}|m\tau+n|^{-2w}
      =\sum_{(m,n)\ne(0,0)}|m\tau-n|^{-2w},
\tag{1.4}
\]
so
\[
   \zeta_\tau(w)=(4\pi^2)^{-w}A^{2w}Z_\tau(w).
\tag{1.5}
\]

## 2. Imported classical facts and relation to the archive

The following are classical facts, used as stated, with precise references in `sources.md`.

**(I.1) Nonholomorphic Eisenstein series.** For $\tau\in\mathbb H$ and $w\in\mathbb C$,
\[
  E(\tau,w)=\frac12\sum_{\substack{(c,d)\in\mathbb Z^2\\(c,d)=1}}
     \frac{(\operatorname{Im}\tau)^w}{|c\tau+d|^{2w}}
\]
converges absolutely for $\Re w>1$, is $\mathrm{SL}_2(\mathbb Z)$-invariant, continues meromorphically to $\mathbb C$ with a simple pole at $w=1$ of residue $3/\pi$, is regular at nonpositive integers, and satisfies $E(\tau,0)=1$.

**(I.2) Kronecker second limit formula for binary Epstein zeta.** For the lattice $\Lambda_\tau$,
\[
   Z_\tau(w)=\sum_{(m,n)\ne(0,0)}|m\tau+n|^{-2w}
\]
is meromorphic with the only pole at $w=1$ (residue $\pi/A$), satisfies
\[
   Z_\tau(0)=-1,\qquad
   Z_\tau'(0)=-\log\bigl(4\pi^2|\eta(\tau)|^4\bigr),
\tag{2.1}
\]
and $Z_\tau(-k)=0$ for integers $k\ge1$ (the last also follows from the functional equation).

**(I.3) Dedekind eta transformation and CM values.** $\eta$ is holomorphic and nonvanishing on $\mathbb H$,
\[
   \eta(\gamma\tau)=\varepsilon(\gamma)(c\tau+d)^{1/2}\eta(\tau)
   \quad(\gamma\in\mathrm{SL}_2(\mathbb Z),\ \varepsilon(\gamma)\in S^1),
\]
so $|\eta(\gamma\tau)|=|c\tau+d|^{1/2}|\eta(\tau)|$. Chowla–Selberg evaluations:
\[
   \eta(i)=\frac{\Gamma(\frac14)}{2\pi^{3/4}},\qquad
   |\eta(e^{2\pi i/3})|=\frac{3^{1/8}\Gamma(\frac13)^{3/2}}{2\pi}.
\tag{2.2}
\]

**(I.4) Fourier transforms of homogeneous distributions in $\mathbb R^2$.** With
$\widehat f(\xi)=\int_{\mathbb R^2}f(x)e^{-2\pi ix\cdot\xi}\,dx$ and polar coordinates
$x=re^{i\theta}$, $\xi=\rho e^{i\varphi}$, one has, by analytic continuation,
\[
   \widehat{r^\lambda e^{ik\theta}}(\xi)
   =\pi^{-\lambda-1}(-i)^{-k}
      \frac{\Gamma\bigl(\frac{\lambda-k+2}{2}\bigr)}
           {\Gamma\bigl(\frac{-\lambda-k}{2}\bigr)}
      \rho^{-\lambda-2}e^{-ik\varphi}.
\tag{2.3}
\]
This is the standard formula for the Fourier transform of homogeneous distributions (Gel'fand–Shilov; see also the elementary derivation in the proof of Lemma 5.1 below).

**(I.5) Riesz representation of the fractional Laplacian.** For $0<s<2$ and smooth periodic $f$ on $E_\tau$,
\[
   L_s f(z)=c_{2,s}\,\mathrm{PV}\!\int_{E_\tau}\bigl(f(z)-f(w)\bigr)
      K^{(\tau)}_s(z-w)\,dA(w),
   \qquad
   K^{(\tau)}_s(u)=\sum_{\omega\in\Lambda_\tau}|u+\omega|^{-2-s},
\tag{2.4}
\]
with $c_{2,s}=2^s\Gamma(1+s/2)/(\pi|\Gamma(-s/2)|)$. This is the torus case of the Riesz kernel formula; it also follows directly from (2.3) and Fourier series. On $\mathbb R^2$ the same representation holds with kernel $|u|^{-2-s}$.

**(I.6) Pseudolocal property.** An elliptic classical pseudodifferential operator on a compact manifold is pseudolocal: if two distributions agree (or are smooth) on an open set $U$, their images under the operator agree (or are smooth) on $U$. Its action on distributions is continuous. The principal symbol of $L_s=(-\Delta)^{s/2}$ in a local Euclidean coordinate is $(2\pi|\xi|)^s$. (References: Hörmander, *The Analysis of Linear Partial Differential Operators* III.)

**(I.7) Meromorphic functions and algebraic functions on a compact curve.** A nonconstant meromorphic function on a compact Riemann surface has at least one pole. An algebraic function over $\mathbb C(E_\tau)$ has, at any point in a local coordinate $t$, a Puiseux expansion
$\sum_{j\ge -N}a_j t^{j/q}$ with integer $q\ge1$ (finite principal part at a pole); in particular its leading singular term at a pole is $a\,t^{N'}$ for an integer $N'$ (a holomorphic angular factor $e^{iN'\theta}$ in polar coordinates). We use only this elementary consequence of the Weierstrass preparation theorem.

**(I.8) Dirichlet series of the square and hexagonal lattices.** For $\Re w>1$,
\[
  \sum_{(m,n)\ne(0,0)}(m^2+n^2)^{-w}=4\zeta_R(w)\beta(w),
  \qquad
  \sum_{(m,n)\ne(0,0)}(m^2-mn+n^2)^{-w}
      =6\zeta_R(w)L(w,\chi_{-3}),
\tag{2.5}
\]
where $\beta(w)=L(w,\chi_{-4})=\sum_{n\ge0}(-1)^n(2n+1)^{-w}$ and
$L(w,\chi_{-3})=\sum_{n\ge1}\chi_{-3}(n)n^{-w}$ with $\chi_{-3}(1)=1$, $\chi_{-3}(2)=-1$,
$\chi_{-3}(0)=0$. These are the classical two-squares and Eisenstein-integer representation identities.

### 2.4 Relation to the archive (no duplication)

The archive `results/fractional_qseries_modular_findings` treats the spectral fractional Laplacian on the one-dimensional circle (`m7`), fractional powers of the hyperbolic Laplacian on the upper half-plane acting on the hyperbolic Eisenstein series (`m2`), and GJMS operators on round spheres (`m8`). The follow-up volume `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m2` treats fractional kernels on the **unit cubic torus** $\mathbb T^d=\mathbb R^d/\mathbb Z^d$ (lattice $\mathbb Z^d$, additive twists, square-torus half-twists) and sphere Green kernels. None of these results concerns: (a) the flat **elliptic curve** $E_\tau=\mathbb C/(\mathbb Z+\tau\mathbb Z)$ as a family over $\tau\in\mathbb H$, (b) the identification of its fractional Green kernel with the **shifted Epstein zeta function** $K_w(z;\tau)$, its regular part and modular transformation law, (c) the fractional determinant on the general elliptic curve and its CM special values, or (d) the local no-go theorem for the fractional Laplacian of meromorphic functions. The classical Kronecker formula (I.2) and the variety of theta/Eisenstein special values are imported, not re-proved.

---

## 3. Proof of Theorem A

### 3.1 Spectral zeta function

For $\Re w>1$, using (1.4),
\[
   Z_\tau(w)=\sum_{\substack{(m,n)\in\mathbb Z^2\setminus\{0\}}}
      |m\tau+n|^{-2w}.
\]
Every nonzero pair $(m,n)$ is uniquely $k(c,d)$ with $k\ge1$ and $(c,d)=1$, hence
\[
  Z_\tau(w)=\zeta_R(2w)\sum_{(c,d)=1}|c\tau+d|^{-2w}
          =2\zeta_R(2w)A^{-w}E(\tau,w).
\tag{3.1}
\]
Substituting into (1.5) gives (A.1):
\[
   \zeta_\tau(w)
    =(4\pi^2)^{-w}A^{2w}\cdot 2\zeta_R(2w)A^{-w}E(\tau,w)
    =2(4\pi^2)^{-w}A^{w}\zeta_R(2w)E(\tau,w).
\]
By (I.1) and the fact that $\zeta_R$ is entire except the simple pole at $1$, the right side is meromorphic in $\mathbb C$ with a single simple pole at $w=1$ and no poles at nonpositive integers. The residue at $w=1$ is
\[
  2(4\pi)^{-1}A\,\zeta_R(2)\,\frac{3}{\pi}
   =\frac{A}{2\pi}\cdot\frac{\pi^2}{6}\cdot\frac{3}{\pi}
   =\frac{A}{4\pi}.
\]
At $w=0$, $\zeta_R(0)=-1/2$ and $E(\tau,0)=1$, so $\zeta_\tau(0)=2\cdot1\cdot1\cdot(-1/2)\cdot1=-1$. For $w=-k$, $k\ge1$, $\zeta_R(-2k)=0$ while $E$ is regular at $-k$, so $\zeta_\tau(-k)=0$; equivalently by (I.2). This proves (A.2). $\square$

### 3.2 Determinant and fractional determinant

Differentiate (1.5) at $w=0$, using $Z_\tau(0)=-1$ and (I.2):
\[
  \zeta_\tau'(0)
   =\bigl[-\log(4\pi^2)+2\log A\bigr]Z_\tau(0)+Z_\tau'(0)
   =\log(4\pi^2)-2\log A-\log\bigl(4\pi^2|\eta(\tau)|^4\bigr)
   =-\log\bigl(A^2|\eta(\tau)|^4\bigr).
\]
Therefore, by the standard zeta-regularized determinant definition
$\det_\zeta(-\Delta)=\exp(-\zeta_\tau'(0))$,
\[
   \det\nolimits_\zeta(-\Delta)=A^2|\eta(\tau)|^4 .
\]
For $L_s=(-\Delta)^{s/2}$ ($s>0$), its eigenvalues are $\lambda_{m,n}^{s/2}$, so its spectral zeta is
\[
   \zeta_{L_s}(w)=\sum\lambda_{m,n}^{-sw/2}=\zeta_\tau(sw/2).
\]
Since $\zeta_\tau$ is regular at $0$, so is $\zeta_{L_s}$, and
\[
   \zeta_{L_s}'(0)=\frac s2\,\zeta_\tau'(0),\qquad
   \det\nolimits_\zeta(L_s)=e^{-(s/2)\zeta_\tau'(0)}
      =\bigl(A^2|\eta(\tau)|^4\bigr)^{s/2}.
\]
This proves (A.3), (A.4). $\square$

### 3.3 Modular transformation laws

Let $\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$ and $\alpha:=c\tau+d$.
The map $z\mapsto\alpha z$ sends $\Lambda_{\gamma\tau}$ onto $\Lambda_\tau$: indeed $\alpha\gamma\tau=a\tau+b$ and $\alpha\cdot1=c\tau+d$, and $\{a\tau+b,c\tau+d\}$ is a $\mathbb Z$-basis of $\Lambda_\tau$ because $ad-bc=1$. If $z\in E_{\gamma\tau}$, write $z'= \alpha z$; differentiation gives
$\Delta_{z}=|\alpha|^2\Delta_{z'}$, so the eigenvalues and eigenfunctions satisfy
$e_{m,n}^{(\gamma\tau)}=$ composition; in particular the multiset of eigenvalues transforms as
$\lambda(\gamma\tau)=\lambda(\tau)\,|c\tau+d|^2$ (up to a unimodular relabelling). Equivalently, directly from (1.1) and the identity
$A_{\gamma\tau}=A/|\alpha|^2$, $\ |m'\gamma\tau-n'\,|/A_{\gamma\tau}$ is transformed into $|m\tau-n|/A$ up to an $\mathrm{SL}_2(\mathbb Z)$ change of labels. Hence
\[
   \zeta_{\gamma\tau}(w)=|\alpha|^{-2w}\zeta_\tau(w).
\]
Then
\[
   \det\nolimits_\zeta(L_s|_{\gamma\tau})
     =\bigl(A_{\gamma\tau}^2|\eta(\gamma\tau)|^4\bigr)^{s/2}
     =\bigl(A^2|\alpha|^{-4}\cdot|\alpha|^2|\eta(\tau)|^4\bigr)^{s/2}
     =|\alpha|^{-s}\bigl(A^2|\eta(\tau)|^4\bigr)^{s/2}.
\]
This proves (A.5). $\square$

### 3.4 CM evaluations

At $\tau=i$: $A=1$, and (2.2) gives
$A^2|\eta(i)|^4=\Gamma(\frac14)^4/(16\pi^3)$.
At $\tau=\rho=e^{2\pi i/3}$: $A=\operatorname{Im}\rho=\sqrt3/2$, so $A^2=3/4$, and (2.2) gives
\[
  |\eta(\rho)|^4=\frac{3^{1/2}\Gamma(\frac13)^6}{16\pi^4},
  \qquad
  A^2|\eta(\rho)|^4=\frac{3^{3/2}\Gamma(\frac13)^6}{64\pi^4}.
\]
Substitution in (A.4) gives (A.6). $\square$

---

## 4. Proof of Theorem B: fractional Green kernel and shifted Epstein zeta

### 4.1 The shifted Epstein zeta $K_w$

For $z\in\mathbb C\setminus\Lambda_\tau$ and $w\in\mathbb C$ away from the poles of the gamma functions below, define the analytic continuation of
\[
   K_w(z;\tau):=\sum_{\omega\in\Lambda_\tau}|z+\omega|^{-2w}
\]
by the Ewald/theta splitting derived from
\[
   |z+\omega|^{-2w}=\frac{\pi^w}{\Gamma(w)}
      \int_0^\infty t^{w-1}e^{-\pi t|z+\omega|^2}\,dt .
\tag{4.1}
\]
Let $\Theta(z,t)=\sum_{\omega\in\Lambda_\tau}e^{-\pi t|z+\omega|^2}$. Poisson summation on the lattice $\Lambda_\tau$ of covolume $A$ (dual lattice $\Lambda_\tau^*=\{k_{m,n}\}_{m,n}$, $|k_{m,n}|=|m\tau-n|/A$) gives
\[
   \Theta(z,t)=\frac1{At}\sum_{(m,n)\in\mathbb Z^2}
       e^{-\pi |k_{m,n}|^2/t}\,e^{2\pi i\operatorname{Re}(k_{m,n}\bar z)}.
\tag{4.2}
\]
Splitting the $t$-integral at $1$ and inserting (4.2) on $(0,1)$ yields, for all $w$ away from the pole set,
\[
   K_w(z;\tau)=\frac{\pi^w}{\Gamma(w)}
   \left\{
     \frac1A\sum_{(m,n)\in\mathbb Z^2}
       e^{2\pi i\operatorname{Re}(k_{m,n}\bar z)}
       \int_0^1 t^{w-2}e^{-\pi |k_{m,n}|^2/t}\,dt
     +\sum_{\omega\in\Lambda_\tau}
       \int_1^\infty t^{w-1}e^{-\pi t|z+\omega|^2}\,dt
   \right\}.
\tag{4.3}
\]
The $k=0$ term of the first sum is interpreted by analytic continuation as $1/(A(w-1))$; for $k\ne0$ and $\omega$ arbitrary the integrals are incomplete gamma functions:
\[
   \int_0^1 t^{w-2}e^{-c/t}\,dt=c^{w-1}\Gamma(1-w,c),\qquad
   \int_1^\infty t^{w-1}e^{-ct}\,dt=c^{-w}\Gamma(w,c).
\tag{4.4}
\]
Thus (4.3) is an absolutely convergent Ewald representation for $K_w(z;\tau)$ for every $z\notin\Lambda_\tau$ and every $w$ away from the poles; its terms decay like Gaussians in the lattice variables. This is the representation used in `verify.py`.

### 4.2 Fourier expansion and the value at the origin

Periodization of the homogeneous distribution $|z|^{-2w}$ on $\mathbb R^2$ (whose Fourier transform is given by (2.3) with $\lambda=-2w$, $k=0$) gives the distributional Fourier series
\[
   K_w(z;\tau)=\frac1A\sum_{k\in\Lambda_\tau^*\setminus\{0\}}
      \widehat{|z|^{-2w}}(k)\,e^{2\pi i\operatorname{Re}(k\bar z)}
      +(\text{zero mode}),
\]
with
\[
   \widehat{|z|^{-2w}}(k)
     =\pi^{2w-1}\frac{\Gamma(1-w)}{\Gamma(w)}|k|^{2w-2}.
\tag{4.5}
\]
The zero mode is zero. Indeed, the average of $K_w$ over a fundamental domain, computed from (4.3), is
\[
  \frac1A\int_{E_\tau}K_w(z)\,dA(z)
  =\frac{\pi^w}{\Gamma(w)}
    \left\{\frac1{A(w-1)}+\frac1A\int_1^\infty t^{w-2}\,dt\right\}=0
\tag{4.6}
\]
for $0<\Re w<1$ (hence by analytic continuation for all $w$). Here we used that the average of the Poisson sum picks $k=0$, and that the normalized average of $\sum_\omega e^{-\pi t|z+\omega|^2}$ over $E_\tau$ is
$\frac1A\int_{E_\tau}\sum_\omega e^{-\pi t|z+\omega|^2}\,dA(z)=\frac1A\int_{\mathbb R^2}e^{-\pi t|z|^2}\,dA(z)=\frac1{At}$
(using the Jacobian $dA(z)=A\,dx\,dy$ in the coordinates $z=x+\tau y$). The last integral equals $-1/(w-1)$ for $\Re w<1$, giving zero.

The constant term at the source is obtained from (4.3): in the second (real-space) sum, the term $\omega=0$ is
\[
  \frac{\pi^w}{\Gamma(w)}\,(\pi|z|^2)^{-w}\Gamma(w,\pi|z|^2)
   =|z|^{-2w}\frac{\Gamma(w,\pi|z|^2)}{\Gamma(w)}
   =|z|^{-2w}-\frac{\pi^w}{w\Gamma(w)}+O(|z|^2),
\]
while all other terms in both sums are analytic in $z$ near $0$, and the terms with $\omega\ne0$ sum at $z=0$ to the analytic continuation of $\sum_{\omega\ne0}|\omega|^{-2w}=Z_\tau(w)$. Therefore
\[
   K_w(z;\tau)=|z|^{-2w}+Z_\tau(w)+O(|z|^2),\qquad z\to0.
\tag{4.7}
\]
This proves in particular the value of the regularized constant; comparing with the Ewald representation at $z=0$ also gives a practical evaluation of $Z_\tau(w)$ for all $w$.

### 4.3 Proof of the identity (B.3)–(B.4)

Let $0<s<2$ and $w=1-s/2$. Consider the zero-mean Green distribution $G_{\tau,s}$ defined by (B.2). Its Fourier coefficients are obtained from
$L_s G_{\tau,s}=\delta_0-1/A$: for $(m,n)\ne(0,0)$ and test function $e_{m,n}$,
\[
   \lambda_{m,n}^{s/2}\,\widehat{G_{\tau,s}}(m,n)
     =\frac1A,
\qquad\text{so}\qquad
   G_{\tau,s}(z)=\frac1A\sum_{(m,n)\ne(0,0)}
      \frac{e^{2\pi i(mx+ny)}}{\lambda_{m,n}^{s/2}},
\]
which is (B.4) (the series converges as a distribution; for $s>2$ it converges absolutely, and for all $0<s<2$ it is the boundary value of an analytic family).

Now compare Fourier coefficients with (4.5). For $k=k_{m,n}\ne0$,
\[
   |k_{m,n}|^{2w-2}=|k_{m,n}|^{-s}
      =(2\pi)^s\lambda_{m,n}^{-s/2}
\]
by (1.1). Therefore the coefficient of $e_{m,n}$ in $K_w$ is
\[
   \frac1A\,\pi^{2w-1}\frac{\Gamma(1-w)}{\Gamma(w)}\,|k_{m,n}|^{-s}
   =\frac1A\,\pi^{1-s}\frac{\Gamma(s/2)}{\Gamma(1-s/2)}
      (2\pi)^s\lambda_{m,n}^{-s/2}
   =\frac{2^s\pi\,\Gamma(s/2)}{\Gamma(1-s/2)}\,
      \bigl(\text{coefficient in }G_{\tau,s}\bigr).
\]
Both distributions have zero zero-mode (for $G_{\tau,s}$ by the zero-mean normalization; for $K_w$ by (4.6)). Hence
\[
   K_w(z;\tau)=\frac{2^s\pi\,\Gamma(s/2)}{\Gamma(1-s/2)}\,G_{\tau,s}(z),
\]
which is equivalent to (B.3). This proves the identity. $\square$

### 4.4 Regular part and modular law

Combining (4.7) with (B.3) gives (B.5) and (B.7):
\[
   G_{\tau,s}(z)=c_s\Bigl(|z|^{s-2}+Z_\tau(1-s/2)+O(|z|^2)\Bigr),
   \qquad c_s=\frac{\Gamma(1-s/2)}{2^s\pi\Gamma(s/2)}.
\]
For modularity, let $\gamma=\begin{pmatrix}a&b\\ c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z)$ and $\alpha=c\tau+d$. Since
$\alpha\Lambda_{\gamma\tau}=\Lambda_\tau$, for $z\notin\Lambda_{\gamma\tau}$,
\[
   |z+\omega'|^{-2w}=\left|\alpha z+\alpha\omega'\right|^{-2w}|\alpha|^{2w},
\]
and $\alpha z+\alpha\omega'$ runs over $\Lambda_\tau$ as $\omega'$ runs over $\Lambda_{\gamma\tau}$. Hence
\[
   K_w(z;\gamma\tau)=|\alpha|^{2w}K_w(\alpha z;\tau).
\]
Using $G_{\tau,s}=c_sK_w$ (and $2w=2-s$) gives (B.8):
\[
   G_{\gamma\tau,s}(z)=|\alpha|^{2-s}G_{\tau,s}(\alpha z),
   \qquad
   R_s(\gamma\tau)=|\alpha|^{2-s}R_s(\tau).
\]
Notice also that (B.5) and (B.8) are consistent with the singular coefficient $c_s$ being universal and with $|z|^{s-2}$ scaling as $|\alpha|^{s-2}|\alpha z|^{s-2}$. $\square$

### 4.5 The limit $s\to2$

Let $w=1-s/2\to0^+$. Near $w=0$, write
$|z|^{-2w}=1-2w\log|z|+O(w^2)$ and use (4.7):
\[
   K_w(z;\tau)=w\bigl(-2\log|z|+Z_\tau'(0)\bigr)+O(w^2)
\]
because $1+Z_\tau(0)=1-1=0$. Also
\[
   c_s=\frac{\Gamma(w)}{2^{2-2w}\pi\Gamma(1-w)}
       =\frac1{4\pi w}\bigl(1+O(w)\bigr),
\]
so for fixed $z\notin\Lambda_\tau$,
\[
   \lim_{s\to2}G_{\tau,s}(z)
     =\lim_{w\to0}\frac1{4\pi w}\cdot w\bigl(-2\log|z|+Z_\tau'(0)\bigr)
     =-\frac1{2\pi}\log|z|+\frac{Z_\tau'(0)}{4\pi}.
\]
By (I.2), $Z_\tau'(0)/(4\pi)=-\frac1{4\pi}\log(4\pi^2|\eta(\tau)|^4)$, giving (B.9). The statement about the pole of $R_s$ follows from $Z_\tau(w)=-1+wZ_\tau'(0)+O(w^2)$ and $c_s\sim 1/(4\pi w)$:
\[
   R_s(\tau)=c_sZ_\tau(w)=-\frac1{4\pi w}+O(1)
     =\frac1{2\pi(s-2)}+O(1),
\]
i.e. residue $1/(2\pi)$ at $s=2$. $\square$

### 4.6 CM specializations

For $\tau=i$, $|\omega|^2=m^2+n^2$, so by (2.5)
$Z_i(w)=4\zeta_R(w)\beta(w)$.
For $\tau=\rho=e^{2\pi i/3}$,
\[
   |m+n\rho|^2=|m-\tfrac12 n+i\tfrac{\sqrt3}{2}n|^2=m^2-mn+n^2,
\]
so by (2.5) $Z_\rho(w)=6\zeta_R(w)L(w,\chi_{-3})$.
Inserting these into (B.7) gives (B.10)–(B.11). $\square$

---

## 5. Proof of Theorem C: the meromorphic no-go theorem

### 5.1 The Euclidean model operator on $z^{-m}$

We first compute the action of $L_s=(-\Delta)^{s/2}$ on the homogeneous holomorphic monomial $z^{-m}=r^{-m}e^{-im\theta}$ in $\mathbb R^2$.

**Lemma 5.1.** In the distributional sense, for all $s>0$ with $s\notin 2\mathbb Z_{\ge1}$ and all integers $m\ge1$,
\[
   (-\Delta)^{s/2}\bigl(z^{-m}\bigr)
      =C_m(s)\,z^{-m}|z|^{-s},
   \qquad
   C_m(s)=\frac{2^s\Gamma(m+s/2)}{\Gamma(m)\Gamma(1-s/2)}\ne0.
\tag{5.1}
\]
For $s=2k\in2\mathbb Z_{>0}$, the homogeneous part vanishes, $C_m(2k)=0$ (the distribution is supported at $0$, see §5.3).

**Proof.** With the Fourier convention of (I.4), the symbol of $-\Delta$ is $(2\pi|\xi|)^2$, so the symbol of $(-\Delta)^{s/2}$ is $(2\pi|\xi|)^s$. Write $f_{\lambda,k}(r,\theta)=r^\lambda e^{ik\theta}$. Formula (2.3) reads
\[
   \widehat{f_{\lambda,k}}(\rho,\varphi)
     =A(\lambda,k)\,\rho^{-\lambda-2}e^{-ik\varphi},\qquad
   A(\lambda,k)=\pi^{-\lambda-1}(-i)^{-k}
      \frac{\Gamma\bigl(\frac{\lambda-k+2}{2}\bigr)}
           {\Gamma\bigl(\frac{-\lambda-k}{2}\bigr)}.
\]
Multiplying by $(2\pi\rho)^s$ and applying the inverse Fourier transform, using again (2.3) with $\lambda$ replaced by $\lambda-s$ (so that $-\lambda' -2=-\lambda-2+s$), gives
\[
   (-\Delta)^{s/2}f_{\lambda,k}
   =2^s\pi^s\,\frac{A(\lambda,k)}{A(\lambda-s,k)}\,
      r^{\lambda-s}e^{ik\theta}.
\]
Explicitly,
\[
   2^s\pi^s\,\frac{A(\lambda,k)}{A(\lambda-s,k)}
   =2^s\,\frac{\Gamma\bigl(\frac{\lambda-k+2}{2}\bigr)
                  \Gamma\bigl(\frac{s-\lambda-k}{2}\bigr)}
              {\Gamma\bigl(\frac{\lambda-s-k+2}{2}\bigr)
               \Gamma\bigl(\frac{-\lambda-k}{2}\bigr)}.
\tag{5.2}
\]
Set $\lambda=k=-m$. Then
\[
   \frac{\lambda-k+2}{2}=1,\quad
   \frac{s-\lambda-k}{2}=m+\frac s2,\quad
   \frac{\lambda-s-k+2}{2}=1-\frac s2,\quad
   \frac{-\lambda-k}{2}=m,
\]
and (5.2) gives (5.1). The coefficient $C_m(s)$ is finite and nonzero because $\Gamma(m+s/2)>0$ for $s>0$, $\Gamma(m)>0$, and $1/\Gamma(1-s/2)$ has zeros at $s=2,4,\dots$ and no other zeros; at $0<s<2$ it is plainly positive. For $s=2k$ we have $\Gamma(1-k)^{-1}=0$, so $C_m(2k)=0$; this reflects the fact that the homogeneous term is absent and the actual distribution $(-\Delta)^k z^{-m}$ is a derivative of the delta function at $0$ (consistent with $\partial_{\bar z}(1/z)=\pi\delta$). This proves the lemma. $\square$

**Remark 5.2 (non-holomorphy).** For $s>0$ and $z\ne0$,
\[
   \partial_{\bar z}\Bigl(z^{-m}|z|^{-s}\Bigr)
   =\partial_{\bar z}\Bigl(z^{-m}(z\bar z)^{-s/2}\Bigr)
   =-\frac{s}{2}\,z^{-m+1}|z|^{-s-2}\ne0.
\tag{5.3}
\]
Thus $z^{-m}|z|^{-s}$ is not holomorphic on any punctured neighbourhood of $0$; and if $s\notin2\mathbb Z$ it is not real-analytic at $0$ either. In polar coordinates it is $r^{-m-s}e^{-im\theta}$: the radial exponent $m+s$ differs from the angular exponent $m$, which is impossible for a holomorphic Laurent monomial $z^{-N}=r^{-N}e^{-iN\theta}$.

### 5.2 Localization on the torus

Let $f\in\mathcal M(E_\tau)$ and let $p$ be a pole of order $m$ with Laurent expansion
\[
   f(z)=c_{-m}(z-p)^{-m}+\cdots+c_{-1}(z-p)^{-1}+h(z),
   \qquad h\ \text{holomorphic near }p,\ c_{-m}\ne0.
\]
We work in the global flat coordinate $z$ (the torus is flat, and a small disk around $p$ is identified with an open set in $\mathbb C$ by translation). Choose a smooth cutoff $\chi$ equal to $1$ in a neighbourhood of $p$ and supported in a small disk meeting no other pole. Then $f_0:=(1-\chi)f$ is smooth near $p$ (because $1-\chi=0$ near $p$), and $f_1:=\chi f$ is supported near $p$ and smooth away from $p$. By the pseudolocal property (I.6), $L_s f_0$ is smooth near $p$. Also $L_s f_1$ near $p$ is unchanged, modulo a smooth function, if we replace $\chi f$ by $\chi$ times its principal part
\[
   P(z)=\sum_{j=1}^{m}c_{-j}(z-p)^{-j};
\]
indeed the difference $\chi(f-P)$ vanishes identically near $p$, so its image under the pseudolocal operator $L_s$ is smooth near $p$. Finally, replacing $\chi$ by $1$ in $L_s(\chi P)$ changes the result by a term smooth near $p$ because $(1-\chi)P$ vanishes near $p$; the same applies to each principal part. Consequently, near $p$ modulo $C^\infty$,
\[
   L_s f \equiv L_s^{\mathrm{loc}} P
     =\sum_{j=1}^{m}c_{-j}(-\Delta)^{s/2}(z-p)^{-j}.
\tag{5.4}
\]
Strictly speaking, for $0<s<2$ this localization may also be checked directly from the Riesz representation (I.5): the torus kernel $K_s^{(\tau)}(u)$ equals $|u|^{-2-s}$ plus a smooth function near $u=0$, and the contributions from $w$ away from $p$ are smooth in $z$ near $p$. Both arguments are standard consequences of (I.6); we use (I.5) and (I.6).

### 5.3 Proof of Theorem C

**Case 1: $0<s<2$.** Applying Lemma 5.1 to each term of (5.4),
\[
   L_s f(z)=\sum_{j=1}^{m}c_{-j}C_j(s)(z-p)^{-j}|z-p|^{-s}
            +(\text{smooth near }p).
\]
The $j=m$ term has homogeneity $|z-p|^{-m-s}$ and coefficient $c_{-m}C_m(s)\ne0$; the remaining terms $j\le m-1$ have homogeneity at most $|z-p|^{-(m-1)-s}=o(|z-p|^{-m-s})$. Hence (C.1) holds. Since $r^{-m-s}e^{-im\theta}$ is not holomorphic on a punctured disk (Remark 5.2) and, for $s\notin2\mathbb Z$, not real-analytic at $p$, the distribution $L_s f$ cannot coincide on a punctured disk with a meromorphic function; if it did, its Laurent expansion would have an integer leading exponent and a holomorphic angular factor, which contradicts the leading term $c_{-m}C_m(s)r^{-m-s}e^{-im\theta}$ with $m+s\notin\mathbb Z$ or $m+s\ne m$. This proves (C.1) and the first part of (C.2) for $0<s<2$.

**Case 2: $s>0$, $s\notin2\mathbb Z_{\ge1}$.** The Fourier-symbol computation of Lemma 5.1 was valid initially in the strip $0<s<2$, but both sides of (5.1) extend meromorphically in $s$ as homogeneous distributions (the analytic continuation in the exponent of $r^{-m-s}e^{-im\theta}$ is entire away from the poles where the distributions acquire a delta part; see Gel'fand–Shilov (I.4)). The coefficient $C_m(s)=2^s\Gamma(m+s/2)/(\Gamma(m)\Gamma(1-s/2))$ is finite and nonzero for every $s>0$ with $s\notin2\mathbb Z$ (its only zeros in $s>0$ are at $s=2,4,\dots$), and the local pseudolocalization (5.4) is valid for every elliptic order $s$ by (I.6). Hence the singularity at $p$ is again $c_{-m}C_m(s)r^{-m-s}e^{-im\theta}$ in the sense of finite-part distributions; it is not the singularity of any meromorphic function (the radial exponent $m+s$ is nonintegral if $s\notin\mathbb Z$, and differs from the angular exponent $m$ if $s$ is an odd integer). This covers all non-even $s>0$ (for $s>2$ the homogeneous singular term is understood as a Hadamard finite-part distribution, whose restriction to a punctured neighbourhood is the function $r^{-m-s}e^{-im\theta}$ times a nonzero constant).

**Case 3: $s=2k\in2\mathbb Z_{>0}$.** Away from the poles, $f$ is holomorphic, hence harmonic, so $(-\Delta)^k f=0$ on $E_\tau\setminus\{p_j\}$ as a distribution. Near a pole $p$, write the principal part as $P_p(z)=\sum_{j=1}^{m}c_{-j}(z-p)^{-j}$ with $c_{-m}\ne0$. In $\mathbb C$ one has $\partial_{\bar z}(1/z)=\pi\delta_0$, and since $z^{-j}=(-1)^{j-1}(j-1)!^{-1}\partial_z^{j-1}(1/z)$,
\[
   \partial_{\bar z}P_p(z)
   =\pi\sum_{j=1}^{m}\frac{(-1)^{j-1}}{(j-1)!}\,c_{-j}\,
      \partial_z^{j-1}\delta_p,
\tag{5.5}
\]
a distribution of order $m-1$ at $p$ whose leading term is
$\pi(-1)^{m-1}/(m-1)!\,c_{-m}\partial_z^{m-1}\delta_p\ne0$.
Thus $-\Delta f=-4\partial_z\partial_{\bar z}f$ is a sum, over the distinct poles $p$, of nonzero distributions supported at $p$, with leading derivative order $m$ at each pole. Applying $(-\Delta)^{k-1}$, whose local Fourier multiplier is a nonzero polynomial $(4\pi^2|\xi|^2)^{k-1}$, maps the leading term at $p$ to a nonzero derivative of $\delta_p$ of order $m+2k-2$ (whose Fourier transform is a nonzero polynomial times that of $\partial_z^{m-1}\delta_p$, hence is nonzero), while terms from different poles remain supported at distinct points and cannot cancel. Therefore $L_s f=(-\Delta)^k f$ is a nonzero distribution supported on the pole set. If it were a meromorphic function, it would vanish on the dense open set $E_\tau\setminus\{\text{poles}\}$ and hence be identically zero as a distribution, a contradiction. This proves the even case.

**Constants.** If $f$ is constant, $L_s f=0$ for all $s>0$ by definition. Conversely, a nonconstant meromorphic function on the compact elliptic curve $E_\tau$ has at least one pole (I.7), so by the cases above $L_s f$ is not meromorphic. Therefore (C.2) holds. $\square$

### 5.4 Corollary: no meromorphic or algebraic fractional Green kernel

For $0<s<2$, by (B.5) the fractional Green kernel satisfies
\[
   G_{\tau,s}(z)=c_sr^{s-2}+R_s(\tau)+O(r^2),\qquad z=re^{i\theta},
\]
with $c_s\ne0$ and radial exponent $s-2\notin\mathbb Z$ if $s\notin\mathbb Z$; if $s=1$ the exponent is $-1$ but the angular factor is constant ($e^{i0\theta}$), which cannot match a holomorphic Laurent monomial $e^{-iN\theta}r^{-N}$ with $N>0$. Since an algebraic function over $\mathbb C(E_\tau)$ is locally a Puiseux series in $z$ (I.7), whose leading term has equal radial and angular modulus and a nonzero angular integer $N$, $G_{\tau,s}$ is not algebraic. It also is not meromorphic. Only in the limit $s\to2$ does the singularity become the logarithmic singularity of the Green function (B.9), whose exponential is the absolute value of a theta section. This proves Theorem C.5. $\square$

---

## 6. Deterministic numerical verification

`verify.py` (mpmath at fixed decimal precision; sympy for exact algebra) performs deterministic checks of:
1. the eigenvalue normalization and the defining lattice sums;
2. the Ewald/theta representation of $K_w$ and $Z_\tau$ against direct lattice sums;
3. the Kronecker limit, $\zeta_\tau(0)=-1$, $\zeta_\tau'(0)$ and determinants for generic $\tau$, $\tau=i$, $\tau=\rho$;
4. the fractional Green identity $K_w=C_sG_{\tau,s}$ in $(0,2)$ (independent heat-kernel evaluation) and at a noninteger $s>2$ (absolutely convergent spectral sum);
5. the regular part (B.5), the modular laws (B.8), the limit $s\to2$ (B.9), and the residue $1/(2\pi)$ of $R_s$;
6. the CM Dirichlet-series formulas (B.10), the eta values (2.2), and the fractional determinants (A.6);
7. the local coefficients $C_m(s)$ of (C.1), their positivity/nonvanishing in $0<s<2$, $C_m(0)=1$, $C_m(2)=0$, the identity (5.3) showing non-holomorphy, and the algebraic/symbolic simplifications for sample $m,s$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 7. Scope, limitations, and open directions

* All identities in Theorems A–C are unconditional under the stated hypotheses. The only imported inputs are the classical facts (I.1)–(I.8) explicitly listed in §2 and `sources.md`.
* The fractional determinant formula (A.4) is an immediate consequence of the classical Kronecker determinant (I.2); its novelty relative to the archive lies in the elliptic-curve formulation and the CM evaluations, and we do not claim novelty for the classical $s=2$ determinant itself.
* The genuinely new analytic-algebraic inputs proved here are: the exact shifted-Epstein representation (B.3)–(B.5), its modular law and regular part, and the local singularity formula (C.1) with the resulting no-go theorem.
* Open questions: (i) a closed algebraic/transcendental evaluation of $R_s(i)$ or $R_s(\rho)$ for nonintegral $s$ would require arithmetic information on central Dirichlet $L$-values $L(1-s/2,\chi)$ (not presently known); (ii) the analogous fractional Green kernels on twisted flat line bundles $L_\chi$ (torsion points of $\operatorname{Pic}^0(E_\tau)[N]$) and their theta-characteristic determinants; (iii) fractional Dirichlet-to-Neumann operators on elliptic curves with boundary; (iv) a $p$-adic or positive-characteristic analogue of the no-go Theorem C.
