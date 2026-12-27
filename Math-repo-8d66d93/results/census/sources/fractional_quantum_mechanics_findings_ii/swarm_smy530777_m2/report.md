# Finite-cycle local-current no-go and the exact aliasing threshold for spectral fractional Schrödinger dynamics

## Result

Let \(C_N\) be the cycle on \(N\ge 3\) vertices, with sites \(\mathbb Z_N\) and discrete Laplacian \(L_N\). Let
\[
0<\alpha<2,\qquad
L_N^{(\alpha)}:=L_N^{\alpha/2},
\]
so that the Fourier mode \(e_j(n)=e^{\,2\pi i jn/N}\) is an eigenfunction of \(L_N^{(\alpha)}\) with eigenvalue
\[
E_{\alpha,j}:=\bigl(2-2\cos\theta_j\bigr)^{\alpha/2}
=\bigl|2\sin(\theta_j/2)\bigr|^{\alpha},
\qquad \theta_j=\frac{2\pi j}{N},\qquad j\in\mathbb Z_N.
\]
Consider the Schrödinger equation \(i\dot\psi=L_N^{(\alpha)}\psi\) on \(\mathbb C^N\), and a translation-invariant, real, quadratic bond current of radius \(R\ge0\):
\[
J_{n+1/2}(\psi)=\sum_{r,s\in I_R}c_{r,s}\,\overline{\psi_{n+r}}\,\psi_{n+s},
\qquad I_R:=\{-R,-R+1,\ldots,R+1\}.
\]
Thus both sites entering the bond \((n,n+1)\) lie within distance \(R+\tfrac12\) of the bond midpoint. We consider \(0\le R\le\lfloor (N-2)/2\rfloor\), so that \(I_R\) has \(2R+2\le N\) distinct residues modulo \(N\); this range contains the sharp threshold. The main result is:

> **Threshold theorem.** For every \(0<\alpha<2\) and every \(N\ge3\), the minimal radius of a real range-\(R\) bond current satisfying the source-free continuity equation
> \[
> \partial_t|\psi_n|^2+J_{n+1/2}(\psi)-J_{n-1/2}(\psi)=0
> \]
> for every solution and every \(n\in\mathbb Z_N\) is
> \[
> R_*(\alpha,N):=\left\lfloor\frac{N-2}{2}\right\rfloor .
> \]
> More precisely, such a current exists at \(R=R_*\), and none exists for any \(0\le R<R_*\). Hence no genuine fractional spectral dynamics on a finite cycle admits a local source-free probability current of radius smaller than the exact full-grid threshold \(\lfloor (N-2)/2\rfloor\).

For \(\alpha=2\), \(L_N^{(2)}=L_N\), and the threshold drops to \(R=0\): the standard nearest-neighbour current
\[
J_{n+1/2}=2\,\operatorname{Im}\bigl(\overline{\psi_n}\psi_{n+1}\bigr)
\]
works for every \(N\). Thus the fractional range \(0<\alpha<2\) is separated sharply from the local case \(\alpha=2\).

The proof gives a more general exact structural criterion: for arbitrary real circulant eigenvalues \(E_j\) and \(R\le\lfloor (N-2)/2\rfloor\), such a current exists if and only if the discrete Fourier support of the symbol belongs to \(\{-R-1,\ldots,R+1\}\) modulo \(N\) (Theorem 3.1 below). The special value of the threshold comes from a strict sign theorem for the aliased Fourier coefficients of the spectral fractional symbol (Lemma 4.1).

---

## 1. Notation and discrete Fourier transform

Let \(\theta_j=2\pi j/N\), \(j\in\mathbb Z_N\), and let \(\mathbb G_N=\{\theta_j:j\in\mathbb Z_N\}\). For a function \(F_j=E(\theta_j)\) on \(\mathbb G_N\), write
\[
\widehat E_m:=\frac1N\sum_{j=0}^{N-1}E_j\,e^{-im\theta_j},
\qquad m\in\mathbb Z_N,
\]
so that
\[
E_j=\sum_{m\in\mathbb Z_N}\widehat E_m\,e^{im\theta_j},
\qquad
\widehat E_{-m}=\overline{\widehat E_m}\quad(E_j\in\mathbb R).
\]
Similarly, every function on \(\mathbb G_N^2\) has the unique expansion
\[
F(\theta_j,\theta_k)
=\sum_{r,s\in\mathbb Z_N}\widehat F_{r,s}\,e^{-ir\theta_j}e^{is\theta_k},
\]
with
\[
\widehat F_{r,s}
=\frac1{N^2}\sum_{j,k=0}^{N-1}F(\theta_j,\theta_k)\,e^{ir\theta_j}e^{-is\theta_k}.
\]
All subscripts of Fourier coefficients are read modulo \(N\).

A **circulant self-adjoint Hamiltonian** is a linear map \(H\) diagonal in the Fourier basis \(e_j\): \(H e_j=E(\theta_j)e_j\) with \(E(\theta_j)\in\mathbb R\). We write \(E_j:=E(\theta_j)\).

---

## 2. The continuity kernel lemma

For \(R\ge0\), let \(I_R=\{-R,\ldots,R+1\}\). Assume throughout that the elements of \(I_R\) are distinct modulo \(N\); this holds for \(0\le R\le\lfloor (N-2)/2\rfloor\), where \(|I_R|=2R+2\le N\). Define
\[
J_{n+1/2}(\psi)=\sum_{r,s\in I_R}c_{r,s}\,\overline{\psi_{n+r}}\,\psi_{n+s}
\]
and
\[
K(\theta,\phi):=\sum_{r,s\in I_R}c_{r,s}\,e^{-ir\theta}e^{is\phi}.
\tag{2.1}
\]

### Lemma 2.1 (reality and two-mode kernel equation)

1. \(J_{n+1/2}(\psi)\in\mathbb R\) for every \(\psi\in\mathbb C^N\) if and only if
   \[
   c_{r,s}=\overline{c_{s,r}}\qquad(r,s\in I_R).
   \tag{2.2}
   \]
2. The continuity equation holds for every solution of \(i\dot\psi=H\psi\) and every \(n\in\mathbb Z_N\) if and only if
   \[
   \bigl(1-e^{-i(\phi-\theta)}\bigr)K(\theta,\phi)
   =i\bigl(E(\phi)-E(\theta)\bigr)
   \qquad\text{for all }\theta,\phi\in\mathbb G_N.
   \tag{2.3}
   \]

#### Proof

1. Conjugating \(J_{n+1/2}\) gives
   \[
   \overline{J_{n+1/2}}
   =\sum_{r,s}c_{r,s}\,\overline{\psi_{n+s}}\,\psi_{n+r}
   =\sum_{r,s}\overline{c_{s,r}}\,\overline{\psi_{n+r}}\,\psi_{n+s}.
   \]
   Since the products \(\overline{\psi_a}\psi_b\) are linearly independent quadratic forms, \(J_{n+1/2}=\overline{J_{n+1/2}}\) for all \(\psi\) is equivalent to (2.2).

2. Let \(\psi_n=a e^{in\theta}+\varepsilon b e^{in\phi}\), where \(\theta=\theta_j\), \(\phi=\theta_k\), \(\delta=\phi-\theta\), and \(z=\overline a b\). At \(t=0\),
   \[
   \partial_t|\psi_n|^2
   =2\operatorname{Im}\bigl(\overline{\psi_n}(H\psi)_n\bigr)
   =2\varepsilon(E(\phi)-E(\theta))\operatorname{Im}\bigl(ze^{in\delta}\bigr)
   +O(\varepsilon^2).
   \]
   For the current, the order-\(\varepsilon\) term is
   \[
   J_{n+1/2}(\psi)
   =\varepsilon\,2\operatorname{Re}\bigl(ze^{in\delta}K(\theta,\phi)\bigr)
   +O(\varepsilon^2),
   \]
   where reality (2.2) was used. Replacing \(n\) by \(n-1\),
   \[
   J_{n+1/2}-J_{n-1/2}
   =2\varepsilon\operatorname{Re}\bigl(ze^{in\delta}(1-e^{-i\delta})K(\theta,\phi)\bigr)
   +O(\varepsilon^2).
   \]
   The continuity equation at order \(\varepsilon\) must hold for every \(z\in\mathbb C\). Writing \(\operatorname{Im}w=(w-\overline w)/(2i)\) and comparing the coefficients of \(z e^{in\delta}\) and its conjugate gives
   \[
   (1-e^{-i\delta})K(\theta,\phi)=i(E(\phi)-E(\theta)).
   \]
   This is necessary. Conversely, if (2.3) holds for all \(\theta,\phi\in\mathbb G_N\), then the order-\(\varepsilon\) continuity identity holds for every superposition of two Fourier modes. Since both the density derivative and the current divergence are Hermitian quadratic forms in the Fourier coefficients, vanishing on all two-mode superpositions implies vanishing identically on all states and at all times (the time-dependent Fourier phases are absorbed into arbitrary \(a,b\)). ∎

---

## 3. Exact structural criterion

Set
\[
J_R:=\{-R-1,-R,\ldots,R+1\}\subset\mathbb Z,
\]
viewed modulo \(N\) in sums.

### Theorem 3.1 (local current iff symbol has no aliased modes outside \(J_R\))

Let \(N\ge3\), \(0\le R\le\lfloor (N-2)/2\rfloor\), and let \(E_j\in\mathbb R\) be arbitrary spectral values on \(\mathbb G_N\). There exists a real translation-invariant quadratic bond current of radius \(R\) satisfying the source-free continuity equation for all solutions of \(i\dot\psi=H\psi\) if and only if
\[
\widehat E_m=0\qquad\text{for every residue class }m\pmod N
\text{ not represented by an integer in }J_R.
\tag{3.1}
\]

#### Proof

By Lemma 2.1 we must solve (2.3). Define
\[
D(\theta,\phi):=\bigl(1-e^{i\theta}e^{-i\phi}\bigr)K(\theta,\phi).
\tag{3.2}
\]
Since \(K\) has coefficients \(c_{r,s}\) supported in \(I_R\times I_R\), the expansion
\[
D(\theta,\phi)=\sum_{r,s}\widehat D_{r,s}e^{-ir\theta}e^{is\phi}
\]
has
\[
\widehat D_{r,s}=c_{r,s}-c_{r+1,s+1}
\tag{3.3}
\]
(where \(c_{r,s}=0\) outside \(I_R\)). Hence
\[
\operatorname{supp}\widehat D\subseteq J_R\times J_R\pmod N.
\tag{3.4}
\]

On the other hand, (2.3) says
\[
D(\theta_j,\theta_k)=i\bigl(E(\theta_k)-E(\theta_j)\bigr)
\qquad\text{for all }j,k\in\mathbb Z_N.
\tag{3.5}
\]
Taking the two-dimensional Fourier coefficients of (3.5) gives
\[
\widehat D_{0,m}=i\widehat E_m\quad(m\ne0),\qquad
\widehat D_{r,0}=-i\widehat E_{-r}\quad(r\ne0),\qquad
\widehat D_{0,0}=0,
\tag{3.6}
\]
and \(\widehat D_{r,s}=0\) whenever \(r\ne0\) and \(s\ne0\).

**Necessity.** If \(m\notin J_R\) and \(m\ne0\), then (3.4) gives \(\widehat D_{0,m}=0\), while (3.6) gives \(\widehat D_{0,m}=i\widehat E_m\). Thus \(\widehat E_m=0\), proving (3.1). (The case \(m=0\) never occurs outside \(J_R\), since \(0\in J_R\).)

**Sufficiency.** Assume (3.1).

*Case A: \(2R+3\le N\).* Define coefficients \(c_{r,s}\) on \(I_R\times I_R\) as follows. For \(1\le k\le R+1\),
\[
c_{r,r+k}:=i\widehat E_k,\qquad r=-k+1,-k+2,\ldots,0,
\tag{3.7}
\]
and set
\[
c_{s,r}:=\overline{c_{r,s}}
\tag{3.8}
\]
for all transposed pairs; all remaining entries in \(I_R\times I_R\) are \(0\). Since \(-R\le -k+1\le r\le0\) and \(1\le r+k=k\) up to \(k\le R+1\), the support lies in \(I_R\times I_R\). By construction \(c_{r,s}=\overline{c_{s,r}}\), so the resulting current is real.

We verify (3.6) using (3.3). For \(1\le s\le R+1\),
\[
c_{0,s}=i\widehat E_s,\qquad c_{1,s+1}=0,
\]
so \(\widehat D_{0,s}=i\widehat E_s\). For \(-R-1\le s\le-1\), \(c_{0,s}=0\) and
\[
c_{1,s+1}=-i\overline{\widehat E_{1-(s+1)}}
       =-i\overline{\widehat E_{-s}}
       =-i\widehat E_s,
\]
hence \(\widehat D_{0,s}=i\widehat E_s\). Also \(\widehat D_{0,0}=c_{0,0}-c_{1,1}=0\). The same computation with indices swapped gives
\[
\widehat D_{r,0}=-i\widehat E_{-r}\qquad(-R-1\le r\le R+1,\ r\ne0).
\]
Finally, if \(r,s\ne0\), then either \(r,s\) have the same sign, in which case \(c_{r,s}=c_{r+1,s+1}=0\), or \(r\le-1<s\), in which case both \(c_{r,s}\) and \(c_{r+1,s+1}\) equal \(i\widehat E_{s-r}\) (with value \(0\) outside the allowed range), or \(s\le-1<r\), in which case both equal \(-i\overline{\widehat E_{r-s}}\). Therefore \(\widehat D_{r,s}=0\) off the coordinate axes. If \(m\notin J_R\), then \(\widehat E_m=0\) by assumption and the corresponding coefficients vanish. Thus \(\widehat D\) satisfies (3.6) for all indices modulo \(N\), so (3.5) holds; Lemma 2.1 gives the required current.

*Case B: \(I_R\) is a complete residue system modulo \(N\) (i.e. \(2R+2=N\)).* This is the remaining possibility under \(R\le\lfloor (N-2)/2\rfloor\); it occurs only for even \(N\) and \(R=N/2-1\). Define \(F:\mathbb G_N^2\to\mathbb C\) by
\[
F(\theta,\theta):=0,\qquad
F(\theta,\phi):=\frac{i(E(\phi)-E(\theta))}{1-e^{-i(\phi-\theta)}}
\quad(\theta\ne\phi).
\tag{3.9}
\]
Then \(F(\theta,\phi)=\overline{F(\phi,\theta)}\) for all \(\theta,\phi\in\mathbb G_N\), and
\[
\bigl(1-e^{-i(\phi-\theta)}\bigr)F(\theta,\phi)=i(E(\phi)-E(\theta)).
\tag{3.10}
\]
Because \(I_R\) is a complete residue system, every function on \(\mathbb G_N^2\) has a unique expansion \(F(\theta,\phi)=\sum_{r,s\in I_R}c_{r,s}e^{-ir\theta}e^{is\phi}\). Hermitian symmetry of \(F\), after exchanging \(r,s\), yields \(c_{r,s}=\overline{c_{s,r}}\). Thus Lemma 2.1 gives the required real current.

This proves Theorem 3.1. ∎

### Remark 3.2

The estimate \(J_R\) has \(2R+3\) residues when \(2R+3\le N\). Hence a range-\(R\) real bond current can encode at most the symbol harmonics in the interval \(\{-R-1,\ldots,R+1\}\); every harmonic outside this interval is invisible to the local flux and must vanish. This is the exact finite-grid aliasing mechanism.

---

## 4. Fourier coefficients of the spectral fractional symbol

Let \(0<\alpha<2\), \(s:=\alpha/2\in(0,1)\), and
\[
e_\alpha(\theta):=\bigl|2\sin(\theta/2)\bigr|^\alpha
=\bigl(2-2\cos\theta\bigr)^s,\qquad \theta\in\mathbb R.
\tag{4.1}
\]

### Lemma 4.1 (strict aliased-coefficient negativity)

For \(0<\alpha<2\), the continuous Fourier coefficients
\[
a_k:=\frac1{2\pi}\int_{-\pi}^{\pi}e_\alpha(\theta)e^{-ik\theta}\,d\theta
\qquad(k\in\mathbb Z)
\tag{4.2}
\]
satisfy \(a_{-k}=a_k\), \(\sum_{k\in\mathbb Z}|a_k|<\infty\), and
\[
a_k=-\frac{\sin(\pi s)}{\pi}\,
\frac{\Gamma(2s+1)\,\Gamma(k-s)}{\Gamma(k+s+1)}
<0\qquad(k\ge1).
\tag{4.3}
\]
Consequently, on the \(N\)-th roots of unity \(\theta_j=2\pi j/N\),
\[
\widehat E_{\alpha,m}
:=\frac1N\sum_{j=0}^{N-1}e_\alpha(\theta_j)e^{-im\theta_j}
=\sum_{\ell\in\mathbb Z}a_{m+\ell N}
<0
\qquad(1\le m\le N-1).
\tag{4.4}
\]

#### Proof

The classical Fourier expansion of \(|2\sin(\theta/2)|^{2s}\) (obtained by expanding \((2-z-z^{-1})^s\) on \(|z|=1\), or from the standard beta integral) is
\[
e_\alpha(\theta)=\sum_{k\in\mathbb Z}
(-1)^k\frac{\Gamma(2s+1)}
{\Gamma(s-k+1)\Gamma(s+k+1)}\,e^{ik\theta}.
\tag{4.5}
\]
For \(k\ge1\), the reflection formula
\(\Gamma(s-k+1)\Gamma(k-s)=\pi/\sin\pi(s-k+1)\) and
\[
\sin\pi(s-k+1)=\sin\bigl(\pi(s+1)-\pi k\bigr)
=(-1)^{k+1}\sin(\pi s)
\]
transform (4.5) into (4.3). Since \(0<s<1\), \(\sin(\pi s)>0\), \(\Gamma(k-s)>0\), and \(\Gamma(k+s+1)>0\), so \(a_k<0\) for all \(k\ge1\). By Stirling's formula,
\(a_k=O(k^{-1-2s})=O(k^{-1-\alpha})\), hence \(\sum_k|a_k|<\infty\).

Sampling (4.5) at \(\theta_j=2\pi j/N\) and using
\[
\frac1N\sum_{j=0}^{N-1}e^{i(k-\mu)\theta_j}
=\mathbf 1_{\{k\equiv\mu\;(\mathrm{mod}\;N)\}}
\]
gives, with absolute convergence justifying interchange of sums,
\[
\widehat E_{\alpha,m}
=\sum_{\ell\in\mathbb Z}a_{m+\ell N}.
\]
For \(1\le m\le N-1\), every index \(m+\ell N\) is nonzero, so every term is strictly negative by (4.3). This proves (4.4). ∎

---

## 5. Proof of the threshold theorem

Let \(N\ge3\), \(0<\alpha<2\), and put
\[
R_*:=\left\lfloor\frac{N-2}{2}\right\rfloor.
\]
Let \(m_*:=\lfloor N/2\rfloor\).

### Non-existence for \(R<R_*\)

Suppose \(0\le R<R_*\). We show \(m_*\notin J_R\) modulo \(N\). Write first \(N=2m\) even. Then \(R_*=m-1\), so \(R\le m-2\), hence
\[
\max\bigl(J_R\cap\{0,\ldots,N-1\}\bigr)\le R+1\le m-1<m_*,
\]
while the negative residues in \(J_R\) have representatives at least
\[
N-(R+1)\ge 2m-(m-1)=m+1>m_*.
\]
Thus \(m_*\notin J_R\). If \(N=2m+1\) is odd, then \(R_*=m-1\) and \(R\le m-2\), so similarly
\[
\max J_R\le R+1\le m-1<m_*=m,
\qquad
N-(R+1)\ge 2m+1-(m-1)=m+2>m_*.
\]
Again \(m_*\notin J_R\pmod N\).

By Lemma 4.1, \(\widehat E_{\alpha,m_*}<0\), in particular \(\widehat E_{\alpha,m_*}\ne0\). Theorem 3.1 therefore forbids any real range-\(R\) bond current satisfying the source-free continuity equation. This proves the no-go for every \(R<R_*\).

### Existence at \(R=R_*\)

If \(N=2m+1\) is odd, then \(R_*=m-1\) and
\[
2R_*+3=2m+1=N.
\]
Thus \(J_{R_*}\) contains all \(N\) residues modulo \(N\), so condition (3.1) is vacuous; Case A of Theorem 3.1 supplies an explicit real bond current.

If \(N=2m\) is even, then \(R_*=m-1\) and
\[
I_{R_*}=\{-m+1,\ldots,m\}
\]
has \(2m=N\) distinct residues modulo \(N\); Case B of Theorem 3.1 supplies the required real current.

Hence \(R=R_*\) always suffices. This proves the threshold theorem. ∎

### The local endpoint \(\alpha=2\)

For \(\alpha=2\),
\[
E_{2,j}=2-2\cos\theta_j=2-e^{i\theta_j}-e^{-i\theta_j},
\]
so \(\widehat E_{2,\pm1}=-1\) and all other Fourier coefficients vanish. For \(R=0\), \(I_0=\{0,1\}\) and
\(J_0=\{-1,0,1\}\) contains the full Fourier support, so Theorem 3.1 gives a real range-\(0\) current. Explicitly, taking
\[
c_{0,1}=-i,\qquad c_{1,0}=i
\]
gives
\[
J_{n+1/2}
=-i\,\overline{\psi_n}\psi_{n+1}+i\,\overline{\psi_{n+1}}\psi_n
=2\,\operatorname{Im}\bigl(\overline{\psi_n}\psi_{n+1}\bigr),
\]
the standard nearest-neighbour current. Thus \(R_*(2,N)=0\).

### Remark 5.1 (conversion to the archived stencil convention)

The infinite-lattice theorem in the archived Part III wrote the current as
\[
J_{n+1/2}=\sum_{|r|,|s|\le R_{\rm ac}}c_{r,s}\,\overline{\psi_{n+r}}\,\psi_{n+1+s}.
\]
When the integer offsets are distinct modulo \(N\), reality forces \(c_{r,s}=0\) unless both site offsets \(r\) and \(1+s\) lie in the common interval
\[
[-R_{\rm ac},R_{\rm ac}]\cap[1-R_{\rm ac},1+R_{\rm ac}]
=\{1-R_{\rm ac},\ldots,R_{\rm ac}\}=I_{R_{\rm ac}-1}.
\]
Thus in that convention the effective bond-centred radius is \(R=R_{\rm ac}-1\). Combining this with the full-residue endpoint gives the minimal value
\[
R_{\rm ac}=\left\lfloor\frac N2\right\rfloor
\qquad(0<\alpha<2),
\]
and \(R_{\rm ac}=1\) at \(\alpha=2\). This makes the relation to the archived \(|r|,|s|\le R_{\rm ac}\) notation explicit.

### Remark 5.2 (even integer orders)

More generally, if \(\alpha=2m\) with \(m\ge1\) and \(N\ge2m+1\), then
\[
E_{2m,j}=(2-2\cos\theta_j)^m
=\sum_{k=-m}^{m}(-1)^k\binom{2m}{m+k}e^{ik\theta_j},
\]
so its Fourier support is exactly \(\{-m,\ldots,m\}\). Theorem 3.1 then gives the sharp threshold \(R_*=m-1\) (in particular \(R_*=0\) at \(\alpha=2\)). In contrast, every genuine fractional order \(0<\alpha<2\) requires the full finite-grid threshold \(\lfloor (N-2)/2\rfloor\).

### Corollary 5.3 (exact aliasing threshold for local finite-difference generators)

Let \(A_\rho\) be a real even translation-invariant finite-difference operator of stencil radius \(\rho\),
\[
(A_\rho\psi)_n=a_0\psi_n+\sum_{j=1}^{\rho}a_j(\psi_{n+j}+\psi_{n-j}),
\qquad a_j\in\mathbb R,
\]
with Fourier symbol \(P_\rho(\theta)=a_0+2\sum_{j=1}^{\rho}a_j\cos(j\theta)\). For \(0<\alpha<2\), \(A_\rho=L_N^{(\alpha)}\) on \(\mathbb C^N\) if and only if
\[
\rho\ge \rho_{\min}:=\left\lceil\frac{N-1}{2}\right\rceil
=\left\lfloor\frac N2\right\rfloor .
\]
In particular no stencil with \(\rho<\lfloor N/2\rfloor\) reproduces the spectral fractional Laplacian on all \(N\) Fourier modes; the Nyquist mode \(m_*=\lfloor N/2\rfloor\) already has \(\widehat E_{\alpha,m_*}<0\ne0\) and cannot be represented by such a stencil.

Indeed, the discrete Fourier transform of \(P_\rho\) is supported in the residues represented by \(\{-\rho,\ldots,\rho\}\). Equality \(P_\rho(\theta_j)=E_{\alpha,j}\) for all \(j\) would force all nonzero DFT coefficients of \(E_\alpha\) to lie in that set. By Lemma 4.1 every mode \(1,\ldots,N-1\) is nonzero, so \(\{-\rho,\ldots,\rho\}\) must cover all \(N\) residues, giving \(2\rho+1\ge N\) and \(\rho\ge\lfloor N/2\rfloor\). Conversely, for \(\rho=\lfloor N/2\rfloor\) the even real sequence \(E_{\alpha,j}\) is interpolated exactly on the \(N\)-cycle by a cosine polynomial of degree at most \(\lfloor N/2\rfloor\). For \(\alpha=2m\) and \(N\ge2m+1\), the smaller threshold \(\rho=m\) holds because the symbol has degree \(m\).

---

## 6. Explicit small-cycle obstruction

Take \(N=6\) and \(\alpha=1\). Then \(R_*=\lfloor 4/2\rfloor=2\), so \(R=1\) is below threshold. The spectral values are
\[
(E_{1,j})_{j=0}^{5}=(0,1,\sqrt3,2,\sqrt3,1),
\]
and the Nyquist harmonic is
\[
\widehat E_{1,3}
=\frac16\sum_{j=0}^{5}E_{1,j}(-1)^j
=\frac{-4+2\sqrt3}{6}
=\frac{\sqrt3-2}{3}<0.
\]
For \(R=1\), \(J_1=\{-2,-1,0,1,2\}\) modulo \(6\) misses the mode \(m_*=3\). Hence no real range-\(1\) bond current can satisfy the source-free continuity equation for the \(N=6,\alpha=1\) spectral fractional Schrödinger dynamics; a radius \(R=2\) current exists by the theorem. This gives an explicit mode counterexample below the sharp aliasing threshold.

---

## 7. Scope and limitations

- The theorem concerns translation-invariant quadratic currents of finite bond radius; it does not classify nonlocal current representations (the archived open point 3).
- It settles the finite-cycle local-current no-go and exact aliasing threshold for the full standard fractional range \(0<\alpha<2\), and for the integer endpoint \(\alpha=2\). The structural criterion of Theorem 3.1 holds for arbitrary real symbols and every \(\alpha>0\); the explicit sign calculation that makes the threshold fully explicit is proved above for \(0<\alpha<2\) and for even positive integers.
- Total probability \(\sum_n|\psi_n|^2\) is conserved by self-adjointness for every order; the no-go says only that this conservation cannot be represented by a finite-range local bond flux with zero source for \(0<\alpha<2\).

---

## 8. Verification

The deterministic script `verify.py` in this directory checks:

1. the negative sign formula (4.3) and sampled DFT negativity (4.4);
2. the kernel equation (2.3) and reality symmetry for explicitly constructed currents at the threshold;
3. numerical inconsistency (least-squares residual bounded away from zero) of (2.3) for every tested \(R<R_*\);
4. the exact \(N=6,\alpha=1\) obstruction above;
5. the nearest-neighbour current at \(\alpha=2\);
6. the cosine interpolation/residual tests for the local finite-difference generator threshold in Corollary 5.3.

The full saved output is `verification_output.txt`, ending with `ALL CHECKS PASSED`.
