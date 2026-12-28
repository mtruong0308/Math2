# Exact minimal nonlocal pair-flux kernel for fractional Schrödinger dynamics on a finite cycle

**Member:** m1, swarm `smy56e487` (direction `d7`).
**Target:** archived Part III open point 3 (`.ultramath/smy3ieoz7/m7/report.md`, §8 item 3), restated in the accepted report of `smy530777/m2` (volume II, §7): construct an exact nonlocal flux representation of the continuity equation for spectral fractional Schrödinger dynamics on a cycle and identify its minimal kernel.
**Status:** complete, self-contained proofs of all new statements below; deterministic numerical verification in `verify.py`, saved output in `verify_output.txt` (ends in `ALL CHECKS PASSED`). Archived inputs and classical tools are separated from the new material in `sources.md`. No literature-priority claim is made.

---

## 0. Result in one page

Let $C_N$ be the cycle on $N\ge 3$ vertices with sites $\mathbb Z_N$, discrete Laplacian $L_N=2I-S-S^{-1}$, and spectral fractional Laplacian
$$
L_N^{(\alpha)}:=L_N^{\alpha/2}\quad(0<\alpha<2),
\qquad
L_N^{(\alpha)}e_j=E_{\alpha,j}e_j,\qquad
E_{\alpha,j}=\bigl|2\sin(\pi j/N)\bigr|^{\alpha},
$$
where $e_j(n)=N^{-1/2}e^{2\pi i jn/N}$. Let $\psi(t)=e^{-itL_N^{(\alpha)}}\psi(0)$ solve the Schrödinger equation $i\dot\psi=L_N^{(\alpha)}\psi$, and put $\rho_n=|\psi_n|^2$.

A **source-free U(1)-covariant pair flux** on the complete directed graph of distinct site pairs is a family of real functions $J_{n\to m}(\psi)$, $n\ne m$, such that:

1. $J_{n\to m}$ is a homogeneous real quadratic form in the two complex variables $(\psi_n,\psi_m)$ only, and is invariant under global phase rotations $\psi\mapsto e^{i\theta}\psi$;
2. $J_{m\to n}=-J_{n\to m}$;
3. for every solution $\psi(t)$ and every $n\in\mathbb Z_N$,
   $$
   \partial_t\rho_n+\sum_{m\ne n}J_{n\to m}(\psi)=0.
   \tag{0.1}
   $$

**Main theorem (exact kernel and minimal support).** For every $0<\alpha<2$ and every $N\ge3$:

* there exists exactly one source-free U(1)-covariant pair flux on $C_N$; it is
  $$
  \boxed{\;
  J^{\alpha}_{n\to m}(\psi)
  =2\operatorname{Re}\!\Bigl(i\,\widehat E_{\alpha,m-n}\,\overline{\psi_n}\psi_m\Bigr)
  =-2\,\widehat E_{\alpha,m-n}\,\operatorname{Im}\!\bigl(\overline{\psi_n}\psi_m\bigr),
  \;}
  \tag{0.2}
  $$
  where
  $$
  \widehat E_{\alpha,r}
  :=\frac1N\sum_{j=0}^{N-1}E_{\alpha,j}e^{-2\pi i jr/N},
  \qquad r\in\mathbb Z_N;
  \tag{0.3}
  $$
* every off-diagonal coefficient is strictly negative,
  $$
  \widehat E_{\alpha,r}<0\qquad(1\le r\le N-1),
  \tag{0.4}
  $$
  so $J^\alpha_{n\to m}$ is a nonzero quadratic form for **every** unordered pair $\{n,m\}\subset\mathbb Z_N$. Thus its kernel has support equal to the complete graph: the minimal possible support among all pair fluxes satisfying (0.1) has exactly $\binom N2$ unordered pairs. There is no source-free pair flux supported on a proper subset of the site pairs.

The proof of uniqueness is elementary and in fact holds for **every** real symmetric $N\times N$ matrix $H$ (not only circulant ones): the unique pair flux is $J_{n\to m}=-2H_{nm}\operatorname{Im}(\overline{\psi_n}\psi_m)$ and its support is precisely the nonzero off-diagonal entries of $H$. Strict negativity (0.4) for the fractional cycle is the archived Fourier-coefficient lemma of `smy530777/m2`, quoted in §2.

Two immediate corollaries:

* **Even integer orders.** For $\alpha=2m$ with $m\ge1$ and $N\ge2m+1$,
  $$
  \widehat E_{2m,r}=(-1)^r\binom{2m}{m+r}\quad(|r|\le m),
  \qquad
  \widehat E_{2m,r}=0\quad(m<|r|\le N-1),
  \tag{0.5}
  $$
  so the minimal pair flux couples exactly the displacements $\pm1,\ldots,\pm m$ (in particular $\alpha=2$, $m=1$, gives the standard nearest-neighbour current $2\operatorname{Im}(\bar\psi_n\psi_{n+1})$). This is the pair-flux counterpart of the finite-range local no-go of `smy530777/m2`: the fractional case $0<\alpha<2$ requires the full complete graph, while even integer powers have finite displacement support.
* **Explicit exact coefficients.** With $s=\alpha/2\in(0,1)$,
  $$
  \widehat E_{\alpha,r}
  =\sum_{\ell\in\mathbb Z}a_{r+\ell N},
  \qquad
  a_k=-\frac{\sin(\pi s)}{\pi}\,
  \frac{\Gamma(2s+1)\Gamma(k-s)}{\Gamma(k+s+1)}
  <0\quad(k\ge1),\quad a_{-k}=a_k,
  \tag{0.6}
  $$
  where the series for $a_0$ is interpreted by continuity; this is the archived formula quoted in §2.

Section 4 gives the complete proofs, §5 the numerical verification, §6 the scope and limitations.

---

## 1. Notation and the class of pair fluxes

Let $N\ge3$ and work on $\ell^2(\mathbb Z_N;\mathbb C)\cong\mathbb C^N$ with indices read modulo $N$. For $\psi\in\mathbb C^N$ put $\rho_n=|\psi_n|^2$.

For $E=(E_0,\ldots,E_{N-1})\in\mathbb R^N$ (the spectral values of a real circulant Hamiltonian $H$), define the discrete Fourier coefficients
$$
\widehat E_r:=\frac1N\sum_{j=0}^{N-1}E_j e^{-2\pi i jr/N},
\qquad r\in\mathbb Z_N.
\tag{1.1}
$$
If $E_{N-j}=E_j$ then $\widehat E_{-r}=\widehat E_r\in\mathbb R$. Expanding $E_j=\sum_{r\in\mathbb Z_N}\widehat E_r e^{2\pi i jr/N}$ and applying the spectral calculus to the Fourier basis gives the matrix representation
$$
(H\psi)_n=\sum_{m\in\mathbb Z_N}h_{n,m}\psi_m,
\qquad h_{n,m}=\widehat E_{m-n}.
\tag{1.2}
$$
Indeed, with $\widehat\psi_j=\sum_n\psi_n e^{-2\pi i jn/N}$,
$$
(H\psi)_n=\frac1N\sum_j E_j\widehat\psi_j e^{2\pi i j n/N}
=\sum_m\Bigl(\frac1N\sum_j E_j e^{2\pi i j(n-m)/N}\Bigr)\psi_m
=\sum_m\widehat E_{m-n}\psi_m .
$$
In particular $H$ is real symmetric and circulant.

**Definition 1.1 (pair flux).** A *source-free U(1)-covariant pair flux* for $H$ is a family $\{J_{n\to m}\}_{n\ne m}$ of functions on $\mathbb C^N$ such that:

* (P1) for each ordered pair $(n,m)$, $J_{n\to m}(\psi)$ depends only on the two complex numbers $(\psi_n,\psi_m)$; it is a real-valued homogeneous quadratic form in these variables and is invariant under the simultaneous phase rotation $(\psi_n,\psi_m)\mapsto(e^{i\theta}\psi_n,e^{i\theta}\psi_m)$ for every $\theta\in\mathbb R$;
* (P2) $J_{m\to n}(\psi)=-J_{n\to m}(\psi)$ for all $\psi$ and all $n\ne m$;
* (P3) along every solution of $i\dot\psi=H\psi$ and for every $n$,
  $$
  \frac{d}{dt}|\psi_n(t)|^2+\sum_{m\ne n}J_{n\to m}(\psi(t))=0.
  \tag{1.3}
  $$

Every real-valued U(1)-invariant homogeneous quadratic form in two complex variables $(x,y)$ has a unique representation
$$
Q(x,y)=a|x|^2+d|y|^2+2\operatorname{Re}(c\,\bar x y),
\qquad a,d\in\mathbb R,\quad c\in\mathbb C.
\tag{1.4}
$$
(The U(1)-invariant real quadratic monomials are $|x|^2$, $|y|^2$, $\operatorname{Re}(\bar x y)$ and $\operatorname{Im}(\bar x y)$, the last two combining into $2\operatorname{Re}(c\bar x y)$.) We write accordingly
$$
J_{n\to m}(\psi)=a_{nm}|\psi_n|^2+d_{nm}|\psi_m|^2+2\operatorname{Re}\!\bigl(c_{nm}\overline{\psi_n}\psi_m\bigr).
\tag{1.5}
$$

---

## 2. Archived input: strict Fourier-coefficient negativity on the fractional cycle

We quote the following established result.

**Archived input A (Lemma 4.1 of `smy530777/m2`).** Let $0<\alpha<2$, put $s=\alpha/2$, and let $e_\alpha(\theta)=|2\sin(\theta/2)|^\alpha$. Its continuous Fourier coefficients
$$
a_k:=\frac1{2\pi}\int_{-\pi}^{\pi}e_\alpha(\theta)e^{-ik\theta}\,d\theta
\qquad(k\in\mathbb Z)
$$
satisfy $a_{-k}=a_k$, $\sum_{k\in\mathbb Z}|a_k|<\infty$, and
$$
a_k=-\frac{\sin(\pi s)}{\pi}\,
\frac{\Gamma(2s+1)\Gamma(k-s)}{\Gamma(k+s+1)}
<0\qquad(k\ge1).
\tag{2.1}
$$
Consequently, sampling at $\theta_j=2\pi j/N$ gives
$$
\widehat E_{\alpha,r}
=\frac1N\sum_{j=0}^{N-1}e_\alpha(\theta_j)e^{-2\pi i jr/N}
=\sum_{\ell\in\mathbb Z}a_{r+\ell N}
<0\qquad(1\le r\le N-1).
\tag{2.2}
$$
Every index $r+\ell N$ is nonzero for $1\le r\le N-1$, so every term of the absolutely convergent series is strictly negative.

This negative-definiteness of all aliased coefficients is the exact property that forces full support of the nonlocal pair kernel below.

---

## 3. Uniqueness and support theorem for general real symmetric $H$

**Theorem 3.1 (classification of pair fluxes).** Let $N\ge2$ and let $H=(h_{nm})$ be any real symmetric $N\times N$ matrix. Then:

1. There exists exactly one source-free U(1)-covariant pair flux for $H$, namely
   $$
   J_{n\to m}(\psi)=-2h_{nm}\operatorname{Im}\!\bigl(\overline{\psi_n}\psi_m\bigr),
   \qquad n\ne m.
   \tag{3.1}
   $$
2. Its support (the set of ordered pairs on which it is not identically zero as a quadratic form) is exactly
   $$
   \{(n,m):n\ne m,\ h_{nm}\ne0\}.
   \tag{3.2}
   $$
   Equivalently, the minimal number of unordered coupled pairs is the number of unordered pairs $\{n,m\}$ with $h_{nm}\ne0$, and every pair flux satisfying (1.3) must contain all those pairs.

**Proof.** Let $J_{n\to m}$ be any pair flux satisfying (P1)–(P3). By (1.4)–(1.5) write it as in (1.5).

First compute the density derivative. Since $i\dot\psi_n=(H\psi)_n=\sum_m h_{nm}\psi_m$, we have the complex conjugate $\dot{\overline{\psi_n}}=-i\sum_m\overline{(h_{nm}\psi_m)}=-i\sum_m h_{nm}\overline{\psi_m}$ (as $h_{nm}\in\mathbb R$). Therefore
$$
\frac{d}{dt}|\psi_n|^2
=\dot{\overline{\psi_n}}\,\psi_n+\overline{\psi_n}\,\dot\psi_n
=i\sum_m h_{nm}\bigl(\overline{\psi_n}\psi_m-\psi_n\overline{\psi_m}\bigr)
=2\sum_{m\ne n}h_{nm}\operatorname{Im}\!\bigl(\overline{\psi_n}\psi_m\bigr).
\tag{3.3}
$$
The $m=n$ term vanishes because at $t=0$ one has $\psi\in\mathbb C^N$ arbitrary and
$-i\overline{\psi_n}h_{nn}\psi_n+i\overline{\psi_n}h_{nn}\psi_n=0$.

Now fix $n$ and compare (1.3) as an identity between homogeneous quadratic forms in the independent complex variables $\psi_0,\dots,\psi_{N-1}$. The real quadratic monomials
$$
|\psi_j|^2\ (0\le j\le N-1),\qquad
\operatorname{Re}(\overline{\psi_j}\psi_k),\quad
\operatorname{Im}(\overline{\psi_j}\psi_k)\ (0\le j<k\le N-1)
$$
form a real basis of the space of real-valued homogeneous quadratic forms in the $2N$ real coordinates $\Re\psi_j,\Im\psi_j$; hence coefficients of each monomial may be compared separately.

*Coefficients of $|\psi_m|^2$, $m\ne n$.* In
$$
\sum_{m\ne n}J_{n\to m}(\psi)
=\sum_{m\ne n}\Bigl(a_{nm}|\psi_n|^2+d_{nm}|\psi_m|^2
+2\operatorname{Re}(c_{nm}\overline{\psi_n}\psi_m)\Bigr),
\tag{3.4}
$$
the term $|\psi_m|^2$ for fixed $m\ne n$ occurs only in $J_{n\to m}$, with coefficient $d_{nm}$. On the right of (1.3), i.e. in $-\frac{d}{dt}|\psi_n|^2$ from (3.3), there is no $|\psi_m|^2$ term. Hence
$$
d_{nm}=0\qquad(n\ne m).
\tag{3.5}
$$
By antisymmetry (P2), comparing $J_{n\to m}(\psi)+J_{m\to n}(\psi)=0$ after exchanging the variables $(\psi_n,\psi_m)\leftrightarrow(\psi_m,\psi_n)$ gives
$$
a_{nm}+d_{mn}=0,\qquad d_{nm}+a_{mn}=0,\qquad c_{nm}+\overline{c_{mn}}=0.
\tag{3.6}
$$
Since $d_{mn}=0$ by (3.5) (with $(m,n)$ in place of $(n,m)$), also $a_{nm}=0$ for all $n\ne m$. Thus every $J_{n\to m}$ is purely bilinear:
$$
J_{n\to m}(\psi)=2\operatorname{Re}\!\bigl(c_{nm}\overline{\psi_n}\psi_m\bigr).
\tag{3.7}
$$

*Cross coefficients.* For fixed distinct $n,m$, in (3.4) the monomial $\overline{\psi_n}\psi_m$ occurs only in $J_{n\to m}$, with coefficient $c_{nm}$ (the conjugate monomial $\psi_n\overline{\psi_m}$ has coefficient $\overline{c_{nm}}$). On the other side of (1.3), by (3.3),
$$
-\frac{d}{dt}|\psi_n|^2
=-2\sum_{m\ne n}h_{nm}\operatorname{Im}(\overline{\psi_n}\psi_m)
=i\sum_{m\ne n}h_{nm}\bigl(\overline{\psi_n}\psi_m-\psi_n\overline{\psi_m}\bigr)
=\sum_{m\ne n}\bigl(ih_{nm}\,\overline{\psi_n}\psi_m-ih_{nm}\,\psi_n\overline{\psi_m}\bigr).
\tag{3.8}
$$
Comparing coefficients of $\overline{\psi_n}\psi_m$ (and its conjugate) yields
$$
c_{nm}=i\,h_{nm}\qquad(n\ne m).
\tag{3.9}
$$
Note that (3.9) is consistent with the third relation in (3.6): because $H$ is real symmetric, $h_{mn}=h_{nm}$ and
$c_{nm}=ih_{nm}=-(-ih_{mn})=-\overline{c_{mn}}$.

Substituting (3.9) and $a_{nm}=d_{nm}=0$ into (1.5) gives
$$
J_{n\to m}(\psi)=2\operatorname{Re}\!\bigl(i h_{nm}\overline{\psi_n}\psi_m\bigr)
=-2h_{nm}\operatorname{Im}\!\bigl(\overline{\psi_n}\psi_m\bigr),
$$
which is (3.1). Conversely, this formula is well defined and satisfies all requirements: it is real, quadratic only in $(\psi_n,\psi_m)$ and U(1)-invariant; because $h_{mn}=h_{nm}$,
$$
J_{m\to n}(\psi)=-2h_{nm}\operatorname{Im}(\overline{\psi_m}\psi_n)
=2h_{nm}\operatorname{Im}(\overline{\psi_n}\psi_m)=-J_{n\to m}(\psi);
$$
and summing (3.3) over $m\ne n$ gives $\partial_t\rho_n+\sum_{m\ne n}J_{n\to m}=0$. This proves existence and uniqueness.

Finally, by (3.1) the quadratic form $J_{n\to m}$ is nonzero on the pair $(\psi_n,\psi_m)$ if and only if $c_{nm}=ih_{nm}\ne0$: if $h_{nm}=0$ then $J_{n\to m}\equiv0$, while if $h_{nm}\ne0$ then taking $\psi_n=1$, $\psi_m=i$ gives $\operatorname{Im}(\overline{\psi_n}\psi_m)=\operatorname{Im}(i)=1\ne0$. Together with the already proved vanishing of all diagonal coefficients, this gives (3.2). $\square$

---

## 4. Application to $L_N^{(\alpha)}$ and the minimal kernel

**Theorem 4.1 (fractional cycle kernel).** Let $N\ge3$ and $0<\alpha<2$. For $H=L_N^{(\alpha)}$:

1. The unique source-free U(1)-covariant pair flux is (0.2)–(0.3):
   $$
   J^\alpha_{n\to m}(\psi)
   =2\operatorname{Re}\!\Bigl(i\widehat E_{\alpha,m-n}\,\overline{\psi_n}\psi_m\Bigr)
   =-2\widehat E_{\alpha,m-n}\,\operatorname{Im}\!\bigl(\overline{\psi_n}\psi_m\bigr).
   $$
2. Its support is all ordered pairs $n\ne m$; equivalently, its kernel $r\mapsto\widehat E_{\alpha,r}$ ($r=1,\ldots,N-1$) is nowhere zero, and the minimal support among all pair fluxes satisfying (0.1) has exactly $N(N-1)/2$ unordered pairs.
3. The exact kernel values are the absolutely convergent aliased series (2.2).

**Proof.** In the spectral representation (1.2) the matrix entries are
$$
h_{n,m}=\widehat E_{\alpha,m-n}.
\tag{4.1}
$$
By archived input A, equation (2.2), $\widehat E_{\alpha,r}<0$ for all $r=1,\dots,N-1$. In particular $h_{n,m}\ne0$ for all $n\ne m$. Theorem 3.1 therefore gives (0.2) and the full support statement. The exact series (2.2) is archived input A. $\square$

**Corollary 4.2 (even integer orders).** Let $\alpha=2m$ with $m\ge1$ and $N\ge2m+1$. Then the spectral symbol
$$
E_{2m}(\theta)=(2-2\cos\theta)^m=\sum_{r=-m}^{m}(-1)^r\binom{2m}{m+r}e^{ir\theta}
\tag{4.2}
$$
has Fourier coefficients
$$
\widehat E_{2m,r}=(-1)^r\binom{2m}{m+r}\quad(|r|\le m),
\qquad
\widehat E_{2m,r}=0\quad(m<|r|\le N-1).
\tag{4.3}
$$
Hence the unique pair flux is
$$
J^{2m}_{n\to m'}(\psi)
=-2(-1)^{r}\binom{2m}{m+r}\operatorname{Im}(\overline{\psi_n}\psi_{m'}),
\qquad r\equiv m'-n\in\{-m,\ldots,m\}\pmod N,
\tag{4.4}
$$
and it vanishes identically for displacements outside $\{-m,\ldots,m\}$ (represented in $\mathbb Z_N$). Its support consists exactly of the $Nm$ unordered pairs at cyclic distance $\le m$. For $m=1$ ($\alpha=2$) it reduces to the standard nearest-neighbour current:
$$
J^{2}_{n\to n+1}(\psi)=2\operatorname{Im}(\overline{\psi_n}\psi_{n+1}),
\qquad
J^2_{n\to m}=0\ \text{if }m\not\equiv n\pm1,
\tag{4.5}
$$
because $\widehat E_{2,\pm1}=-1$. For $0<\alpha<2$, in contrast, no displacement coefficient vanishes and the minimal support is the full complete graph.

**Proof.** Equation (4.2) is the binomial expansion of $(2-e^{i\theta}-e^{-i\theta})^m$; reading off coefficients gives (4.3). Since $N\ge2m+1$, the residues $\pm1,\ldots,\pm m$ are distinct and no aliasing occurs. The binomial coefficients $\binom{2m}{m+r}$ are nonzero for $|r|\le m$. Inserting (4.3) into (0.2) gives (4.4)–(4.5). $\square$

**Remark 4.3 (relation to the archived local threshold).** The archived report `smy530777/m2` proved that a translation-invariant *bond* current of radius $R$ cannot represent the fractional dynamics below $R_*= \lfloor (N-2)/2\rfloor$. The present theorem is the complementary nonlocal statement: once arbitrary site pairs are allowed, a source-free flux exists and is unique, but its kernel on displacements is forced to be nonzero for every $r=1,\ldots,N-1$. In particular the fractional nonlocality cannot be confined to any proper subset of the pairs: it is not merely a finite-range obstruction but a support theorem for the unique pair kernel. At $\alpha=2$ the pair kernel is nearest-neighbour and coincides with the standard local current.

---

## 5. Numerical verification (`verify.py`, output in `verify_output.txt`)

`verify.py` is deterministic (fixed states and matrices; no random numbers) and ends in `ALL CHECKS PASSED`. It checks:

1. **Symbolic uniqueness (Theorem 3.1).** For $N=4$ and an arbitrary rational real symmetric matrix $H$ with all off-diagonal entries nonzero, substitute the general U(1)-invariant pair ansatz (1.5) into (1.3), expand as a polynomial in the real and imaginary parts of $\psi$, solve the resulting exact linear system over $\mathbb Q$ with `sympy`, and verify that the unique solution has $a_{nm}=d_{nm}=0$ and $c_{nm}=i h_{nm}$ for every pair. This independently confirms that no diagonal terms or alternative cross terms are possible.
2. **Fractional Fourier negativity.** For $N=3,\ldots,9$ and a grid of orders $\alpha\in\{0.25,0.5,0.75,1,1.25,1.5,1.75,1.95\}$, compute $\widehat E_{\alpha,r}$ directly from (1.1) and verify $\widehat E_{\alpha,r}<0$ for every $r=1,\ldots,N-1$; also verify symmetry and reality. The analytic series (2.1) is checked to be negative for $k=1,\ldots,20000$ at several $s=\alpha/2$, and the aliased series (2.2) is compared with the direct DFT for cases with rapidly convergent tails.
3. **Exact continuity identity.** For several $(N,\alpha)$ (including noninteger and even integer orders), deterministic test states, and the canonical kernel (0.2), verify:
   * $H$ is real symmetric and $h_{n,m}=\widehat E_{\alpha,m-n}$;
   * $J_{n\to m}$ is real and antisymmetric: $J_{n\to m}+J_{m\to n}=0$;
   * the residual $\max_n|\partial_t\rho_n+\sum_{m\ne n}J_{n\to m}|$ is below $10^{-10}$, where $\partial_t\rho_n=2\operatorname{Im}(\overline{\psi_n}(H\psi)_n)$ is computed independently from the matrix $H$;
   * the quadratic-form support count agrees with $N(N-1)$ ordered pairs for noninteger $\alpha$ and with $2mN$ ordered pairs for $\alpha=2m$: non-nearest coefficients vanish and nearest ones equal the standard current at $\alpha=2$.
4. **Even-order binomial formula.** For $m=1,2,3$ and admissible $N$, compare direct DFT values with (4.3), check all listed coefficients are nonzero, and check (4.5) numerically.

The numerical checks corroborate the exact proofs; they are not inputs to them.

---

## 6. Scope and limitations

* The result concerns finite cycles $C_N$ and **pair-local** fluxes: $J_{n\to m}$ is quadratic in $(\psi_n,\psi_m)$ only and U(1)-covariant. It proves uniqueness and exact full support within that physically natural class. It does not classify fluxes allowed to depend on additional site variables $\psi_k$ ($k\notin\{n,m\}$); in such a larger class a source-free divergence could in principle be redistributed differently (though the total pair flux on the canonical pairs remains determined by the continuity identity).
* The theorem is about the **spectral** fractional Laplacian $L_N^{(\alpha)}=L_N^{\alpha/2}$ on the cycle. It does not address the Grünwald–Letnikov finite-difference operator (which is non-self-adjoint except on the arithmetic orders classified in the archived Part III report), nor general finite graphs or the finite path.
* Only the nonlocal **pair-flux kernel** is treated. The archived local bond-current threshold and aliasing criterion are quoted as prior results, not reproved. No claim is made about a canonical single-bond current on a cycle (which would require an additional cut/orientation convention).
* The strict negativity (2.2) for $0<\alpha<2$ is an archived input. Caution: for arbitrary real symbols $E$, support can be smaller; the general classification Theorem 3.1 identifies the support as the nonzero off-diagonal matrix entries $h_{nm}$, and Corollary 4.2 records the even-integer finite-support case.
* No claim of literature priority; no assertion about time-fractional dynamics or measurement/interpretation.

---

## 7. Sources

See `sources.md` for the separation of (i) archived inputs, (ii) classical tools, and (iii) new statements proved here.
