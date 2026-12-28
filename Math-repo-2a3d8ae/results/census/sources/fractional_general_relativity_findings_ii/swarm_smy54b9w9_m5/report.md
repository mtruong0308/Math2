# Lorentz-covariant causal positive-definite noise kernels in four dimensions: a sharp no-go and exact Riesz-distribution classification

**Member:** `m5` (swarm `smy54b9w9`)  
**Direction:** `d4` — Part VII/VIII stochastic spacetimes: causal, Lorentz-covariant positive-definite kernels  
**Status:** self-contained theorem with exact constants and deterministic numerical verification. No priority claim is made. This report addresses Open Point 4 of Part VIII of `results/fractional_general_relativity_findings.tex` (and §6.3, item 4 of the archived report `.ultramath/smy3iinmw/m3/report.md`).

---

## 0. Scope and main results

The archived stochastic report proved that the factorized fractional-noise covariance used there selects a preferred time and has strictly positive smeared correlations between spacelike-separated regions (Proposition 4 of `m3`). Its open question asks whether one can instead have a positive-definite noise kernel on Minkowski space that is both **Lorentz covariant** and **supported in the causal cone**, and whether any nonlocal fractional kernel can have both properties.

This report settles the homogeneous (dilation-invariant) power-law class completely in four spacetime dimensions, with the following sharp conclusions.

1. **No honest homogeneous causal kernel in 4D.** Let \(C\in L^1_{\rm loc}(\mathbb R^{1,3})\) be a real, even, Lorentz-invariant function supported in the closed causal cone, homogeneous of degree \(2\lambda\) under \(x\mapsto\tau x\) for some \(\lambda\in\mathbb R\). If \(C\) is positive definite, then \(C=0\). In particular there is **no nonlocal fractional power-law kernel of this class** in four dimensions, and the standard fractional d'Alembertian multipliers \(|p^2|^{-\alpha}\) (\(\alpha>0\)) are ruled out.
2. **Exact distributional classification.** If one allows homogeneous **distributions** (finite parts at the light cone), then for every noninteger homogeneity exponent \(\lambda\notin\mathbb Z\) the complete list of nonzero positive-definite, even, Lorentz-invariant homogeneous distributions supported in the closed causal cone is
   \[
   C=-c\,C_\lambda,\qquad c>0,\qquad
   \lambda\in\bigcup_{k=1}^{\infty}\Big([-2k-\tfrac12,\,-2k+\tfrac12]\setminus\{-2k\}\Big),
   \]
   where \(C_\lambda\) is the Riesz distribution \((t^2-|\mathbf x|^2)_+^\lambda\) (analytic continuation for \(\lambda<-1\)). These kernels are singular on the light cone; they are not ordinary covariance functions. Their Fourier transforms are explicit positive measures with densities on the two momentum cones.
3. **Dimension-specific contrast (2D).** In two spacetime dimensions honest locally integrable nonlocal examples do exist: exactly \(c\,C_\lambda\) with \(c>0\) and \(\lambda\in(-1,-\tfrac12]\) (the endpoint \(\lambda=-\tfrac12\) is supported on spacelike momenta only). Thus the 4D no-go is a genuine four-dimensional phenomenon, not an abstract positivity obstruction.
4. **Exact Fourier–Riesz identity.** In 4D, for \(\lambda\notin\mathbb Z_{<0}\),
   \[
   \widehat{C_\lambda}(p)=16\pi\,2^{2\lambda}\Gamma(1+\lambda)\Gamma(2+\lambda)
   \begin{cases}
   (p^2)^{-(2+\lambda)}, & p^2>0\quad\text{(spacelike)},\\[1mm]
   \cos(\pi\lambda)\,(-p^2)^{-(2+\lambda)}, & p^2<0\quad\text{(timelike)},
   \end{cases}
   \]
   with \(p^2=-\omega^2+|\mathbf k|^2\). This identity, its sign, and the constants are checked numerically in `verify.py`.

Two naive alternatives are thereby separated: local contact terms are positive definite but not nonlocal, while the 4D Riesz finite parts are nonlocal but singular on the light cone; in 4D no honest nonlocal homogeneous causal function survives. In 2D the endpoint kernel \((t^2-x^2)_+^{-1/2}\) is an explicit honest counterexample to a dimension-free no-go.

The proofs are in Sections 1–6. Classical inputs and separation from prior/new material are listed in `sources.md`. No broad conjectures, no curved-background or non-homogeneous classification, and no claim of literature priority are made.

---

## 1. Conventions and definitions

Work in four-dimensional Minkowski space \(\mathbb R^{1,3}\) with signature
\[
\eta_{\mu\nu}=\operatorname{diag}(-1,1,1,1),\qquad x=(t,\mathbf x),\qquad
q:= -x^2=t^2-|\mathbf x|^2 .
\]
The closed causal cone and its future part are
\[
K:=\{x\in\mathbb R^{1,3}:q\ge 0\}=\{t\ge|\mathbf x|\}\cup\{t\le-|\mathbf x|\},\qquad
V_+:=\{t\ge|\mathbf x|\}.
\]
For a distribution \(f\in\mathcal S'(\mathbb R^{1,3})\) we use
\[
\widehat f(p)=\int_{\mathbb R^{1,3}}f(x)e^{-ip\cdot x}\,d^4x,
\qquad p\cdot x=-p^0t+\mathbf p\cdot\mathbf x,
\qquad p^2=-(p^0)^2+|\mathbf p|^2,
\]
and the inverse transform is \(f(x)=(2\pi)^{-4}\int\widehat f(p)e^{ip\cdot x}d^4p\) when applicable. With this convention \(p^2>0\) is spacelike and \(p^2<0\) is timelike.

A real distribution \(C\in\mathcal S'(\mathbb R^{1,3})\) is **positive definite** if
\[
\langle C,\varphi*\widetilde\varphi\rangle\ge 0
\qquad\text{for every }\varphi\in C_c^\infty(\mathbb R^{1,3}),
\qquad \widetilde\varphi(x)=\varphi(-x).
\]
By the Bochner–Schwartz theorem, this is equivalent to \(\widehat C\) being a positive tempered measure on \(\mathbb R^{1,3}\). (This classical theorem is the only general distribution-theoretic input; see `sources.md`.)

We say that \(C\) is **homogeneous of degree \(2\lambda\)** (\(\lambda\in\mathbb R\)) if
\[
C(\tau\,\cdot)=\tau^{2\lambda}C\qquad\text{for all }\tau>0
\]
in the distributional sense, i.e. \(\langle C,\varphi(\,\cdot\,/\tau)\rangle=\tau^{4+2\lambda}\langle C,\varphi\rangle\) for test functions \(\varphi\) (the \(4\) is the spacetime dimension; equivalently \(C_\lambda(\tau x)=\tau^{2\lambda}C_\lambda(x)\) for the functions below). All kernels below are real and even: \(C(-x)=C(x)\).

For \(\operatorname{Re}\lambda>-1\) define the Riesz kernel
\[
C_\lambda(x):=
\begin{cases}
(t^2-|\mathbf x|^2)^{\lambda}, & q>0,\\
0, & q\le0.
\end{cases}
\]
It is locally integrable for \(\lambda>-1\): near a regular point of the light cone \(q=0\), \(d^4x\sim dq\,d\sigma\), so \(\int_0 |q|^\lambda dq<\infty\) iff \(\lambda>-1\); near the origin, \(q\sim R^2\) and \(R^3dR\,q^\lambda\sim R^{3+2\lambda}dR\), which is integrable for \(\lambda>-1\) as well. For \(\lambda\notin\mathbb Z_{<0}\) (in particular for every noninteger \(\lambda\notin\mathbb Z\)) the family extends uniquely by analytic continuation in \(\lambda\) to a homogeneous distribution, still denoted \(C_\lambda\), supported in \(K\); the meromorphic continuation has poles only at negative integers. For \(\lambda<-1\), \(C_\lambda\) is the standard Hadamard finite part of \(q_+^\lambda\) at the light cone.

We write \(C_{D=2,\lambda}\) in Section 5 for the analogous two-dimensional kernel with \(q=t^2-x^2\).

---

## 2. Uniqueness lemma for homogeneous causal distributions

**Lemma 1 (reduction to \(C_\lambda\)).** Let \(\lambda\notin\mathbb Z\), and let \(C\in\mathcal S'(\mathbb R^{1,3})\) be real, even, Lorentz invariant, supported in \(K\), and homogeneous of degree \(2\lambda\). Then there is a constant \(c\in\mathbb R\) such that \(C=c\,C_\lambda\).

**Proof.**
On the open timelike cone \(q>0\), the map \(q:K^\circ\to(0,\infty)\) is a surjective submersion with connected Lorentz orbits (the hyperboloids \(q=\text{const}\)). A Lorentz-invariant distribution on \(K^\circ\) is therefore the pull-back of a one-dimensional distribution \(F\) on \((0,\infty)\): \(C|_{K^\circ}=F(q)\). Homogeneity gives \(F(\tau^2q)=\tau^{2\lambda}F(q)\), i.e. \(F\) is homogeneous of degree \(\lambda\) on \((0,\infty)\). The only distribution solutions of \(qF'(q)-\lambda F=0\) on \((0,\infty)\) are \(F=c\,q^\lambda\) (differentiate \(F(q)q^{-\lambda}\) or solve the first-order distribution ODE). Thus \(C=c\,C_\lambda\) on \(K^\circ\).

Consequently \(D:=C-c\,C_\lambda\) is Lorentz invariant, even, homogeneous of degree \(2\lambda\), and supported in the complement \(\partial K=\{q=0\}\cup\{0\}\).

We check that no nonzero such \(D\) exists when \(\lambda\notin\mathbb Z\). Away from the origin, a Lorentz-invariant distribution supported on the smooth hypersurface \(q=0\) is a finite linear combination of normal derivatives \(\delta^{(j)}(q)\). Under \(x\mapsto\tau x\), \(q\mapsto\tau^2q\), hence
\[
\delta^{(j)}(q)\big|_{\tau x}=\tau^{-2j-2}\delta^{(j)}(q)(x),
\]
an even integer scaling degree. A scalar Lorentz-invariant distribution supported at the origin is a finite linear combination of derivatives of \(\delta(x)\) of even total order \(N\); its scaling degree is \(N-4\), again an even integer (and in any case an integer). Since \(2\lambda\) is not an even integer when \(\lambda\notin\mathbb Z\) (if \(2\lambda\) is odd integer then \(\lambda\) is half-integer; scalar invariant distributions at the origin or on the light cone have even scaling degrees, and the even assumption \(D(-x)=D(x)\) removes the future-minus-past odd light-cone combinations), all coefficients must vanish. Hence \(D=0\). \(\square\)

---

## 3. Exact Fourier transform of \(C_\lambda\) in 4D

**Theorem 1 (exact Fourier–Riesz identity).** For every \(\lambda\notin\mathbb Z_{<0}\) (in particular every noninteger \(\lambda\)), in the sense of analytic continuation in \(\lambda\),
\[
\boxed{\;
\widehat{C_\lambda}(p)=
16\pi\,2^{2\lambda}\Gamma(1+\lambda)\Gamma(2+\lambda)\,
\begin{cases}
(p^2)^{-(2+\lambda)}, & p^2>0,\\[1mm]
\cos(\pi\lambda)\,(-p^2)^{-(2+\lambda)}, & p^2<0,
\end{cases}\;}
\tag{3.1}
\]
for \(p^2\ne0\). Here \(p^2=-p_0^2+|\mathbf p|^2\).

**Proof.** It suffices to compute at \(p=(0,K,0,0)\) with \(K>0\) (spacelike) and at \(p=(M,0,0,0)\) with \(M>0\) (timelike), and then use Lorentz invariance and homogeneity.

### 3.1 Hyperbolic coordinates and the basic Bessel integrals

On the future cone \(t>|\mathbf x|\), write
\[
t=r\cosh\phi,\qquad |\mathbf x|=r\sinh\phi,\qquad
r>0,\quad \phi\ge0,\quad \mathbf n\in S^2,
\]
so \(q=r^2\) and
\[
d^4x=r^3\sinh^2\phi\,dr\,d\phi\,d\Omega_2.
\]
The past cone gives the same contribution because \(C_\lambda\) and the exponentials are even in \(t\). We use two standard Bessel identities:
\[
\int_0^\infty \sinh^2\phi\,\frac{\sin(z\sinh\phi)}{z\sinh\phi}\,d\phi
=\frac{K_1(z)}{z}\qquad(z>0),
\tag{3.2}
\]
\[
\int_0^\infty \sinh^2\phi\,\cos(z\cosh\phi)\,d\phi
=\frac{\pi}{2}\frac{Y_1(z)}{z}\qquad(z>0).
\tag{3.3}
\]
Proof of (3.2): from \(K_0(z)=\int_0^\infty\cos(z\sinh\phi)d\phi\) (the standard integral representation after analytic continuation) and \(K_0'(z)=-K_1(z)\), differentiating gives \(\int_0^\infty\sinh\phi\sin(z\sinh\phi)d\phi=K_1(z)\), which is (3.2). Proof of (3.3): the standard formula
\[
\int_0^\infty e^{-w\cosh\phi}\sinh^2\phi\,d\phi=\frac{K_1(w)}{w}
\qquad(\operatorname{Re}w>0)
\]
is the \(\nu=1\) case of the standard \(K_\nu\) integral representation; putting \(w=-iz\) and taking the real part gives (3.3), because \(K_1(-iz)=-\frac{\pi}{2}(J_1(z)+iY_1(z))\) and \((-\pi/2)(J_1+iY_1)/(-iz)=\frac{\pi}{2z}(Y_1-iJ_1)\).

### 3.2 Spacelike momentum

Let \(p=(0,K,0,0)\), \(K>0\). Then \(p\cdot x=K x_1\) and
\[
\int_{S^2}e^{-iKr\sinh\phi\cos\theta}\,d\Omega_2
=4\pi\,\frac{\sin(Kr\sinh\phi)}{Kr\sinh\phi}.
\]
Therefore
\[
\widehat{C_\lambda}(0,K)
=2\int_0^\infty r^{3+2\lambda}dr
\int_0^\infty\sinh^2\phi\,d\phi
\int_{S^2}e^{-iKr\sinh\phi\cos\theta}\,d\Omega_2
\]
\[
=8\pi\int_0^\infty r^{3+2\lambda}\frac{K_1(Kr)}{Kr}\,dr
=8\pi K^{-(4+2\lambda)}\int_0^\infty u^{2+2\lambda}K_1(u)\,du .
\tag{3.4}
\]
The integral converges absolutely near \(u=0\) for \(\lambda>-1\) and exponentially at infinity, so (3.4) is initially proved for \(\lambda>-1\). Using the Mellin formula
\[
\int_0^\infty u^{q-1}K_1(u)\,du
=2^{q-2}\Gamma\!\left(\frac{q+1}{2}\right)\Gamma\!\left(\frac{q-1}{2}\right)
\qquad(q>1)
\tag{3.5}
\]
with \(q=3+2\lambda>1\), we obtain
\[
\widehat{C_\lambda}(0,K)
=8\pi K^{-(4+2\lambda)}\,2^{1+2\lambda}\Gamma(2+\lambda)\Gamma(1+\lambda)
=16\pi\,2^{2\lambda}\Gamma(1+\lambda)\Gamma(2+\lambda)\,K^{-(4+2\lambda)}.
\tag{3.6}
\]
This is the first line of (3.1) for \(K=\sqrt{p^2}>0\).

### 3.3 Timelike momentum

Let \(p=(M,0,0,0)\), \(M>0\). Then \(p\cdot x=-Mt\) and the future/past sum gives \(2\cos(Mr\cosh\phi)\). Since the angular integral is \(|S^2|=4\pi\),
\[
\widehat{C_\lambda}(M,0)
=8\pi\int_0^\infty r^{3+2\lambda}dr
\int_0^\infty\sinh^2\phi\cos(Mr\cosh\phi)\,d\phi
\]
\[
=8\pi\int_0^\infty r^{3+2\lambda}\,\frac{\pi}{2}\frac{Y_1(Mr)}{Mr}\,dr
=4\pi^2 M^{-(4+2\lambda)}\int_0^\infty u^{2+2\lambda}Y_1(u)\,du.
\tag{3.7}
\]
For \(\lambda\in(-1,-\tfrac34)\), the last integral converges conditionally: near \(0\) the integrand is \(O(u^{1+2\lambda})\), integrable for \(\lambda>-1\); at infinity \(Y_1(u)\sim\sqrt{2/(\pi u)}\sin(u-3\pi/4)\), so the integrand is \(O(u^{3/2+2\lambda})\) oscillatory and converges for \(3/2+2\lambda<0\). We use the Mellin formula, valid for \(1<\operatorname{Re}\mu<\tfrac32\),
\[
\int_0^\infty u^{\mu-1}Y_1(u)\,du
=\frac{2^{\mu-1}}{\pi}\Gamma\!\left(\frac{\mu+1}{2}\right)\Gamma\!\left(\frac{\mu-1}{2}\right)
\cos\!\left(\frac{\pi(\mu+1)}{2}\right).
\tag{3.8}
\]
Let us derive (3.8). For noninteger \(\nu\), using \(Y_\nu=(\cos\pi\nu\,J_\nu-J_{-\nu})/\sin\pi\nu\) and the Weber–Schafheitlin formula
\[
\int_0^\infty u^{\mu-1}J_\alpha(u)\,du
=2^{\mu-1}\frac{\Gamma((\alpha+\mu)/2)}{\Gamma((\alpha-\mu+2)/2)},
\tag{3.9}
\]
one finds after one application of Euler's reflection formula
\[
\int_0^\infty u^{\mu-1}\big[\cos(\pi\nu)Y_\nu(u)+\sin(\pi\nu)J_\nu(u)\big]\,du
=-\frac{2^{\mu-1}}{\pi}\Gamma\!\left(\frac{\mu+\nu}{2}\right)\Gamma\!\left(\frac{\mu-\nu}{2}\right)
\cos\!\left(\frac{\pi(\mu+\nu)}{2}\right).
\tag{3.10}
\]
Taking the limit \(\nu\to1\) in (3.10) (where the left side becomes \(-\int u^{\mu-1}Y_1(u)du\)) gives (3.8).

Applying (3.8) with \(\mu=3+2\lambda\) gives
\[
\int_0^\infty u^{2+2\lambda}Y_1(u)\,du
=\frac{2^{2+2\lambda}}{\pi}\Gamma(2+\lambda)\Gamma(1+\lambda)\cos\big(\pi(2+\lambda)\big)
=\frac{2^{2+2\lambda}}{\pi}\Gamma(1+\lambda)\Gamma(2+\lambda)\cos(\pi\lambda).
\]
Inserting this into (3.7):
\[
\widehat{C_\lambda}(M,0)
=16\pi\,2^{2\lambda}\Gamma(1+\lambda)\Gamma(2+\lambda)\cos(\pi\lambda)\,M^{-(4+2\lambda)}.
\tag{3.11}
\]
This is the second line of (3.1) on \((-1,-\tfrac34)\). Both sides of (3.11) are (for fixed \(M>0\)) analytic in \(\lambda\) on \(\operatorname{Re}\lambda>-1\): the family \(C_\lambda\) is holomorphic in \(\lambda\) as an \(\mathcal S'\)-valued function for \(\operatorname{Re}\lambda>-1\), and the right side is holomorphic there (no gamma poles in \(\operatorname{Re}\lambda>-1\)). Since they agree on the nonempty open interval \((-1,-\tfrac34)\), they agree on the whole half-plane \(\operatorname{Re}\lambda>-1\). Analytic continuation in \(\lambda\) then gives (3.11) for every \(\lambda\notin\mathbb Z_{<0}\) where \(C_\lambda\) has no pole. Combining (3.6) and (3.11), with \(K=\sqrt{p^2}\) on \(p^2>0\) and \(M=\sqrt{-p^2}\) on \(p^2<0\), yields (3.1). \(\square\)

---

## 4. Main classification in four dimensions

**Theorem 2 (homogeneous causal positive-definite kernels in 4D).**
Let \(\lambda\in\mathbb R\setminus\mathbb Z\), and let \(C\in\mathcal S'(\mathbb R^{1,3})\) be nonzero, real, even, Lorentz invariant, homogeneous of degree \(2\lambda\), and supported in the closed causal cone \(K\). Then \(C\) is positive definite if and only if
\[
\boxed{\;C=-c\,C_\lambda\quad\text{with }c>0,\qquad
\lambda\in\bigcup_{k=1}^{\infty}\Big([-2k-\tfrac12,\,-2k+\tfrac12]\setminus\{-2k\}\Big).\;}
\tag{4.1}
\]
Equivalently: \(\lambda<-1\) and \(\cos(\pi\lambda)\ge 0\).

**Proof.**
By Lemma 1, \(C=c\,C_\lambda\). If \(c=0\) then \(C=0\), excluded. By (3.1), on the open cones \(p^2\ne0\), \(\widehat C\) has constant-sign homogeneous densities
\[
c\,a(\lambda)\,(p^2)^{-(2+\lambda)}\quad(p^2>0),\qquad
c\,a(\lambda)\cos(\pi\lambda)\,(-p^2)^{-(2+\lambda)}\quad(p^2<0),
\]
where
\[
a(\lambda):=16\pi\,2^{2\lambda}\Gamma(1+\lambda)\Gamma(2+\lambda)
=16\pi\,2^{2\lambda}(1+\lambda)\Gamma(1+\lambda)^2.
\tag{4.2}
\]
Thus, when \(\lambda\) is in the allowed set of (4.1), the positive-definite kernel \(C=-c\,C_\lambda\) (\(c>0\)) has the explicit positive density
\[
\widehat C(p)=c\,16\pi\,2^{2\lambda}(-1-\lambda)\Gamma(1+\lambda)^2
\begin{cases}
(p^2)^{-(2+\lambda)}, & p^2>0,\\[1mm]
\cos(\pi\lambda)\,(-p^2)^{-(2+\lambda)}, & p^2<0.
\end{cases}
\]

First suppose \(\lambda\in(-1,0)\cup(0,\infty)\), i.e. \(\lambda>-1\) and \(\lambda\notin\mathbb Z\). Then \(a(\lambda)>0\), and near a regular point of the momentum light cone \(p^2=0\) the density is proportional to \(|p^2|^{-(2+\lambda)}\) with \(2+\lambda>1\). Since \(d^4p\) near \(p^2=0\) is \(d(p^2)\) times a transverse measure, \(\int_0^\varepsilon u^{-(2+\lambda)}du=\infty\). Thus \(\widehat C\) is not represented by a locally finite measure near \(p^2=0\), so it cannot be a positive measure. (If the coefficient has either sign, either positivity fails or local finiteness fails.) Hence no \(\lambda>-1\) works.

Now let \(\lambda<-1\) (still noninteger). Then \(2+\lambda<1\), so the densities are locally integrable across \(p^2=0\); near \(p=0\) one has \(|p^2|^{-(2+\lambda)}\sim |\mathbf p|^{-4-2\lambda}\), and in radial coordinates \(|\mathbf p|^3d|\mathbf p|\,|\mathbf p|^{-4-2\lambda}=|\mathbf p|^{-1-2\lambda}d|\mathbf p|\), integrable since \(\lambda<0\). At infinity the densities have at most polynomial growth, so they define tempered measures. Consequently \(\widehat C\) is a positive tempered measure iff both coefficients are nonnegative:
\[
c\,a(\lambda)\ge 0,\qquad c\,a(\lambda)\cos(\pi\lambda)\ge0.
\]
For \(\lambda<-1\), (4.2) gives \(a(\lambda)<0\) (since \(1+\lambda<0\) and \(\Gamma(1+\lambda)^2>0\)). Therefore the two inequalities say \(c\le0\) and \(c\cos(\pi\lambda)\le0\). With \(c\ne0\) this is \(c<0\) and \(\cos(\pi\lambda)\ge0\). If \(\cos(\pi\lambda)=0\) the timelike density vanishes and only the spacelike one remains; it is still a positive measure because \(c a>0\) and \(\lambda<-1\), so the endpoints are allowed. The condition \(\lambda<-1,\ \cos(\pi\lambda)\ge0\) is precisely the union in (4.1). Conversely, if (4.1) holds, the explicit densities above are nonnegative, locally integrable and tempered, so \(\widehat C\) is a positive measure, hence \(C\) is positive definite by Bochner–Schwartz. \(\square\)

**Corollary 2.1 (no honest homogeneous causal kernel in 4D).**
Let \(C\in L^1_{\rm loc}(\mathbb R^{1,3})\) be real, even, Lorentz invariant, supported in \(K\), and homogeneous of degree \(2\lambda\) for some \(\lambda\in\mathbb R\). If \(C\) is positive definite, then \(C=0\).

**Proof.**
Local integrability of \(C_\lambda\) near the light cone requires \(\lambda>-1\). An \(L^1_{\rm loc}\) function supported in \(K\) is determined by its restriction to the open cone \(K^\circ\) (the boundary has measure zero), so the open-cone argument in Lemma 1 gives \(C=c\,C_\lambda\) as a function for every \(\lambda>-1\), including integer \(\lambda\); there are no additional light-cone or origin distributions in the locally integrable class. For every \(\lambda>-1\) the Fourier formula (3.1) holds on \(\operatorname{Re}\lambda>-1\), and the proof of Theorem 2 shows that no nonzero \(cC_\lambda\) is positive definite: for \(\lambda\ge0\) and for \(-1<\lambda<0\) the momentum light-cone singularity \(|p^2|^{-(2+\lambda)}\) is not locally integrable. Hence \(c=0\) and \(C=0\). \(\square\)

**Remark 2.2 (what the allowed distributional kernels look like).**
The simplest allowed endpoint is \(\lambda=-\tfrac32\in[-2.5,-1.5]\). Here \(\cos(-\tfrac32\pi)=0\), and
\[
a(-\tfrac32)=16\pi\,2^{-3}\Gamma(-\tfrac12)\Gamma(\tfrac12)=-4\pi^2 .
\]
Hence by (3.1),
\[
\widehat{C_{-3/2}}(p)=4\pi^2\,\theta(p^2)\,(p^2)^{-1/2},
\tag{4.3}
\]
i.e. the Fourier transform is supported only on the spacelike momentum cone, with a positive density \((p^2)^{-1/2}\) that is locally integrable in \(p\)-space. By Theorem 2, the positive-definite kernel is \(-C_{-3/2}\) (take \(c=1\) in (4.1)); \(\widehat{C_{-3/2}}\) itself is the negative of the positive measure in (4.3). More generally, at every half-integer endpoint \(\lambda=-2k\pm\tfrac12\) the timelike density vanishes, while in the interior of each interval both cones carry positive densities. All these distributions are singular along the light cone \(q=0\) in \(x\)-space (finite parts), so they are not ordinary covariance functions and in particular have no finite variance \(C(0)\).

**Remark 2.3 (integer exponents and local contact terms).**
At the even negative integers \(\lambda=-2k\) (\(k\ge1\)) the family \(C_\lambda\) has a pole; the local homogeneous positive-definite distributions of those degrees are the contact terms
\[
C^{\rm loc}_k(x)=P_{2k-2}(\partial)\delta(x),\qquad
\widehat{C^{\rm loc}_k}(p)=c\,(p^2)^{2k-2}\ge0,
\]
with \(c>0\) (for \(k=1\), this is \(c\,\delta(x)\); for \(k=2\), \(c\,(p^2)^2\) corresponds to a fourth-order contact operator applied to \(\delta\)). They are supported at the origin, not nonlocal, and are outside the statement of Theorem 2. Odd negative integers correspond to an odd power of \(p^2\), which changes sign, and the finite parts of \(C_\lambda\) at negative integers have logarithmic light-cone singularities; none of these yield a nonzero positive-definite nonlocal homogeneous kernel. We do not need the integer resonances for the locally integrable no-go of Corollary 2.1.

---

## 5. Two-dimensional contrast: honest nonlocal causal kernels exist

In \(D=2\) (coordinates \((t,x)\), \(q=t^2-x^2\), signature \((-,+)\), \(p^2=-\omega^2+k^2\)), the same computation gives an exact formula for every \(\lambda\notin\mathbb Z_{<0}\):
\[
\widehat{C^{D=2}_\lambda}(p)
=2^{2+2\lambda}\Gamma(1+\lambda)^2
\begin{cases}
(p^2)^{-(1+\lambda)}, & p^2>0,\\[1mm]
-\cos(\pi\lambda)\,(-p^2)^{-(1+\lambda)}, & p^2<0.
\end{cases}
\tag{5.1}
\]
Let us verify the constants directly. The future cone is \(t=r\cosh\phi\), \(x=r\sinh\phi\), \(r>0,\phi\ge0\), with \(d^2x=r\,dr\,d\phi\); the spatial sphere is \(S^0\) with two points. For spacelike \(p=(0,K)\):
\[
\widehat{C^{D=2}_\lambda}(0,K)
=4\int_0^\infty r^{2\lambda+1}K_0(Kr)\,dr
=4K^{-(2+2\lambda)}\int_0^\infty u^{2\lambda+1}K_0(u)\,du
=2^{2+2\lambda}\Gamma(1+\lambda)^2K^{-(2+2\lambda)},
\]
using \(\int_0^\infty u^{s-1}K_0(u)du=2^{s-2}\Gamma(s/2)^2\) with \(s=2+2\lambda\). For timelike \(p=(M,0)\):
\[
\widehat{C^{D=2}_\lambda}(M,0)
=-2\pi\int_0^\infty r^{2\lambda+1}Y_0(Mr)\,dr
=-2\pi M^{-(2+2\lambda)}\int_0^\infty u^{2\lambda+1}Y_0(u)\,du,
\]
and the \(Y_0\) Mellin formula
\[
\int_0^\infty u^{s-1}Y_0(u)\,du
=-\frac{2^{s-1}}{\pi}\Gamma\!\left(\frac{s}{2}\right)^2\cos\!\left(\frac{\pi s}{2}\right)
\tag{5.2}
\]
with \(s=2+2\lambda\) gives
\[
\widehat{C^{D=2}_\lambda}(M,0)
=-2\pi\left[-\frac{2^{s-1}}{\pi}\Gamma\!\left(\frac{s}{2}\right)^2\cos\!\left(\frac{\pi s}{2}\right)\right]
=2^s\Gamma\!\left(\frac{s}{2}\right)^2\cos\!\left(\frac{\pi s}{2}\right).
\]
Since \(s/2=1+\lambda\) and \(\cos(\pi(1+\lambda))=-\cos(\pi\lambda)\), this equals \(-2^{2+2\lambda}\Gamma(1+\lambda)^2\cos(\pi\lambda)\), which is (5.1).

**Theorem 3 (2D classification).** Let \(C\in L^1_{\rm loc}(\mathbb R^{1,1})\) be nonzero, real, even, Lorentz invariant, supported in the causal cone, and homogeneous of degree \(2\lambda\). Then \(C\) is positive definite if and only if
\[
C=c\,C^{D=2}_\lambda,\qquad c>0,\qquad \lambda\in(-1,-\tfrac12].
\tag{5.3}
\]
In particular, at \(\lambda=-\tfrac12\),
\[
C^{D=2}_{-1/2}(t,x)=(t^2-x^2)_+^{-1/2},\qquad
\widehat{C^{D=2}_{-1/2}}(p)=2\pi\,\theta(p^2)\,(p^2)^{-1/2}.
\tag{5.4}
\]
This kernel is locally integrable, pointwise nonnegative, nonlocal (supported on the whole closed timelike cone), Lorentz covariant, causal, and positive definite.

**Proof.**
Uniqueness is Lemma 1 in \(D=2\). Local integrability near the light cone requires \(\lambda>-1\). For \(\widehat C\) to be a locally finite measure near the momentum light cone \(p^2=0\) in 2D requires \(1+\lambda<1\), i.e. \(\lambda<0\) (near \(p=0\) the same condition suffices). Since \(2^{2+2\lambda}\Gamma(1+\lambda)^2>0\), positivity requires \(c>0\) and \(-\cos(\pi\lambda)\ge0\), i.e. \(\cos(\pi\lambda)\le0\). On \((-1,0)\) this is exactly \((-1,-\tfrac12]\). Conversely these conditions give nonnegative locally integrable tempered densities on both momentum cones (or only on the spacelike one at \(\lambda=-\tfrac12\)), hence a positive measure. \(\square\)

Thus the answer to "can a nonlocal fractional kernel be both Lorentz covariant and causal?" is dimension-dependent: **yes in 2D** (the explicit Riesz family (5.3)), **no for honest homogeneous kernels in 4D** (Corollary 2.1), while in 4D only singular Riesz finite parts (4.1) survive.

---

## 6. Fractional d'Alembertian multipliers, retarded kernels, and symmetrized kernels

### 6.1 Homogeneous powers of \(p^2\) are ruled out in 4D

Consider a homogeneous Lorentz-invariant kernel whose Fourier transform is a single power of \(p^2\) on both cones,
\[
\widehat T_\alpha(p)=\gamma\,|p^2|^{-\alpha}\qquad(\alpha>0,\ \gamma\ne0),
\tag{6.1}
\]
with the distributional analytic continuation at \(p^2=0\) understood. Since \(|p^2|^{-\alpha}\) is homogeneous of degree \(-2\alpha\) as a function of \(p\), the inverse Fourier transform \(T_\alpha\) is homogeneous in \(x\) of degree \(2\lambda\) with
\[
-4-2\lambda=-2\alpha,\qquad\text{i.e.}\qquad \lambda=\alpha-2.
\tag{6.2}
\]

**Corollary 4 (no fractional d'Alembertian multiplier is causal-positive in 4D).**
For no \(\alpha>0\) and \(\gamma\ne0\) is the distribution \(T_\alpha\) of (6.1) both supported in the closed causal cone \(K\) and positive definite.

**Proof.**
If \(T_\alpha\) (or any nonzero multiple) had both properties, then for noninteger \(\lambda=\alpha-2\) Theorem 2 would require \(\lambda<-1\) and the timelike-to-spacelike coefficient ratio of \(\widehat T_\alpha\) to equal \(\cos(\pi\lambda)\). But (6.1) has ratio \(1\) on both cones (the same \(\gamma\)), so \(\cos(\pi\lambda)=1\), which forces \(\lambda\in2\mathbb Z\), contradicting \(\lambda\notin\mathbb Z\). If \(\lambda=\alpha-2\) is an integer, then \(\alpha>0\) implies \(\alpha\in\mathbb Z_{>0}\) and \(\lambda=\alpha-2\ge-1\); this is ruled out because the momentum density \(|p^2|^{-(2+\lambda)}\) is not locally integrable at \(p^2=0\). Hence no \(\alpha>0,\gamma\ne0\) works. \(\square\)

In particular, the Euclidean-style fractional d'Alembertian \((-\Box)^{-\alpha}\) with constant multiplier on both cones, and any homogeneous fractional power of \(p^2\) with equal weights on timelike and spacelike momenta, cannot be a Lorentz-covariant causal positive-definite kernel. The causal kernels that do exist at the level of distributions are the Riesz finite parts of Theorem 2, whose multiplier ratio on the two cones is forced to be \(\cos(\pi\lambda)\) (or has one cone absent at half-integer endpoints). In 2D the analogous ratio condition is \(-\cos(\pi\lambda)\) and does admit honest kernels; this is another manifestation of the dimension-specific obstruction.

### 6.2 Retarded kernels and symmetrization

If \(G\) is a real homogeneous distribution supported in the future cone \(V_+\) (a one-sided/retarded kernel), only its symmetric part
\[
C_{\rm sym}(x)=\tfrac12\big(G(x)+G(-x)\big)
\]
enters the real quadratic form \(\langle G,\varphi*\widetilde\varphi\rangle\). Thus, if \(C_{\rm sym}\) is positive definite, homogeneous and locally integrable, Corollary 2.1 forces \(C_{\rm sym}=0\) in 4D; if \(C_{\rm sym}\) is allowed to be a noninteger homogeneous distribution, Theorem 2 applies and forces \(C_{\rm sym}=-cC_\lambda\) with \(\lambda\) in (4.1). The antisymmetric part \(G-C_{\rm sym}\) is unconstrained by positivity. In particular, if \(G\) is itself a locally integrable function supported in \(K\) (not necessarily even), then its symmetrization being positive definite forces \(G=0\) in 4D: \(C_{\rm sym}=0\) and an antisymmetric function supported in \(K\) vanishes almost everywhere because \(K\cap(-K)=\{0\}\).

A concrete check: the massless retarded fundamental solution \(G_{\rm ret}\) of the d'Alembertian in 4D has Fourier transform (up to a nonzero normalization constant)
\[
\widehat{G_{\rm ret}}(p)=\operatorname{PV}\frac{1}{p^2}+i\pi\,\operatorname{sgn}(p^0)\,\delta(p^2)
\]
(with our signature conventions; signs of the imaginary part depend on convention). Its symmetrization has Fourier transform proportional to \(\operatorname{PV}(1/p^2)\). This is not a positive measure: choosing a nonnegative smooth test function supported in a small ball where \(p^2>0\) gives a positive pairing with \(\operatorname{PV}(1/p^2)\), while choosing one supported in a small ball where \(p^2<0\) gives a negative pairing. Thus the retarded Green function cannot be made into a causal positive-definite covariance by symmetrization, and neither can its homogeneous fractional powers.

---

## 7. Verification performed

The deterministic script `verify.py` (Python 3 with `mpmath`) checks:

1. the algebraic signs of \(a(\lambda)=16\pi 2^{2\lambda}\Gamma(1+\lambda)\Gamma(2+\lambda)=(1+\lambda)\Gamma(1+\lambda)^2\cdot16\pi 2^{2\lambda}\), and the allowed interval characterization \(\{\lambda<-1,\ \lambda\notin\mathbb Z,\ \cos(\pi\lambda)\ge0\}\) against the union in (4.1);
2. the spacelike Fourier integral (3.4) by direct quadrature of \(\int_0^\infty r^{3+2\lambda}K_1(Kr)/(Kr)\,dr\) against the closed form (3.6) for several \(\lambda\in(-1,0)\) and \(K>0\), to relative error below \(10^{-10}\);
3. the timelike Fourier integral (3.7) in its convergent strip \((-1,-3/4)\) by direct oscillatory quadrature (with an asymptotic tail) against (3.11);
4. the exact Gaussian duality identity implied by (3.1) for a range of \(\lambda\) (including \(\lambda<-1\) and endpoint values) using the independent angular Beta/gamma expressions;
5. the endpoint \(\lambda=-\frac32\): exact constant \(a(-\frac32)=-4\pi^2\), \(\cos(-\frac32\pi)=0\), and the positive density \(4\pi^2\theta(p^2)(p^2)^{-1/2}\) of (4.3);
6. the 2D formulas (5.1)–(5.4), including the explicit kernel \(\lambda=-\tfrac12\) with \(\widehat C=2\pi\theta(p^2)(p^2)^{-1/2}\);
7. the fractional-multiplier no-go: for every tested \(\alpha>0\), the homogeneity exponent \(\lambda=\alpha-2\) either violates \(\lambda<-1\) or cannot satisfy \(\cos(\pi\lambda)=1\) without hitting an excluded integer;
8. the sign-changing feature of \(\operatorname{PV}(1/p^2)\) on spacelike versus timelike test functions.

The saved output ends with `ALL CHECKS PASSED`.

---

## 8. What is and is not claimed

**Established.** In 4D, a complete classification of nonzero real even Lorentz-invariant homogeneous distributions (noninteger degree) supported in the closed causal cone and positive definite; the nonexistence of nonzero locally integrable homogeneous examples in 4D; the exact Fourier transform (3.1) with constants; the 2D contrast and explicit honest nonlocal kernels; the fractional-multiplier no-go.

**Not claimed.** (i) A classification of arbitrary **non-homogeneous** causal kernels (positive superpositions of the Riesz kernels of Theorem 2, and in 2D of (5.3), are certainly positive definite, but we do not classify all non-homogeneous functions). (ii) Curved-background versions or finite-temperature generalizations. (iii) Any statement about interacting quantum fields or a fundamental stochastic-gravity completion. (iv) Integer-exponent finite-part distributions are only partly discussed; the no-go of Corollary 2.1 and the classification of Theorem 2 do not rely on them. No priority claim is made.
