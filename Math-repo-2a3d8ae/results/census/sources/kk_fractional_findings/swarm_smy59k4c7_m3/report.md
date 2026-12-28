# Fractional Kaluza--Klein monopole: exact flux law, Bianchi obstruction, and sharp tail thresholds

Member `m3`, swarm `smy59k4c7`.

## 1. Statement and setup

Let \(A_s:=(-\Delta)^s\) on \(\mathbb R^3\), \(0<s<3/2\), be the positive fractional Laplacian with Fourier multiplier
\[
\widehat{A_s f}(\xi)=|\xi|^{2s}\widehat f(\xi),\qquad
\widehat f(\xi)=\int_{\mathbb R^3}e^{-i\xi\cdot x}f(x)\,d^3x.
\]
At \(s=1\), \(A_1=-\Delta\) is the ordinary positive Laplacian. Put
\[
\nu:=3-2s\in(0,3),\qquad
K_s:=\frac{2^{2s}\pi^{3/2}\Gamma(s)}{\Gamma(\nu/2)}>0,
\]
and
\[
\Lambda_s:=\frac{4\pi\nu}{K_s}
=\frac{2^{\,3-2s}\,\Gamma\!\left(\frac{5-2s}{2}\right)}
       {\sqrt{\pi}\,\Gamma(s)}>0.
\tag{1.1}
\]

The ordinary Kaluza--Klein monopole in its transverse \(\mathbb R^3\) is described by a harmonic potential \(H=1+u\), \(-\Delta u=Q\delta_0\), with \(H=1+N/r\), \(Q=4\pi N\), and a connection one-form whose curvature is \(\mathcal F=*\,du\). Away from the nut, \(d\mathcal F=0\), and the flux through \(S^2_r\) is the radius-independent integer \(-4\pi N\).

We study the replacement \(-\Delta\rightsquigarrow A_s\) in this transverse equation. For \(Q\ne0\), let \(u_s\) be the decaying tempered solution of
\[
A_s u_s=Q\,\delta_0,\qquad H_s:=1+u_s .
\tag{1.2}
\]
As recalled in Section 2, the archived Riesz-kernel result gives
\[
u_s(x)=\frac{Q}{K_s}\,|x|^{-\nu}
=\frac{Q}{K_s}\,r^{\,2s-3}.
\tag{1.3}
\]
Define on \(\mathbb R^3\setminus\{0\}\) the 2-form
\[
\mathcal F_s:=*\,d u_s=*\,dH_s .
\tag{1.4}
\]

### Main theorem

**Theorem 1 (fractional KK-monopole flux and Bianchi obstruction).**
Fix \(0<s<3/2\), \(Q\ne0\), and let \(u_s\) and \(\mathcal F_s\) be given by (1.2)--(1.4).

1. **Exact flux law.** For every \(r>0\), with the standard orientation of \(S_r^2\),
   \[
   \Phi_s(r):=\int_{S_r^2}\mathcal F_s
   =\frac{4\pi Q}{K_s}\,\nu(2s-3)\,r^{2s-2}
   =-Q\,\Lambda_s\,r^{2s-2}.
   \tag{1.5}
   \]
   Equivalently, \(\Phi_s(r)=-Q\Lambda_s r^{1-\nu}\). In particular,
   \[
   \Phi_s'(r)=-Q\Lambda_s(2s-2)\,r^{2s-3},
   \tag{1.6}
   \]
   so the flux is independent of \(r\) if and only if \(s=1\). At \(s=1\), \(\Lambda_1=1\) and \(\Phi_1(r)=-Q\) for all \(r>0\).

2. **Local closedness obstruction.** On \(\mathbb R^3\setminus\{0\}\),
   \[
   d\mathcal F_s=(\Delta u_s)\,d^3x
   =\frac{Q}{K_s}\,\nu(\nu-1)\,r^{-\nu-2}\,d^3x .
   \tag{1.7}
   \]
   Hence, for \(0<s<3/2\) and \(Q\ne0\),
   \[
   d\mathcal F_s=0\quad\text{on }\mathbb R^3\setminus\{0\}
   \quad\Longleftrightarrow\quad s=1.
   \tag{1.8}
   \]
   For \(s\ne1\), \(d\mathcal F_s\) is nonzero at every point of \(\mathbb R^3\setminus\{0\}\). Consequently there is no \(C^1\) one-form \(B\) on any nonempty open subset of \(\mathbb R^3\setminus\{0\}\) with \(dB=\mathcal F_s\); in particular, \(\mathcal F_s\) cannot be a KK circle-bundle curvature away from the nut.

3. **Charge-quantization obstruction.** In the standard KK normalization of the archived monopole, a closed curvature with flux \(-4\pi N\) has \((4\pi)^{-1}\int_{S^2}F=-N\), and flux quantization requires \(N\in\mathbb Z\).
   - At \(s=1\) and \(Q=4\pi N\), \(H_1=1+N/r\) and \(B=N\cos\theta\,d\phi\) (on the standard hemisphere patches) satisfies \(dB=\mathcal F_1\); the flux is \(-4\pi N\), so the usual integer charge is recovered.
   - For \(s\ne1\), no radius-independent flux exists: for \(0<s<1\), \(|\Phi_s(r)|\to\infty\) as \(r\downarrow0\) and \(\Phi_s(r)\to0\) as \(r\to\infty\); for \(1<s<3/2\), \(\Phi_s(r)\to0\) as \(r\downarrow0\) and \(|\Phi_s(r)|\to\infty\) as \(r\to\infty\). Thus \(\mathcal F_s\) cannot define a topological \(S^1\)-bundle charge or a radius-independent integer flux in this family. Quantizing the flux at one chosen radius merely fixes \(Q\) in terms of that radius and does not cure the failure for other radii.

4. **Weighted Gauss identity.** Although ordinary closedness fails, the radial weight \(r^{\nu-1}\) restores a constant Gauss-type integral:
   \[
   -r^{\nu-1}\Phi_s(r)=Q\,\Lambda_s
   \qquad(r>0).
   \tag{1.9}
   \]
   This is a non-geometric radius-dependent weight, not the integral of a 2-form over homologous spheres, so it does not define a Chern class.

**Theorem 2 (exact exterior tails and sharp convergence thresholds).**
Let \(0<s<3/2\), \(\nu=3-2s\), \(Q\ne0\), and let \(u_s\) be (1.3). For any cutoff \(R>0\), define the exterior integrals over \(r>R\).

1. **Potential \(L^2\) tail.** For \(s<3/4\) (equivalently \(\nu>3/2\)),
   \[
   \int_{r>R}|u_s|^2\,d^3x
   =\frac{4\pi Q^2}{K_s^2}\,
     \frac{R^{\,3-2\nu}}{2\nu-3}
   =\frac{4\pi Q^2}{K_s^2}\,
     \frac{R^{\,4s-3}}{3-4s}.
   \tag{1.10}
   \]
   This tail converges at infinity if and only if \(s<3/4\). At \(s=3/4\) it diverges logarithmically, and for \(s>3/4\) it diverges as a positive power. Whenever defined, it diverges as \(R\downarrow0\).

2. **Ordinary gradient (Dirichlet) tail.** For \(s<5/4\) (equivalently \(\nu>1/2\)),
   \[
   \int_{r>R}|\nabla u_s|^2\,d^3x
   =\frac{4\pi Q^2\nu^2}{K_s^2}\,
     \frac{R^{\,1-2\nu}}{2\nu-1}
   =\frac{4\pi Q^2\nu^2}{K_s^2}\,
     \frac{R^{\,4s-5}}{5-4s}.
   \tag{1.11}
   \]
   This tail converges at infinity if and only if \(s<5/4\). At \(s=5/4\) it diverges logarithmically, and for \(s>5/4\) it diverges as a positive power. Whenever defined, it diverges as \(R\downarrow0\). In particular, for the physical fractional range \(0<s<1\), the ordinary gradient tail is finite at infinity and diverges at the point core.

3. **Fractional \(H^s\) tail.** Let \(w_s:=(-\Delta)^{s/2}u_s\). Then
   \[
   w_s(x)=\frac{Q}{K_{s/2}}\,|x|^{s-3},
   \tag{1.12}
   \]
   and for every \(0<s<3/2\),
   \[
   \int_{r>R}|w_s|^2\,d^3x
   =\frac{4\pi Q^2}{K_{s/2}^2}\,
     \frac{R^{-\nu}}{\nu}
   =\frac{4\pi Q^2}{K_{s/2}^2}\,
     \frac{R^{\,2s-3}}{3-2s}.
   \tag{1.13}
   \]
   The fractional tail converges at infinity precisely on the whole range \(0<s<3/2\) (and not at \(s=3/2\), where the exponent becomes critical), and diverges as \(R\downarrow0\) for every \(s\) in the range.

At \(s=1\) these formulae reduce to the standard \(1/r\) potential:
\[
K_1=4\pi,\quad \Lambda_1=1,\quad
\int_{r>R}|\nabla u_1|^2\,d^3x=\frac{Q^2}{4\pi R},
\quad
\int_{r>R}|(-\Delta)^{1/2}u_1|^2\,d^3x=\frac{Q^2}{\pi^3R},
\tag{1.14}
\]
while \(\Phi_1=-Q\), as required.

## 2. Archived input and the fractional profile

The \(n=3\) Riesz formula is an archived input: `results/fractional_calculus_verified_theorems.tex`, Lemma 3.1 and Proposition 3.2, states for \(0<s<1\) that
\[
(-\Delta)^s|x|^{-(3-2s)}=K_s\delta_0,\qquad
K_s=\frac{2^{2s}\pi^{3/2}\Gamma(s)}
          {\Gamma((3-2s)/2)}.
\tag{2.1}
\]
The same formula extends immediately to \(0<s<3/2\), where \(\nu=3-2s\in(0,3)\), \(\Gamma(\nu/2)>0\), and \(|x|^{-\nu}\) is locally integrable near \(0\) and decays at infinity. For completeness, one verification is the Fourier transform identity, valid in \(\mathcal S'(\mathbb R^3)\) for \(0<\nu<3\),
\[
\mathcal F(|x|^{-\nu})(\xi)
=2^{3-\nu}\pi^{3/2}
\frac{\Gamma((3-\nu)/2)}{\Gamma(\nu/2)}\,|\xi|^{\nu-3}.
\]
With \(\nu=3-2s\), the prefactor is exactly \(K_s\), so multiplying by \(|\xi|^{2s}\) gives \(1=\widehat{\delta_0}\). Thus
\[
A_s\left(\frac{1}{K_s}|x|^{-\nu}\right)=\delta_0.
\]
Equivalently, the heat-semigroup integral gives, for \(r>0\),
\[
\frac{1}{K_s}r^{-\nu}
=\frac{1}{\Gamma(s)}\int_0^\infty t^{s-1}(4\pi t)^{-3/2}
 e^{-r^2/(4t)}\,dt,
\]
which after setting \(y=r^2/(4t)\) evaluates to
\[
\frac{\Gamma(3/2-s)}{2^{2s}\pi^{3/2}\Gamma(s)}\,r^{\,2s-3}
=\frac{1}{K_s}r^{-\nu}.
\]
Therefore \(u_s=Q K_s^{-1}|x|^{-\nu}\) solves (1.2). Uniqueness in the class of tempered solutions tending to zero at infinity follows as usual: if \(A_s w=0\) in \(\mathcal S'(\mathbb R^3)\), then \(|\xi|^{2s}\widehat w=0\), so \(\operatorname{supp}\widehat w\subseteq\{0\}\) and \(w\) is a polynomial; \(w(x)\to0\) forces \(w=0\). Hence (1.3) is the unique decaying tempered profile. No novelty is claimed for (1.3) or (2.1); they are the archived/classical input on which the new flux and energy results are built.

## 3. Proof of Theorem 1

### 3.1 Flux and exterior derivative

Write \(r=|x|\) and \(u_s=f(r)\) with
\[
f(r)=\frac{Q}{K_s}r^{-\nu},\qquad \nu=3-2s.
\]
In spherical coordinates with Euclidean volume \(d^3x=r^2\sin\theta\,dr\wedge d\theta\wedge d\phi\), one has \(df=f'(r)\,dr\) and
\[
*df=f'(r)\,r^2\sin\theta\,d\theta\wedge d\phi.
\]
Since
\[
f'(r)=-\frac{Q\nu}{K_s}\,r^{-\nu-1},
\]
we obtain
\[
\mathcal F_s=*df
=-\frac{Q\nu}{K_s}\,r^{1-\nu}\sin\theta\,d\theta\wedge d\phi .
\]
Integrating over \(S_r^2\),
\[
\Phi_s(r)
=\int_{S_r^2}\mathcal F_s
=-\frac{Q\nu}{K_s}\,r^{1-\nu}\,4\pi
=-Q\,\frac{4\pi\nu}{K_s}\,r^{1-\nu}
=-Q\Lambda_s r^{2s-2},
\]
which is (1.5). Differentiating gives (1.6). Because \(\nu\in(0,3)\) and \(Q\ne0\), the factor \(2s-2\) vanishes precisely at \(s=1\). This proves the flux-constancy assertion. At \(s=1\), \(\nu=1\), \(K_1=4\pi\), so \(\Lambda_1=4\pi/(4\pi)=1\).

Next, in Cartesian divergence form, the radial Laplacian is
\[
\Delta f=f''+\frac{2}{r}f'
=\frac{Q}{K_s}\nu(\nu-1)r^{-\nu-2}.
\tag{3.1}
\]
Indeed, \(f'=-\nu(Q/K_s)r^{-\nu-1}\) and
\(f''=\nu(\nu+1)(Q/K_s)r^{-\nu-2}\), so adding \(2f'/r\) gives \(\nu[(\nu+1)-2]=\nu(\nu-1)\).

For a radial 2-form \(\mathcal F_s=-({Q\nu}/{K_s})r^{1-\nu}\sin\theta\,d\theta\wedge d\phi\), direct exterior differentiation gives
\[
d\mathcal F_s
=-\frac{Q\nu}{K_s}(1-\nu)r^{-\nu}
   \sin\theta\,dr\wedge d\theta\wedge d\phi
=\frac{Q\nu(\nu-1)}{K_s}r^{-\nu}
   \sin\theta\,dr\wedge d\theta\wedge d\phi .
\]
Since \(d^3x=r^2\sin\theta\,dr\wedge d\theta\wedge d\phi\), this is
\[
d\mathcal F_s
=\frac{Q\nu(\nu-1)}{K_s}r^{-\nu-2}d^3x
=(\Delta f)\,d^3x,
\]
which proves (1.7). For \(0<s<3/2\) we have \(\nu>0\), so \(\nu\ne0\). The scalar coefficient \(\nu(\nu-1)\) vanishes iff \(\nu=1\), i.e. \(s=1\). Since \(Q\ne0\), this proves (1.8).

If a \(C^1\) one-form \(B\) satisfied \(dB=\mathcal F_s\) on an open set, then \(d\mathcal F_s=d^2B=0\) there. For \(s\ne1\), (1.7) is nonzero at every point of \(\mathbb R^3\setminus\{0\}\), so no such \(B\) exists even locally. This is the required Bianchi obstruction.

### 3.2 Charge quantization and the \(s=1\) recovery

At \(s=1\), \(\nu=1\), \(K_1=4\pi\), and
\[
f(r)=\frac{Q}{4\pi r}.
\]
With \(Q=4\pi N\), this is \(f=N/r\), \(H_1=1+N/r\). Put
\[
B=N\cos\theta\,d\phi
\]
on the usual hemisphere charts of \(S^2\) (with the standard gluing). Then
\[
dB=-N\sin\theta\,d\theta\wedge d\phi
=*\,d(N/r)=\mathcal F_1,
\]
and
\[
\Phi_1(r)=\int_{S_r^2}\mathcal F_1
=-4\pi N=-Q,
\qquad
\frac{1}{4\pi}\int_{S^2}\mathcal F_1=-N .
\]
This is exactly the archived KK-monopole normalization; integer \(N\) is the usual flux-quantization condition.

For \(s\ne1\), (1.5) gives \(|\Phi_s(r)|=|Q|\Lambda_s r^{2s-2}\). If \(0<s<1\), then \(2s-2<0\), so \(|\Phi_s(r)|\to\infty\) as \(r\downarrow0\) and \(|\Phi_s(r)|\to0\) as \(r\to\infty\). If \(1<s<3/2\), then \(2s-2>0\), so \(|\Phi_s(r)|\to0\) as \(r\downarrow0\) and \(|\Phi_s(r)|\to\infty\) as \(r\to\infty\). Together with the local failure \(d\mathcal F_s\ne0\), this proves that \(\mathcal F_s\) cannot be a closed integer-period curvature on any annulus, and hence cannot define a quantized bundle charge. Formula (1.9) follows immediately from (1.5): \(-r^{\nu-1}(-Q\Lambda_s r^{1-\nu})=Q\Lambda_s\). It depends explicitly on the chosen radius \(r\), so it is not a cohomological invariant.

## 4. Proof of Theorem 2

All integrals are elementary once (1.3), (3.1), and (1.12) are inserted.

### 4.1 Potential \(L^2\) tail

Since \(u_s^2=(Q^2/K_s^2)r^{-2\nu}\) and \(d^3x=4\pi r^2\,dr\),
\[
\int_{r>R}|u_s|^2\,d^3x
=\frac{4\pi Q^2}{K_s^2}\int_R^\infty r^{2-2\nu}\,dr.
\]
The exponent \(2-2\nu\) is less than \(-1\) precisely when \(\nu>3/2\), i.e. \(3-2s>3/2\), i.e. \(s<3/4\). In that case
\[
\int_R^\infty r^{2-2\nu}\,dr
=\frac{R^{3-2\nu}}{2\nu-3},
\]
giving (1.10). At \(\nu=3/2\) (\(s=3/4\)), the integrand is \(r^{-1}\), so the integral is \(\log(\infty/R)=+\infty\). For \(\nu<3/2\), the exponent is at least \(-1\) with positive tail divergence. When \(\nu>3/2\), the exponent \(3-2\nu<0\), so the displayed expression tends to \(+\infty\) as \(R\downarrow0\).

### 4.2 Ordinary gradient tail

From (3.1) and \(\nu>0\),
\[
|\nabla u_s|^2=|f'(r)|^2
=\frac{Q^2\nu^2}{K_s^2}r^{-2\nu-2}.
\]
Hence
\[
\int_{r>R}|\nabla u_s|^2\,d^3x
=\frac{4\pi Q^2\nu^2}{K_s^2}
\int_R^\infty r^{-2\nu}\,dr.
\]
Convergence at infinity requires \(2\nu>1\), i.e. \(\nu>1/2\), i.e. \(s<5/4\). Then
\[
\int_R^\infty r^{-2\nu}\,dr
=\frac{R^{1-2\nu}}{2\nu-1},
\]
which gives (1.11). At \(\nu=1/2\) (\(s=5/4\)) the integrand is again \(r^{-1}\), so the tail diverges logarithmically; for \(\nu<1/2\) it diverges as a positive power. When \(\nu>1/2\), the expression diverges as \(R\downarrow0\) because \(1-2\nu<0\).

### 4.3 Fractional \(H^s\) tail

By definition,
\[
w_s:=(-\Delta)^{s/2}u_s=A_{s/2}u_s.
\]
Using the fundamental solution (2.1) with parameter \(s/2\), whose Riesz exponent is \(3-2(s/2)=3-s\), we have
\[
A_{s/2}\left(\frac{1}{K_{s/2}}|x|^{-(3-s)}\right)=\delta_0.
\]
Therefore, since \(A_{s/2}A_s=A_s A_{s/2}=A_{3s/2}\) and
\(A_{s/2}^{\,2}=A_s\),
\[
w_s=A_{s/2}\bigl(Q A_s^{-1}\delta_0\bigr)
=Q A_{s/2}^{-1}\delta_0
=\frac{Q}{K_{s/2}}|x|^{s-3},
\]
which proves (1.12). Consequently,
\[
\int_{r>R}|w_s|^2\,d^3x
=\frac{4\pi Q^2}{K_{s/2}^2}
\int_R^\infty r^{2s-4}\,dr.
\]
Since \(2s-4=-(3-2s)-1=-\nu-1\), convergence at infinity holds iff \(\nu>0\), i.e. \(s<3/2\), which is the whole range of Theorem 1. Then
\[
\int_R^\infty r^{-\nu-1}\,dr
=\frac{R^{-\nu}}{\nu},
\]
giving (1.13). At \(s=3/2\) (\(\nu=0\)) the exponent is \(-1\) and the tail would diverge logarithmically; at the other end, \(R^{-\nu}\to+\infty\) as \(R\downarrow0\) for every \(\nu>0\). At \(s=1\), \(K_{1/2}=2\pi^2\), so \(4\pi Q^2/K_{1/2}^2=4\pi Q^2/(4\pi^4)=Q^2/\pi^3\), giving the second formula in (1.14).

## 5. Scope, limitations, and relation to archived work

- **What is proved.** The theorem concerns the scalar fractional Poisson equation in transverse \(\mathbb R^3\) for the pure Riesz operator \((-\Delta)^s\), \(0<s<3/2\). It gives exact constants, the exact radius-dependent Monopole flux, a pointwise Bianchi obstruction for \(s\ne1\), the failure of radius-independent flux quantization in this family, a weighted Gauss identity, and exact exterior tail norms with sharp thresholds \(s<3/4\), \(s<5/4\), and \(s<3/2\).

- **What is not claimed.** No claim is made that the fractional profile solves five-dimensional Einstein equations, is Ricci-flat, or arises from a local covariant gravitational action. Only the transverse KK monopole equation is replaced, as in the candidate direction. The analysis does not cover non-Riesz fractional operators (Caputo, restricted Dirichlet, tempered, or spectral fractional Laplacians on bounded domains); those can have different core and far-field behavior. The point source at \(r=0\) is singular; all energy integrals are exterior tails for \(r>R\) and diverge as \(R\downarrow0\) unless the source is smeared. Charge quantization is obstructed within the class of connections satisfying the ordinary Bianchi identity \(dF=0\) and homological flux invariance; a nonlocal model that deliberately abandons \(dF=0\) or assigns charge at a fixed radius is outside this obstruction theorem. Beyond \(s=3/2\), where \(3-2s\le0\), the decaying profile no longer exists in this homogeneous form and is not analyzed here.

- **Relation to archived work.** The standard \(s=1\) KK monopole conventions, the transverse harmonic potential, and the flux normalization \((4\pi)^{-1}\int F=-N\) are taken from `results/kk_paper_classical.tex` and `results/kk_paper_quantum.tex`. The fractional \(n=3\) Riesz kernel and its exponent \(3-2s\) are archived in `results/fractional_calculus_verified_theorems.tex` (Part IV, Lemma 3.1 and Proposition 3.2); that same archive studies conformal ADM mass and explicitly notes the far-field/mass threshold at \(s=1\). Those ADM results are not re-proved here. The present report uses that profile as input and adds the KK connection/flux calculation, the local \(d\mathcal F_s\) obstruction, the weighted Gauss identity, and the exterior norm thresholds. No literature-priority claim is made.

## 6. Deterministic verification

`verify.py` uses 60-digit `mpmath` arithmetic and `sympy` symbolic differentiation. It checks:
1. the archived/classical Riesz normalization \(K_s\), including \(K_1=4\pi\), \(K_{1/2}=2\pi^2\), and an independent heat-semigroup quadrature;
2. the closed gamma form of \(\Lambda_s\) and \(\Lambda_1=1,\ \Lambda_{1/2}=4/\pi\);
3. numerical differentiation of the profile, the flux formula (1.5), the radial Laplacian (3.1), and the identity \(d\Phi_s/dr=4\pi r^2\Delta u_s\);
4. flux constancy at \(s=1\) and non-constancy at \(s\ne1\), plus the weighted Gauss identity;
5. the \(s=1\) KK normalization \(\Phi_1=-4\pi N\);
6. numerical quadrature of all three exterior tail formulae (1.10), (1.11), (1.13) and the threshold exponents;
7. symbolic simplification of the radial Laplacian and the exterior-derivative obstruction.

The saved output is `verify_output.txt`; it ends with `ALL CHECKS PASSED`.
