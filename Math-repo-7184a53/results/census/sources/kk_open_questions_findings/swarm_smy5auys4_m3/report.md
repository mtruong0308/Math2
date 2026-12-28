# Planar twisted 5D null-KK vacua: complete classification, exact curvature, and Newton–Cartan torsion dictionary

Member **m3** (swarm `smy5auys4`, direction `d5`, Cluster A / roadmap item **A2**).

All new symbolic and numerical checks are in `verify.py`; the deterministic output is `verify_output.txt` and ends in `ALL CHECKS PASSED` (42 checks).

---

## 0. Result at a glance

For the planar-warped five-dimensional metrics (coordinates \(r>0\), \(u,v,x,y\in\mathbb R\), signature \((-,+,+,+,+)\))

\[
\boxed{\;
ds^2_\pm=dr^2+r^{2p_\pm}(dx^2+dy^2)+2r^{q_\pm}\,du\,dv,
\qquad
p_\pm=\frac{1\pm\sqrt3}{4},\quad
q_\pm=1-2p_\pm=\frac{1\mp\sqrt3}{2},
\;}
\tag{1}
\]

we prove:

* **Complete classification in the planar-warped ansatz.** A smooth metric
  \[
  ds^2=dr^2+a(r)^2(dx^2+dy^2)+2w(r)\,du\,dv,\qquad a(r)>0,\ w(r)>0,
  \tag{2}
  \]
  on an interval \(I\subset\mathbb R\) is Ricci-flat if and only if either \(a,w\) are constant (locally flat) or, on one side of a point \(r_0\), with \(\rho=|r-r_0|>0\) and positive constants \(A,W\) absorbable by coordinate rescalings, \(a=A\rho^{p_\pm}\), \(w=W\rho^{1-2p_\pm}\). Thus (1) gives the only non-flat local Ricci-flat members of (2), up to isometry and the discrete choice \(p_\pm\).
* **Non-pp-wave, non-VSI geometry.** For both roots, \(R_{AB}=0\), the metric is smooth on \(r>0\), \(\partial_u,\partial_v\) are null Killing vectors, \(\nabla(\partial_v)\neq0\), and the Kretschmann scalar is
  \[
  K:=R_{ABCD}R^{ABCD}=\frac{15}{8\,r^4}\neq0 .
  \tag{3}
  \]
  Hence the family is not in the vacuum pp-wave/VSI sector and not in the archived zero-torsion Bargmann gauge.
* **Explicit Newton–Cartan torsion dictionary and boundary flux.** Reducing along \(k=\partial_v\), the absolute-time one-form is \(\tau=w(r)\,du=r^{q_\pm}du\). It is normal (\(\tau\wedge d\tau=0\)) but non-exact (\(d\tau=w' dr\wedge du\neq0\)). In the archived conventions of Bergshoeff et al. the torsion components are
  \[
  \tau_{ab}=0,\qquad
  \tau_0{}^1=\frac{p_\pm-\tfrac12}{r}\neq0,\qquad
  \tau_0{}^2=\tau_0{}^3=0 .
  \tag{4}
  \]
  This is the **twistless-torsional** branch \(\tau_{ab}=0,\ \tau_{0a}\neq0\). Nevertheless the flat-null-Ricci identity is satisfied pointwise:
  \[
  \widehat R_{++}=0,\qquad
  D_a\tau_0{}^a=2\tau_0{}^a\tau_{0a}=\frac{(2p_\pm-1)^2}{2r^2},\qquad
  \widehat R_{+-}=-D_a\tau_0{}^a+2\tau_0{}^a\tau_{0a}=0 .
  \tag{5}
  \]
  On the toroidal quotient \(x,y\in S^1_L\) the boundary flux through \(r=R\) is nonzero:
  \[
  Q(R)=\int_{T^2_R}\tau_0\!\cdot n\,dA
      =L^2\left(p_\pm-\tfrac12\right)R^{2p_\pm-1}\neq0,
  \qquad
  Q'(R)=L^2\,2|\tau_0|^2\sqrt h\, .
  \tag{6}
  \]
  This is exactly the boundary-flux loophole that prevents integrating (5) to \(\tau_0^a=0\) on a compact or decaying slice.
* **General formula in the \(H=0\), \(u\)-independent twisted sector.** For any metric \(ds^2=g_{ij}(x)dx^idx^j+2\Omega(x)du\,dv\) with \(k=\partial_v\), one has \(\tau_{ab}=0\), \(\tau_0{}^a=-\tfrac12 e^j{}_a\partial_j\ln\Omega\), and
  \[
  D_a\tau_0{}^a=-\frac12\Delta_g\ln\Omega,\qquad
  \widehat R_{+-}=\frac{\Delta_g\Omega}{2\Omega}.
  \tag{6a}
  \]
  Thus \(\Delta_g\Omega=0\) is exactly the pointwise null-Ricci equation \(\widehat R_{+-}=0\), with flux \(Q=-\tfrac12\int\partial_n\ln\Omega\,dA\); this gives the complete torsion dictionary for the archived \(H=0\), \(u\)-independent Branch II, of which (1) is a planar instance (proved in §5.4).

**Relation to archives (short).** The existence of a twisted Branch II in vacuum null reduction was already established in the archived chapter `results/kk_findings/kkhd7_null_kk/` (explicit Dautcourt \(\times\mathbb R\) and a spherically symmetric 5D solution). The archived `kkhd7_null_kk` report explicitly left the **Newton–Cartan torsion dictionary** open (§6 item 4), and the archived `d8_null_kk` report left torsionful/non-exact-\(\tau\) vacua and boundary flux open (Q1 caveat, roadmap A2). The present result provides a new planar explicit family, its complete classification in the ansatz (2), its exact closed-form Kretschmann scalar, and the torsion dictionary (4)–(6); it does not claim the twisted branch itself as new.

---

## 1. Setup and the precise archived gap

The archived null-KK report `results/kk_findings/d8_null_kk/report.md` proves local pp-wave rigidity **in the zero-torsion branch** with exact absolute time \(\tau=du\). Its caveat (§3.2 and §5.2) states that on non-compact slices with nonzero boundary flux, or with non-exact \(\tau\), the torsionful branch is not excluded; the report did not construct such vacua. Roadmap item A2 asks to:

> construct solutions with nonzero boundary flux \(Q=\int\tau_0\cdot n\), or prove a no-go, find explicit torsionful vacua, and classify moduli.

The later archived chapter `results/kk_findings/kkhd7_null_kk/report.md` (Branch II) showed that a non-closed null one-form \(\xi_\flat=\Omega(x,u)\,du\) gives a genuine twisted branch, constructed explicit 4D/5D twisted solutions, and reduced the \(u\)-independent twisted equations to
\[
\Delta_g\Omega=0,\qquad
R^g_{ij}=\Omega^{-1}\nabla_i\nabla_j\Omega-\frac12\Omega^{-2}\nabla_i\Omega\nabla_j\Omega .
\tag{7}
\]
It left open, however, the precise map to the Bergshoeff–Chatzistavrakidis–Romano–Rosseel torsion components \(\tau_{ab},\tau_{0a}\) (§6 item 4 of that report), and did not classify planar-warped solutions.

Our family (1) is precisely a \(u\)-independent solution of (7) with planar symmetry:
\[
x^i=(r,x,y),\qquad
g_{ij}dx^idx^j=dr^2+a(r)^2(dx^2+dy^2),\qquad
\Omega(r)=w(r).
\tag{8}
\]
It is distinct from the spherically symmetric solution (3.6) of `kkhd7_null_kk`: its level sets \(r=\text{const}\) are flat tori/planes rather than 2-spheres. The verification script checks explicitly that (1) solves (7) for both roots.

---

## 2. Conventions for the null reduction

We use the archived conventions of Bergshoeff et al. (arXiv:1708.05414; TeX cached under `results/kk_findings/d8_null_kk/sources/tex_1708.05414/`). For a five-dimensional metric with null Killing vector \(\xi=\partial_v\), \(g_{vv}=0\), write \(g_{\mu v}=\tau_\mu\) (\(\mu=0,1,2,3\) in coordinates \((u,r,x,y)\)), and introduce
\[
\tau^\mu,\qquad e_\mu{}^a,\qquad e^\mu{}_a,\qquad m_\mu,
\]
with \(\tau^\mu\tau_\mu=1\), \(\tau^\mu e_\mu{}^a=0\), \(e^\mu{}_a e_\nu{}^a=\delta^\mu_\nu-\tau^\mu\tau_\nu\), and
\[
g_{\mu\nu}=e_\mu{}^a e_\nu{}^b\delta_{ab}-\tau_\mu m_\nu-\tau_\nu m_\mu,\qquad
g_{\mu v}=\tau_\mu,\qquad g_{vv}=0.
\tag{9}
\]
The torsion components are
\[
\tau_{\mu\nu}=\partial_{[\mu}\tau_{\nu]}
\equiv \tfrac12(\partial_\mu\tau_\nu-\partial_\nu\tau_\mu),
\qquad
\tau_{ab}=e^\mu{}_a e^\nu{}_b\tau_{\mu\nu},
\qquad
\tau_0{}^a=\tau^\mu e^\nu{}_a\tau_{\mu\nu},
\tag{10}
\]
where spatial flat indices \(a,b=1,2,3\) correspond to \(r,x,y\). The flat-index Ricci components are
\[
\widehat R_{++}=-\tau^{ab}\tau_{ab},\qquad
\widehat R_{+-}=-D_a\tau_0{}^a+2\tau_0{}^a\tau_{0a},
\tag{11}
\]
with the covariant derivative
\[
D_\mu\tau_0{}^a
=\partial_\mu\tau_0{}^a-\mathring\omega_\mu{}^{ab}\tau_{0b}
 +\mathring\omega_\mu{}^b\tau_b{}^a .
\tag{12}
\]
For our metrics \(m_\mu=0\), \(e_\mu{}^a\) has no \(u\)-component, \(\mathring\omega_\mu{}^a=0\) and \(\tau_b{}^a=0\).

---

## 3. Theorems

### Theorem 1 (classification in the planar-warped ansatz)

Let \(I\subset\mathbb R\) be a nonempty open interval, \(a,w\in C^\infty(I)\) with \(a>0,w>0\), and let \(g\) be (2) on \(I\times\mathbb R^4\). Then \(g\) is Ricci-flat if and only if either

1. \(a\) and \(w\) are constant (then \(g\) is locally isometric to five-dimensional Minkowski space), or
2. there exist \(r_0\in\mathbb R\), a choice of side of \(r_0\), and constants \(A,W>0\) such that on \(\rho=|r-r_0|>0\),
   \[
   a(\rho)=A\,\rho^{p_\pm},\qquad
   w(\rho)=W\,\rho^{1-2p_\pm},\qquad
   p_\pm=\frac{1\pm\sqrt3}{4}.
   \tag{13}
   \]
   After the coordinate rescalings \(X=Ax,\ Y=Ay,\ U=Wu\) and a translation of \(r\), these are exactly the two metrics (1) on \(r>0\). The only modulus is the discrete choice \(p_+\) or \(p_-\).

### Theorem 2 (geometry and torsion dictionary of the non-flat family)

For \(p=p_\pm,\ q=1-2p\) and the metric (1) on \(r>0\):

1. **Vacuum and regularity.** \(g\) is smooth real-analytic and Lorentzian of signature \((-,+,+,+,+)\); \(R_{AB}=0\). \(\partial_u\) and \(\partial_v\) are null Killing vectors. The Kretschmann scalar is (3), so \(r\to0^+\) is a curvature singularity and the metrics are not pp-wave/VSI. Moreover \(\nabla(\partial_v)\neq0\); explicitly \(\Gamma^v{}_{rv}=q/(2r)\neq0\).
2. **Null-reduction data.** Taking \(k=\partial_v\),
   \[
   \tau=w(r)\,du=r^q du
   \tag{14}
   \]
   satisfies \(\tau\wedge d\tau=0\) and \(d\tau=w'(r)\,dr\wedge du\neq0\). The frame
   \[
   \tau_\mu=(w,0,0,0),\qquad
   e^1=dr,\quad e^2=a\,dx,\quad e^3=a\,dy,\qquad m_\mu=0
   \tag{15}
   \]
   gives \(\tau_{ab}=0\) and (4).
3. **Pointwise null-Ricci identity and flux.** With the torsion-free spin connection determined by (15), (5) holds identically. On the toroidal quotient \(x,y\in S^1_L\) the flux (6) is nonzero for every \(R>0\) and both roots.
4. **Consistency with the archived reduction.** The data (8) solve (7) for both roots.

### Proposition 3 (general torsion dictionary in the \(H=0\), \(u\)-independent twisted sector)

For any smooth metric (27) on a three-dimensional base with \(\Omega>0\) and \(k=\partial_v\), the torsion components are \(\tau_{ab}=0\) and \(\tau_0{}^a=-\tfrac12 e^j{}_a\partial_j\ln\Omega\) (flat frame). The torsion-free spin connection has \(\mathring\omega_\mu{}^a=0\), and
\[
D_a\tau_0{}^a=-\frac12\Delta_g\ln\Omega,\qquad
\widehat R_{+-}=\frac{\Delta_g\Omega}{2\Omega}.
\]
Hence the archived twisted equation \(\Delta_g\Omega=0\) is equivalent to \(\widehat R_{+-}=0\) pointwise, with \(D_a\tau_0{}^a=2|\tau_0|^2\), and the boundary flux is \(Q=-\tfrac12\int\partial_n\ln\Omega\,dA\). On a compact slice without boundary this forces \(\Omega=\text{const}\).

---

## 4. Proof of Theorem 1

Direct symbolic computation in coordinates \((r,u,v,x,y)\) gives the only nonzero Christoffel/Ricci components of the generic metric (2):
\[
\begin{aligned}
R_{rr}&=-\frac{2aww''-a(w')^2+4w^2a''}{2aw^2},\\
R_{uv}&=-\frac{aw''+2a'w'}{2a},\\
R_{xx}&=R_{yy}=-\frac{awa''+aa'w'+w(a')^2}{w},
\end{aligned}
\tag{16}
\]
where prime denotes \(d/dr\); all other components vanish identically. (These identities are verified symbolically in `verify.py`, §1.)

Setting (16) to zero gives the system
\[
(a^2w')'=0,\qquad (aa'w)'=0,\qquad R_{rr}=0.
\tag{17}
\]
Indeed \(R_{uv}=0\iff (a^2w')'=0\), and \(R_{xx}=0\iff (aa''+a'^2+aa'w'/w)=0\iff (aa'w)'=0\).

**Case 1: \(a^2w'=0\).** Since \(a>0\), \(w'=0\), so \(w=w_0>0\). Then \((aa')'=0\), so \(aa'=B\). From \(R_{rr}=0\) and \(w'=0,w''=0\), one gets \(4w_0^2a''=0\), so \(a''=0\) and \(a'=A\) constant. Then \(aa'=A(Ar+D)=B\) forces \(A=0\), hence \(a=\text{const}\). The metric has constant coefficients, so all Christoffel symbols and the Riemann tensor vanish: locally flat.

**Case 2: \(a^2w'=C\neq0\).** Then \(w'=C/a^2\neq0\). From \((aa'w)'=0\), put \(aa'w=B\). If \(B=0\) then \(a'=0\), so \(a\) is constant and \(w'=C/a^2\) is a nonzero constant; then \(w''=0,a''=0\) and (16) gives \(R_{rr}=-(a(w')^2)/(2aw^2)\neq0\), a contradiction. Thus \(B\neq0\) and \(a'\neq0\).

Differentiating \(w=B/(aa')\) and using \(w'=C/a^2\) yields
\[
a'^2+aa''=-\frac{C}{B}a'^2
\quad\Longrightarrow\quad
aa''=\kappa a'^2,\qquad \kappa:=-\left(1+\frac{C}{B}\right).
\tag{18}
\]
Treating \(a'\) as a function of \(a\) (legitimate since \(a'\neq0\)) gives \(dv/v=\kappa\,da/a\), hence \(a'=K a^\kappa\) with \(K\neq0\).

* If \(\kappa=1\), then \(a=Ae^{Kr}\) and \(w=B/(aa')=W e^{-2Kr}\). Substitution in (16) gives \(R_{rr}=-4K^2\neq0\), so this branch is excluded.
* If \(\kappa\neq1\), integration gives \(a^{1-\kappa}=K(1-\kappa)(r-r_0)\). Set \(p=1/(1-\kappa)\neq0\). On one side of \(r_0\), with \(\rho=|r-r_0|>0\), \(a=A\rho^p\) with \(A>0\); then \(w=B/(aa')=W\rho^{1-2p}\) with \(W>0\).

Substitution into \(R_{rr}\) gives
\[
R_{rr}=-\frac{8p^2-4p-1}{2\rho^2},
\tag{19}
\]
so \(8p^2-4p-1=0\), whose roots are precisely \(p_\pm=(1\pm\sqrt3)/4\). The positive constants \(A,W\) are removed by \(X=Ax,Y=Ay,U=Wu,V=v\), and the shift \(r_0\) is a translation. This proves Theorem 1. \(\square\)

(Symbolic checks of the identities (16)–(19), the exclusion of \(\kappa=1\), and the flat branch are in `verify.py` §§1–3.)

---

## 5. Proof of Theorem 2

### 5.1 Vacuum, signature, symmetries, non-VSI

Ricci-flatness follows from Theorem 1. In coordinates \((r,u,v,x,y)\),
\[
\det g=-w^2a^4=-r^{4p+2q}<0,
\]
and the eigenvalues of the constant-coefficient fibre block are \(1,a^2,a^2,\pm w\), so the signature is \((-,+,+,+,+)\). Smoothness on \(r>0\) is immediate since \(p,q\in\mathbb R\). The metric is independent of \(u\) and \(v\) and \(g_{uu}=g_{vv}=0\), so \(\partial_u,\partial_v\) are null Killing vectors.

A direct symbolic Riemann computation gives, for \(a=r^p,\ w=r^q\),
\[
R_{ABCD}R^{ABCD}
=\frac{48p^4-64p^3+16p^2q^2+32p^2+3q^4-8q^3+8q^2}{4r^4}.
\tag{20}
\]
Putting \(q=1-2p\) gives \((160p^4-160p^3+56p^2-8p+3)/(4r^4)\), and at either root \(p_\pm\) the numerator equals \(15/2\), giving (3). Since vacuum pp-waves are VSI (all scalar polynomial curvature invariants vanish; the archived `d8_null_kk` report and its source arXiv:2407.18410), \(K\neq0\) proves the metrics are not pp-waves and not in the zero-torsion Bargmann gauge. Independently, in that gauge \(\Gamma^u_{AB}=0\) makes \(\partial_v\) covariantly constant, whereas here
\[
\Gamma^v{}_{rv}=\frac{q}{2r}\neq0,
\]
so \(\nabla(\partial_v)\neq0\).

### 5.2 Newton–Cartan torsion dictionary

For \(k=\partial_v\) we have \(g(k,\cdot)=w(r)\,du\), so in coordinates \((u,r,x,y)\) the independent NC fields in (9) are
\[
\tau_\mu=(w,0,0,0),\qquad
\tau^\mu=(1/w,0,0,0),
\]
\[
e_r{}^1=1,\quad e_x{}^2=a,\quad e_y{}^3=a,\qquad
e^r{}_1=1,\quad e^x{}_2=1/a,\quad e^y{}_3=1/a,\qquad m_\mu=0 .
\]
These satisfy (9): the four-dimensional quotient metric \(g_{\mu\nu}\) on \((u,r,x,y)\) is \(\operatorname{diag}(0,1,a^2,a^2)\), which equals \(e_\mu{}^a e_\nu{}^b\delta_{ab}\). The projective relations and metric reconstruction are checked in `verify.py` §6.

Since \(\tau=w(r)du\),
\[
d\tau=w'(r)\,dr\wedge du=q r^{q-1}dr\wedge du\neq0,
\qquad
\tau\wedge d\tau=0,
\tag{21}
\]
so the absolute time is hypersurface-orthogonal but not closed/exact. The only nonvanishing component of \(\tau_{\mu\nu}\) is \(\tau_{ur}=-w'/2\) (and \(\tau_{ru}=w'/2\)). Consequently:
* \(\tau_{ab}=e^\mu{}_a e^\nu{}_b\tau_{\mu\nu}=0\) for all spatial flat \(a,b\), because \(e^\mu{}_a\) has no \(u\)-component and \(\tau_{rx}=\tau_{ry}=\tau_{xy}=0\);
* for the flat spatial \(r\)-direction,
  \[
  \tau_0{}^1
  =\tau^\mu e^\nu{}_1\tau_{\mu\nu}
  =\frac1w\cdot 1\cdot\tau_{ur}
  =-\frac{w'}{2w}
  =-\frac{q}{2r}
  =\frac{p-\tfrac12}{r},
  \tag{22}
  \]
  and \(\tau_0{}^2=\tau_0{}^3=0\). Since \(p_\pm\neq\tfrac12\), all \(\tau_0{}^1\) are nonzero.

Next, the torsion-free NC spin connection from (12) is computed directly from the archived formulas; in particular \(\mathring\omega_\mu{}^a=0\) and (in the flat ordering \(a=1,2,3\leftrightarrow r,x,y\)) the only nonzero spatial components are
\[
\mathring\omega_x{}^{12}=p r^{p-1},\qquad
\mathring\omega_y{}^{13}=p r^{p-1},
\]
with \(\mathring\omega_\mu{}^{ab}\) antisymmetric in the flat spatial indices. Using (12) with \(\tau_b{}^a=0\), \(\tau_0{}^2=\tau_0{}^3=0\), \(e^x{}_2=e^y{}_3=r^{-p}\), and \(\mathring\omega_x{}^{21}=\mathring\omega_y{}^{31}=-p r^{p-1}\),
\[
\begin{aligned}
D_a\tau_0{}^a
&=\partial_r\tau_0{}^1
+e^x{}_2\left(-\mathring\omega_x{}^{21}\tau_{01}\right)
+e^y{}_3\left(-\mathring\omega_y{}^{31}\tau_{01}\right)\\
&=-\frac{p-\tfrac12}{r^2}
+2\,r^{-p}\,(p r^{p-1})\,\frac{p-\tfrac12}{r}
=\frac{(2p-1)^2}{2r^2}
=2\tau_0{}^a\tau_{0a}.
\end{aligned}
\tag{23}
\]
Therefore, with \(\tau_{ab}=0\),
\[
\widehat R_{++}=-\tau^{ab}\tau_{ab}=0,\qquad
\widehat R_{+-}=-D_a\tau_0{}^a+2\tau_0{}^a\tau_{0a}=0
\tag{24}
\]
pointwise. This identifies the metrics (1) as **twistless-torsional** (\(\tau_{ab}=0,\tau_{0a}\neq0\)) null-reduction vacua.

### 5.3 Boundary flux and why the integrated no-go fails

On the toroidal quotient \(x,y\in S^1_L\) (coordinate area \(L^2\)), the spatial metric induced on \(r=\text{const}\) is \(a^2(dx^2+dy^2)\), with volume density \(\sqrt h=a^2=r^{2p}\) relative to \(dx\,dy\). The outward normal is \(\partial_r\), so
\[
Q(R)=\int_{T^2_R}\tau_0{}^r\sqrt h\,dx\,dy
=L^2\,\frac{p-\tfrac12}{r}\Big|_{r=R} R^{2p}
=L^2\left(p-\tfrac12\right)R^{2p-1}.
\tag{25}
\]
This is nonzero for every \(R>0\) and both roots. Moreover,
\[
Q'(R)=L^2\frac{(2p-1)^2}{2}R^{2p-2}
=L^2\,2|\tau_0|^2\sqrt h\big|_{r=R},
\tag{26}
\]
which is the integrated form of (23): \(Q(R)-Q(\varepsilon)=\int_\varepsilon^R D_a\tau_0{}^a\sqrt h\,dr\,dx\,dy\). On a compact spatial slice without boundary the divergence theorem would force \(0=\int D_a\tau_0{}^a=\int2|\tau_0|^2\), hence \(\tau_0=0\); here the noncompact \(r\)-direction (or the boundary at \(r=0\) on the half-line) carries the nonzero flux (25), so that conclusion fails. This is precisely the boundary-flux loophole left open in `d8_null_kk` and roadmap A2.

### 5.4 General dictionary in the \(H=0\), \(u\)-independent twisted sector

The torsion computation above is not special to the power-law family. Consider any smooth \(u\)-independent five-dimensional metric of the archived Branch-II form with \(H=0\),
\[
ds^2=g_{ij}(x)\,dx^i dx^j+2\Omega(x)\,du\,dv,
\qquad g_{ij}\ \text{positive definite},\quad \Omega>0,
\tag{27}
\]
with \(k=\partial_v\). Then \(g_{\mu v}=\tau_\mu=\Omega\,\delta_\mu{}^u\), so \(d\tau\) has only \(\tau_{ui}=-\tfrac12\partial_i\Omega\) nonzero. Choosing the spatial frame \(e_i{}^a\) of \(g_{ij}\), with \(e_\mu{}^a=0\) at \(\mu=u\) and \(m_\mu=0\), gives
\[
\tau_{ab}=0,\qquad
\tau_0{}^a=\tau^u e^j{}_a\tau_{uj}
=-\frac{1}{2\Omega}\,e^j{}_a\,\partial_j\Omega
=-\frac12 e^j{}_a\,\partial_j\ln\Omega.
\tag{28}
\]
Since \(e_\mu{}^a\) has no \(u\)-component and \(m=0\), the archived spin-connection formulae give \(\mathring\omega_\mu{}^a=0\) and \(\mathring\omega_i{}^{ab}\) equal to the spatial Levi-Civita spin connection of \(g_{ij}\). Thus, with \(v^i=e^i{}_a\tau_0{}^a=-\tfrac12 g^{ij}\partial_j\ln\Omega\),
\[
D_a\tau_0{}^a=\nabla_i v^i=-\frac12\Delta_g\ln\Omega
=-\frac{\Delta_g\Omega}{2\Omega}+\frac{|\nabla\Omega|^2}{2\Omega^2},
\qquad
2|\tau_0|^2=\frac{|\nabla\Omega|^2}{2\Omega^2}.
\tag{29}
\]
Consequently
\[
\widehat R_{+-}=-D_a\tau_0{}^a+2\tau_0{}^a\tau_{0a}
=\frac{\Delta_g\Omega}{2\Omega}.
\tag{30}
\]
(Equation (30) is written in the sign convention of the archived flat-index identity (11) used above; only the equivalence \(\Delta_g\Omega=0\Leftrightarrow\widehat R_{+-}=0\), not the overall sign relative to a separate curvature convention, is used in the sequel.)
Hence in the \(H=0\), \(u\)-independent twisted sector the archived equation \(\Delta_g\Omega=0\) of (7) is exactly the pointwise flat-null-Ricci equation \(\widehat R_{+-}=0\), and then \(\tau_{ab}=0\), \(\tau_0{}^a=-\tfrac12\partial^a\ln\Omega\neq0\) (when \(d\Omega\neq0\)) is the complete torsion dictionary. The boundary flux is \(Q=\int\tau_0\!\cdot n\,dA=-\tfrac12\int\partial_n\ln\Omega\,dA\); it is precisely its non-vanishing boundary contribution that permits \(\widehat R_{+-}=0\) pointwise with \(\tau_0\neq0\), while on a compact slice with no boundary the divergence theorem forces \(\Omega=\text{const}\) (the compactness no-go of the archived `kkhd7_null_kk` report). Our planar family (1), as well as the spherically symmetric solution (3.6) of `kkhd7_null_kk`, are instances of (27).

### 5.5 Consistency with the archived twisted equations

For completeness we note that (1) solves the archived `kkhd7_null_kk` system (7): with \(g_{ij}dx^idx^j=dr^2+r^{2p}(dx^2+dy^2)\) and \(\Omega=r^q\), direct symbolic computation gives \(\Delta_g\Omega=0\) and
\[
R^g_{ij}=\Omega^{-1}\nabla_i\nabla_j\Omega-\frac12\Omega^{-2}\nabla_i\Omega\nabla_j\Omega
\]
for both roots \(p_\pm\). (Checked in `verify.py` §8.) This confirms that the family lies inside the already-established Branch II of the archived report, while adding the planar classification, the exact curvature invariant (3), and the torsion dictionary (4)–(6) which were not computed there.

---

## 6. Deterministic verification

Running
```
python3 verify.py
```
from this directory regenerates `verify_output.txt` (runtime about 2 s in the VM; only SymPy and mpmath, no randomness, no timing data in the output). It performs 42 explicit checks, including:

1. Generic Ricci components (16) for arbitrary smooth \(a(r),w(r)\).
2. The power-law formulas and the vanishing of all Ricci components at \(p_\pm\).
3. The classification ODE identities, exclusion of \(\kappa=1\), the scaled power-law formula (19), and flatness of the constant branch.
4. The generic Kretschmann formula (20) and \(K=15/(8r^4)\) at both roots.
5. Lorentzian signature, null Killing vectors, and \(\Gamma^v{}_{rv}=q/(2r)\neq0\).
6. The full NC dictionary: projective relations, metric reconstruction, \(\tau_{ab}=0\), \(\tau_0{}^1=(p-\tfrac12)/r\), non-closedness of \(\tau\), torsion-free spin connection, \(D_a\tau_0{}^a=2|\tau_0|^2\), and \((\widehat R_{++},\widehat R_{+-})=(0,0)\).
7. The flux derivative identity (26) and nonvanishing of \(p_\pm-\tfrac12\).
8. The two archived twisted-reduction equations (7).
9. An independent 40-digit mpmath finite-difference Ricci check for both roots at \(r=2\): max \(|R_{AB}|=1.43\times10^{-41}\) (for \(p_+\)) and \(6.10\times10^{-42}\) (for \(p_-\)).

The saved output ends with
```
TOTAL CHECKS PASSED: 42
ALL CHECKS PASSED
```

---

## 7. Scope, limitations, and relation to archived work

**Solved / established here.**
* Complete classification of Ricci-flat metrics of the planar-warped form (2), yielding exactly the flat branch and the two power laws (1).
* Exact closed-form Kretschmann \(15/(8r^4)\), non-VSI/non-pp-wave proof, and non-parallel null Killing vector.
* explicit twistless-torsional dictionary \(\tau_{ab}=0,\ \tau_0{}^1=(p_\pm-\tfrac12)/r\neq0\), pointwise \(\widehat R_{+-}=0\) via \(D_a\tau_0{}^a=2|\tau_0|^2\), and finite nonzero boundary flux on the toroidal quotient.
* A concrete 5D realization of the `kkhd7_null_kk` Branch II system (7) with planar symmetry, distinct from its spherically symmetric solution (3.6).

**Not claimed / limitations.**
* The metrics are constructed on the local patch \(r>0\) (or \(r\in I\)); \(r\to0^+\) is a curvature singularity \(K\sim15/(8r^4)\). We do not claim smooth extension across \(r=0\), geodesic completeness, or a global classification.
* At \(r\to\infty\), \(K\to0\), but the metrics are not asymptotically flat in the usual sense (for \(p_+\), \(a\sim r^{p_+}\to\infty\) while \(w\sim r^{q_+}\to0\); for \(p_-\), \(a\to0\) while \(w\to\infty\)). No ADM mass or asymptotic-flatness statement is made.
* The classification is restricted to the planar-warped ansatz (2) with \(A_i=H=0\), not to all \(u\)-dependent or general twisted Branch II metrics.
* No horizon analysis, no global/topological classification beyond the toroidal quotient used for the flux, and no claim of Lorentzian completeness are made.
* We did not compute the torsion dictionary for the spherically symmetric solution (3.6) or for arbitrary Branch II vacua; the dictionary here is for the explicit family (1).
* This is a classical five-dimensional vacuum result. No matter coupling, higher-curvature/EGB, quantum, p-adic/adelic, or fractional statements are made.
* No literature-priority claim is made. In particular, the existence of the twisted Branch II was established in the archived `kkhd7_null_kk` report; our new contribution relative to the archives is the planar family/classification, the exact curvature formula, and the NC torsion dictionary/boundary-flux analysis.

---

## 8. Files

* `report.md` — this report (statement, proof, scope).
* `sources.md` — separation of archived inputs and new material.
* `verify.py` — deterministic symbolic/numerical verification.
* `verify_output.txt` — saved output, ending in `ALL CHECKS PASSED`.
