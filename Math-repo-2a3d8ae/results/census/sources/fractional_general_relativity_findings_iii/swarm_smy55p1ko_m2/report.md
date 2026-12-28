# Exact solution and late-time asymptotics of the fractional gravitational-wave memory equation on a power-law FLRW background

**Member:** m2 (swarm `smy55p1ko`, direction `d4`)  
**Status:** self-contained result for the controlled linear tensor-memory model of Part VII of `results/fractional_general_relativity_findings.tex`. All numbered results are proved below; all symbolic and numerical checks are reproduced by `verify.py` with saved output in `verification_output.txt`. No literature-priority claim is made.

---

## 0. Scope, assumptions, and relation to prior work

### 0.1 What is and is not claimed

This report settles the fourth open point of Part VII of the fractional-general-relativity findings volume (member m4 of swarm `smy3iinmw`): the late-time behaviour of the fractional time-nonlocal tensor mode equation on a **general FLRW background with varying Hubble rate**. We treat one exact solvable case, the flat power-law FLRW family

\[
a(t)=a_*t^p,\qquad H(t)=\frac{\dot a}{a}=\frac{p}{t},\qquad p>0,
\]

in the **exact superhorizon limit** \(k/a\to 0\), and we impose the causal fractional memory equation of Part VII,

\[
\ddot h+3H(t)\dot h+\gamma\,\mathsf D_\alpha h=0
\quad\Longleftrightarrow\quad
\ddot h+\frac{3p}{t}\dot h+\gamma\,\mathsf D_\alpha h=0 ,
\tag{0.1}
\]

with the causal whole-line Riemann–Liouville/Marchaud operator \(\mathsf D_\alpha\) defined by the Fourier/Laplace multiplier \((-i\omega)^\alpha\) and \(s^\alpha\) on the principal branch, exactly as in Part VII, equations (1.4)–(1.7). The memory term is the same linear effective/open-system closure as in Part VII; it is not a nonlinear covariant completion and no such completion is claimed here.

The result below is a **stability and asymptotic classification** of the causal initial-value problem at a regular slice \(t_0>0\) of the power-law background. It gives:

1. an explicit closed-form Laplace transform \(F(z)\) of the solution in terms of one elementary quadrature;
2. a convergent local expansion of \(F(z)\) at the branch point \(z=0\);
3. the exact leading and next-to-leading late-time asymptotics, with explicit constants, for all \(0<\alpha<2\), \(\alpha\ne 1\);
4. the exact exceptional initial-data condition that removes the generic leading tail;
5. the exact closed form at the integer order \(\alpha=1\);
6. the sharp \(\alpha=1\) transition on power-law FLRW: algebraic decay \(s^{\alpha-1}\) for \(0<\alpha<1\), generic algebraic growth \(s^{\alpha-1}\) for \(1<\alpha<2\) (unless a single explicit linear condition on the initial data holds), whereas on de Sitter constant friction the \(1<\alpha<2\) response approaches a finite nonzero constant.

What is **not** claimed: the finite-\(k\) problem, general \(H(t)\) (in particular \(\Lambda\)CDM), non-power-law scale factors, a covariant nonlinear theory, or any statement about physical gravitational-wave observations. On \(\Lambda\)CDM, \(H(t)\to H_\Lambda>0\), so the constant-friction de Sitter asymptotics of Part VII is expected to return at asymptotically late times, but a rigorous proof is a separate problem and is not claimed here. No literature-priority claim is made.

### 0.2 Prior project material used (not re-proved)

From Part VII (swarm `smy3iinmw`, member m4), in `results/fractional_general_relativity_findings.tex` and `.ultramath/smy3iinmw/m4/`:

- the FLRW tensor mode equation (1.10)–(1.11), \(\ddot h+3H\dot h+a^{-2}k^2h+\gamma\mathsf D_\alpha h=0\);
- the definition of \(\mathsf D_\alpha\) by the causal principal-branch Laplace multiplier \(\mathcal L\{\mathsf D_\alpha h\}(s)=s^\alpha\mathcal L\{h\}(s)\) and the integer normalisations \(\mathsf D_0=1,\mathsf D_1=\partial_t,\mathsf D_2=\partial_t^2\) (equations (1.4)–(1.7));
- the exact de Sitter constant-\(H\) superhorizon results, Theorem 4.2 and Proposition 4.3;
- the open point "General FLRW histories": for power-law or \(\Lambda\)CDM expansion \(H(t)\) varies, so no constant-coefficient Laplace reduction applies; a fractional-Bessel/asymptotic analysis is open.

The active de Sitter Volterra/Bunch–Davies direction of swarm `smy54b9w9` (member m2) concerns constant \(H\) and is disjoint from the power-law \(H(t)=p/t\) analysis here; we use it only as a comparison benchmark in Section 4.

---

## 1. Setting and definitions

### 1.1 The causal initial-value problem on a regular slice

Fix \(t_0>0\), \(p>0\), \(\gamma>0\), and \(0<\alpha<2\), \(\alpha\ne 1\). Write

\[
s=t-t_0\ge 0,\qquad h(t)=h(t_0+s)=:h(s)\quad(s\ge0),\qquad h(s)=0\quad(s<0),
\]

and prescribe the two real data

\[
h(0^+)=h_0,\qquad h_1\in\mathbb R,
\tag{1.1}
\]

where the meaning of \(h_1\) is fixed by the integral equation below (it is the ordinary initial slope \(h'(t_0^+)\) for \(0<\alpha<1\), and the finite part of the slope for \(1<\alpha<2\)).

For \(0<\alpha<1\), the causal whole-line operator on a function vanishing for \(s<0\) coincides with the Riemann–Liouville derivative

\[
\mathsf D_\alpha h(s)=\frac1{\Gamma(1-\alpha)}\frac{d}{ds}\int_0^s(s-u)^{-\alpha}h(u)\,du ,
\]

and its Laplace transform is \(z^\alpha F(z)\). For \(1<\alpha<2\), \(\mathsf D_\alpha h\) is defined by the same causal Laplace multiplier; it is a finite-part/analytic-continuation Riemann–Liouville derivative, locally a distribution at \(s=0\) if \(h_0\ne0\). In both cases the equation (0.1), multiplied by the causal Laplace transform, is equivalent to the weakly singular Volterra equation

\[
\boxed{\;
v(s)+\int_0^s\frac{3p}{t_0+u}\,v(u)\,du
+\frac{\gamma}{\Gamma(2-\alpha)}\int_0^s(s-u)^{1-\alpha}v(u)\,du
= h_1-\frac{\gamma h_0}{\Gamma(2-\alpha)}\,s^{1-\alpha}\;,\qquad s>0,
\;}
\tag{V}
\]

for \(v=h'\), with

\[
h(t_0+s)=h_0+\int_0^s v(u)\,du .
\tag{1.2}
\]

Here the fractional kernel \((s-u)^{1-\alpha}\) is locally integrable because \(\alpha<2\). Equation (V) is the precise well-posed formulation used below. For \(0<\alpha<1\), differentiating (V) gives the pointwise equation (0.1) with the Riemann–Liouville derivative. For \(1<\alpha<2\), (V) is the integrated weak form; it is equivalent in the Laplace domain to (0.1) with the causal multiplier definition.

**Interpretation of \(h_1\).** From (V), as \(s\downarrow0\),

\[
v(s)=h_1-\frac{\gamma h_0}{\Gamma(2-\alpha)}\,s^{1-\alpha}+o(s^{1-\alpha})
\quad (1<\alpha<2),
\qquad
v(s)\to h_1
\quad (0<\alpha<1).
\tag{1.3}
\]

Thus for \(1<\alpha<2\) the classical right slope of \(h\) diverges at \(t_0\) (integrably: \(h(s)-h_0=O(s^{2-\alpha})\)), and \(h_1\) is exactly the finite part

\[
h_1=\lim_{s\downarrow0}\left[h'(t_0+s)+\frac{\gamma h_0}{\Gamma(2-\alpha)}s^{1-\alpha}\right].
\]

This singular slope is not an artefact: for a causal function with a jump \(h_0\) at \(t_0\), \(\mathsf D_\alpha h\) itself has the singular term \(h_0s^{-\alpha}/\Gamma(1-\alpha)\), and the integrated equation (V) keeps only integrable quantities.

### 1.2 Notation and constants

Put

\[
\beta:=2-\alpha\in(0,2),\qquad a:=\frac{3p}{\beta}-1,
\tag{1.4}
\]

\[
G(w):=e^{-t_0 w}(w^\beta+\gamma)^{-3p/\beta}\bigl[h_0(1-3p-t_0w)-t_0h_1\bigr],
\tag{1.5}
\]

and define the two explicit constants

\[
\boxed{\;
C_\infty(\alpha,p,\gamma,t_0;h_0,h_1):=\int_0^\infty G(w)\,dw
=\int_0^\infty e^{-t_0 w}(w^\beta+\gamma)^{-3p/\beta}\bigl[h_0(1-3p-t_0w)-t_0h_1\bigr]\,dw,
\;}
\tag{1.6}
\]

\[
\boxed{\;
G_0:=\gamma^{-3p/\beta}\bigl[h_0(1-3p)-t_0h_1\bigr].
\;}
\tag{1.7}
\]

Both integrals and constants are well defined and finite for every \(p>0,\gamma>0,t_0>0,h_0,h_1\in\mathbb R\), because \(e^{-t_0w}\) dominates all power growth at infinity and \(w^\beta+\gamma\ge\gamma>0\) on \([0,\infty)\).

---

## 2. Main results

### 2.1 Exact Laplace transform

**Theorem 2.1 (Well-posedness and exact Laplace transform).**  
Let \(0<\alpha<2\), \(\alpha\ne1\), and \(p,\gamma,t_0>0\). For every \(h_0,h_1\in\mathbb R\):

1. The Volterra equation (V) has a unique solution \(v\in L^1_{\mathrm{loc}}[0,\infty)\) with at most exponential growth; hence a unique \(h\in AC_{\mathrm{loc}}[0,\infty)\) with \(h(0^+)=h_0\), differentiable on \((0,\infty)\), satisfying (0.1)/(V) and possessing a Laplace transform \(F(z)=\int_0^\infty e^{-zs}h(t_0+s)\,ds\) for \(\operatorname{Re}z\) sufficiently large.
2. For \(\operatorname{Re}z>0\), \(F(z)\) is given by the explicit formula

\[
\boxed{\;
F(z)=-\,z^{-\alpha}\,e^{t_0z}\,(z^\beta+\gamma)^{a}
\int_z^\infty e^{-t_0w}(w^\beta+\gamma)^{-3p/\beta}
\bigl[h_0(1-3p-t_0w)-t_0h_1\bigr]\,dw ,
\;}
\tag{2.1}
\]

where \(z^\beta\) and \(z^\alpha\) are principal branches. For \(\operatorname{Re}z>0\) one may take the horizontal ray \(w=z+r\), \(r\ge0\), where the integral converges absolutely; the right-hand side extends holomorphically to the cut plane minus branch cuts from the points \(w_\pm\) with \(w_\pm^\beta=-\gamma\) (present only when \(0<\alpha<1\)), chosen inside \(\{\operatorname{Re}w<0\}\).
3. Equivalently, \(F\) solves the **first-order linear ordinary differential equation**

\[
\boxed{\;
A(z)F'(z)+\bigl[A'(z)-t_0A(z)-3pz\bigr]F(z)
=h_0(1-3p-t_0z)-t_0h_1,
\qquad A(z):=z^2+\gamma z^\alpha,
\;}
\tag{2.2}
\]

with the boundary condition \(\lim_{z\to+\infty}\mu(z)F(z)=0\), where

\[
\boxed{\;\mu(z):=z^\alpha e^{-t_0z}(z^\beta+\gamma)^{1-3p/\beta}
=z^\alpha e^{-t_0z}(z^\beta+\gamma)^{-a}.\;}
\tag{2.3}
\]

The solution of (2.2) is

\[
\mu(z)F(z)=-\int_z^\infty
e^{-t_0w}(w^\beta+\gamma)^{-3p/\beta}
\bigl[h_0(1-3p-t_0w)-t_0h_1\bigr]\,dw,
\]

which is equivalent to (2.1).

**Remark 2.2 (why the variable coefficient becomes integrable).**  
The key point is that the friction coefficient \(3H(t)=3p/t\) is exactly \(3p/(t_0+s)\). In the Laplace domain the product \(h'(s)/(t_0+s)\) becomes the integral operator

\[
\int_z^\infty e^{-t_0(v-z)}\bigl[vF(v)-h_0\bigr]\,dv,
\]

which can be eliminated by differentiation with respect to \(z\); this yields the first-order ODE (2.2), instead of the second-order constant-coefficient characteristic equation of the de Sitter case \(H=\text{const}\). This is the exact substitute for the missing constant-coefficient Laplace reduction on power-law FLRW.

### 2.2 Convergent local expansion at the branch point

Let \(g_{k,m}\), \(p_{r,s}\), \(h_{i,j}\), \(c_{K,M}\) be the explicitly defined numbers

\[
G(w)=\sum_{k,m\ge0} g_{k,m}\,w^{k\beta+m}
\quad\text{for }|w|<\gamma^{1/\beta},
\tag{2.4}
\]

\[
g_{k,m}:=\gamma^{-3p/\beta-k}\binom{-3p/\beta}{k}
\left[
h_0(1-3p)-t_0h_1
\right]\frac{(-t_0)^m}{m!}
+\gamma^{-3p/\beta-k}\binom{-3p/\beta}{k}
(-h_0t_0)\frac{(-t_0)^{m-1}}{(m-1)!}
\tag{2.5}
\]

(the second term is omitted when \(m=0\)), where \(\binom{\eta}{k}=\eta(\eta-1)\cdots(\eta-k+1)/k!\), and

\[
e^{t_0z}(z^\beta+\gamma)^a
=\sum_{r,s\ge0}p_{r,s}z^{r\beta+s},
\qquad
p_{r,s}:=\gamma^{a-r}\binom{a}{r}\frac{t_0^s}{s!},
\tag{2.6}
\]

\[
h_{0,0}:=C_\infty,\qquad
h_{k,m+1}:=-\frac{g_{k,m}}{k\beta+m+1},\qquad
h_{i,0}:=0\quad(i\ge1),
\tag{2.7}
\]

and finally

\[
c_{K,M}:=\sum_{r=0}^{K}\sum_{s=0}^{M} p_{r,s}\,h_{K-r,M-s}.
\tag{2.8}
\]

**Proposition 2.3 (local expansion of \(F\)).**  
For \(0<\alpha<2\), \(\alpha\ne1\), the function \(F\) has the absolutely convergent double expansion

\[
\boxed{\;
F(z)=-\,z^{-\alpha}\sum_{K,M\ge0} c_{K,M}\,z^{K\beta+M},
\qquad |z|<\gamma^{1/\beta},\quad |\arg z|<\pi,
\;}
\tag{2.9}
\]

with principal powers. Its first coefficients are

\[
c_{0,0}=\gamma^a C_\infty,\qquad
c_{0,1}=\gamma^a(t_0C_\infty-G_0),\qquad
c_{1,0}=a\gamma^{a-1}C_\infty.
\tag{2.10}
\]

In particular, setting \(\rho_{K,M}:=\alpha-K\beta-M\),

\[
F(z)= -\gamma^a C_\infty z^{-\alpha}
-\gamma^a(t_0C_\infty-G_0)z^{1-\alpha}
-a\gamma^{a-1}C_\infty z^{\beta-\alpha}+\cdots .
\tag{2.11}
\]

**Proof.** \(G(w)\) is holomorphic in the disk \(|w|<\gamma^{1/\beta}\) and its binomial expansion (2.4)–(2.5) converges absolutely there; the exponential and the linear factor have been multiplied out. Integrating termwise from \(0\) to \(z\) gives the convergent expansion of
\(\mathcal H(z):=\int_z^\infty G(w)\,dw=C_\infty-\int_0^z G(w)\,dw\):
\[
\mathcal H(z)=C_\infty-\sum_{k,m\ge0}\frac{g_{k,m}}{k\beta+m+1}z^{k\beta+m+1}.
\]
Every term is of the form \(z^{i\beta+j}\) with \(i,j\ge0\), and comparing with (2.7) gives \(\mathcal H(z)=\sum_{i,j}h_{i,j}z^{i\beta+j}\). The factor \(e^{t_0z}(z^\beta+\gamma)^a\) has the absolutely convergent expansion (2.6) for \(|z|^\beta<\gamma\), i.e. \(|z|<\gamma^{1/\beta}\). Multiplying the two expansions and using \(F=-z^{-\alpha}e^{t_0z}(z^\beta+\gamma)^a\mathcal H(z)\) gives (2.9). The coefficients (2.10) are read off:
\(c_{0,0}=p_{0,0}h_{0,0}=\gamma^aC_\infty\);
\(c_{0,1}=p_{0,1}h_{0,0}+p_{0,0}h_{0,1}=\gamma^at_0C_\infty-\gamma^aG_0\);
\(c_{1,0}=p_{1,0}h_{0,0}+p_{0,0}h_{1,0}=a\gamma^{a-1}C_\infty\). \(\square\)

### 2.3 Late-time asymptotic theorem

We use the standard inversion rule (proved in Section 3.4): for \(\rho\notin\{0,-1,-2,\dots\}\),
\[
\mathcal L^{-1}\{z^{-\rho}\}(s)=\frac{s^{\rho-1}}{\Gamma(\rho)}
\tag{2.12}
\]
with analytic continuation in \(\rho\) and principal branch conventions; for positive integer \(\rho=n\) this is \(s^{n-1}/(n-1)!\). For \(\rho\in\{0,-1,-2,\dots\}\), \(z^{-\rho}\) is analytic at \(z=0\) and contributes only a distribution supported at \(s=0\), hence nothing to the \(s\to\infty\) asymptotic expansion.

**Theorem 2.4 (late-time asymptotics; first two terms).**  
Let \(0<\alpha<2\), \(\alpha\ne1\), \(p,\gamma,t_0>0\), \(h_0,h_1\in\mathbb R\), and define \(\beta,a,C_\infty,G_0\) by (1.4)–(1.7). Then as \(s\to\infty\):

**(A) Case \(0<\alpha<1\).** With \(\Gamma(\alpha-1)\) analytically continued (finite and negative on \(0<\alpha<1\)),

\[
\boxed{\;
h(t_0+s)=
-\frac{\gamma^a C_\infty}{\Gamma(\alpha)}\,s^{\alpha-1}
-\frac{\gamma^a(t_0C_\infty-G_0)}{\Gamma(\alpha-1)}\,s^{\alpha-2}
+O\!\left(s^{2\alpha-3}\right).
\;}
\tag{2.13}
\]

In particular \(h(t_0+s)=O(s^{\alpha-1})\to0\) as \(s\to\infty\).

**(B) Case \(1<\alpha<2\).** Put \(\delta_2:=\min(2\beta,1)>0\). Then

\[
\boxed{\;
h(t_0+s)=
-\frac{\gamma^a C_\infty}{\Gamma(\alpha)}\,s^{\alpha-1}
-\frac{a\gamma^{a-1}C_\infty}{\Gamma(2\alpha-2)}\,s^{2\alpha-3}
+O\!\left(s^{\alpha-1-\delta_2}\right).
\;}
\tag{2.14}
\]

In particular, if \(C_\infty\ne0\), then \(|h(t_0+s)|\to\infty\) like \(s^{\alpha-1}\).

**(C) Exceptional data \(C_\infty=0\).** For either range \(0<\alpha<1\) or \(1<\alpha<2\), if \(C_\infty=0\) and \(G_0\ne0\), then

\[
\boxed{\;
h(t_0+s)=\frac{\gamma^aG_0}{\Gamma(\alpha-1)}\,s^{\alpha-2}
+o\!\left(s^{\alpha-2}\right).
\;}
\tag{2.15}
\]

For \(1<\alpha<2\) this decays since \(\alpha-2\in(-1,0)\); thus the generic growth is removed exactly along the codimension-one set \(C_\infty=0\). (For nonzero data on this set one automatically has \(G_0\ne0\): if \(G_0=0\) then \(h_1=h_0(1-3p)/t_0\) and \(C_\infty=-h_0t_0\int_0^\infty e^{-t_0w}w(w^\beta+\gamma)^{-3p/\beta}dw\), which vanishes only when \(h_0=0\), hence \(h_1=0\).)

The set \(C_\infty=0\) is the explicit linear condition
\[
h_1=\frac{h_0}{t_0}\,
\frac{\displaystyle\int_0^\infty e^{-t_0w}(w^\beta+\gamma)^{-3p/\beta}(1-3p-t_0w)\,dw}
{\displaystyle\int_0^\infty e^{-t_0w}(w^\beta+\gamma)^{-3p/\beta}\,dw}.
\tag{2.16}
\]

**Remark 2.5 (full asymptotic series).**  
More generally, let \(S\) be any finite set of pairs \((K,M)\in\mathbb Z_{\ge0}^2\) containing every pair with \(\rho_{K,M}\ge1\), and let
\(R_S:=\max\{\rho_{K,M}:(K,M)\notin S\}<1\). Then

\[
h(t_0+s)= -\sum_{\substack{(K,M)\in S\\ \rho_{K,M}\notin\mathbb Z_{\le0}}}
c_{K,M}\,\frac{s^{\rho_{K,M}-1}}{\Gamma(\rho_{K,M})}
+O\!\left(s^{R_S-1}\right)
\qquad(s\to\infty).
\tag{2.17}
\]

Thus retaining more pairs gives arbitrarily many terms of the asymptotic expansion; the leading pair is always \((0,0)\) with \(\rho_{0,0}=\alpha\), and the next pair is \((0,1)\) (increment \(1\)) when \(\alpha<1\) and \((1,0)\) (increment \(\beta\)) when \(\alpha>1\).

**Remark 2.6 (impulse response).**  
For the causal impulse \(h_0=0,h_1=1\) (the analogue of the transfer function of Theorem 4.2 of Part VII), one has
\[
C_\infty=-t_0\int_0^\infty e^{-t_0w}(w^\beta+\gamma)^{-3p/\beta}\,dw<0,
\]
so the leading coefficient is explicitly positive:
\[
\boxed{\;
h^{\rm imp}(t_0+s)=
\frac{t_0\,\gamma^{3p/\beta-1}}{\Gamma(\alpha)}
\left(\int_0^\infty e^{-t_0w}(w^\beta+\gamma)^{-3p/\beta}\,dw\right)s^{\alpha-1}
+\cdots .
\;}
\tag{2.18}
\]
Thus the impulse response is positive and decays like \(s^{\alpha-1}\) for \(0<\alpha<1\), and is positive and grows like \(s^{\alpha-1}\) for \(1<\alpha<2\).

### 2.4 The integer order \(\alpha=1\)

At \(\alpha=1\) the memory operator is the ordinary derivative \(\mathsf D_1=\partial_t\), and (0.1) is the local equation

\[
\ddot h+\left(\frac{3p}{t}+\gamma\right)\dot h=0.
\tag{2.19}
\]

**Proposition 2.7 (exact \(\alpha=1\) solution).**  
For \(t_0>0\), \(h(t_0)=h_0\), \(h'(t_0)=v_0\), and \(p,\gamma>0\), the unique solution of (2.19) is

\[
\boxed{\;
h(t_0+s)=h_0+v_0\int_0^s e^{-\gamma u}\left(\frac{t_0}{t_0+u}\right)^{3p}du,
\;}
\tag{2.20}
\]

and

\[
\boxed{\;
\lim_{s\to\infty}h(t_0+s)=h_\infty
:=h_0+v_0\,t_0^{3p}\int_0^\infty e^{-\gamma u}(t_0+u)^{-3p}\,du,
\;}
\tag{2.21}
\]

with the exponential approach
\[
h_\infty-h(t_0+s)=v_0\,t_0^{3p}\,e^{-\gamma s}s^{-3p}\left(\frac1\gamma+O(s^{-1})\right).
\tag{2.22}
\]

**Remark 2.8 (discontinuity of the Laplace-multiplier convention at \(\alpha=1\)).**  
If one extends the causal multiplier \(\mathcal L\{\mathsf D_\alpha h\}=z^\alpha F\) continuously to \(\alpha=1\) on a function with a jump \(h_0\) at \(t_0\), then \(zF\) is the transform of the distributional derivative including the jump \(h_0\delta(t-t_0)\), and the corresponding Volterra equation is (V) at \(\alpha=1\): \(v+\int_0^s(3p/(t_0+u)+\gamma)v=h_1-\gamma h_0\). Its solution is exactly (2.20) with effective slope \(v_0=h_1-\gamma h_0\). This is why the \(\alpha\to1^\pm\) limits of (2.13)–(2.14) and the classical \(\alpha=1\) formula must be compared with the indicated shift of the slope datum. In particular, the assertion \(\mathsf D_1=\partial_t\) of Part VII (1.7) corresponds to the classical equation (2.19) for a history smooth at the initial slice, which is (2.20). No ambiguity remains once (V) and (2.20) are stated explicitly.

### 2.5 Comparison with the de Sitter constant-friction result

Part VII Theorem 4.2 considered constant \(H>0\), \(k=0\), and the causal transfer
\(G_\alpha(s)=1/(s^2+3Hs+\gamma s^\alpha)\). Its late-time behaviour is:

- \(0<\alpha<1\): \(G_\alpha(t)\sim t^{\alpha-1}/(\gamma\Gamma(\alpha))\to0\);
- \(\alpha=1\): \(G_1(t)\to1/(3H)\);
- \(1<\alpha<2\): \(G_\alpha(t)\to1/(3H)\), with correction \(t^{1-\alpha}\).

On the power-law FLRW background \(H(t)=p/t\), Theorem 2.4 gives instead:

- \(0<\alpha<1\): \(h(t_0+s)\sim A_0s^{\alpha-1}\to0\) — same decay exponent \(\alpha-1\), but coefficient \(A_0=-\gamma^aC_\infty/\Gamma(\alpha)\) depends on \(p,t_0,\gamma,h_0,h_1\) (and reduces to the de Sitter/frictionless impulse coefficient \(1/(\gamma\Gamma(\alpha))\) as \(p\to0\) for the impulse);
- \(1<\alpha<2\): \(h(t_0+s)\sim A_0s^{\alpha-1}\) with \(\alpha-1>0\) — **generic power-law growth**, unless the explicit condition (2.16) holds, in which case \(h\sim \gamma^aG_0s^{\alpha-2}/\Gamma(\alpha-1)\to0\).

The sharp threshold at \(\alpha=1\) is therefore present on both backgrounds, but the late-time phases for \(1<\alpha<2\) differ qualitatively: constant de Sitter friction \(3H\) dominates the small-\(z\) Laplace equation and produces a finite plateau \(1/(3H)\), whereas power-law friction \(3p/t\to0\) leaves the branch point of \(z^\alpha\) exposed, producing the algebraic mode \(s^{\alpha-1}\). This is consistent with the physical picture that on a decelerating power-law FLRW background the Hubble friction asymptotically vanishes. There is no contradiction with Part VII: the two backgrounds are physically distinct and the limit \(H\to0\) is singular.

---

## 3. Proofs

### 3.1 Existence, uniqueness, and the Volterra reduction

Let \(v\) be the unknown derivative. Multiplying (0.1) by \(e^{-zs}\) and integrating from \(0\) to \(\infty\) with \(h(s)=0\) for \(s<0\) gives, for \(\operatorname{Re}z\) large,

\[
V(z):=\mathcal L\{v\}(z)=zF(z)-h_0,\qquad
\mathcal L\{h''\}=zV(z)-h_1,
\tag{3.1}
\]

\[
\mathcal L\{\mathsf D_\alpha h\}(z)=z^\alpha F(z)=z^{\alpha-1}\bigl(V(z)+h_0\bigr),
\tag{3.2}
\]

and

\[
\mathcal L\left\{\frac{v(s)}{t_0+s}\right\}(z)
=\int_0^\infty e^{-t_0u}\mathcal L\{v(\cdot)e^{-u\cdot}\}(z)\,du
=\int_0^\infty e^{-t_0u}V(z+u)\,du
=:J(z).
\tag{3.3}
\]

Here the identity \(1/(t_0+s)=\int_0^\infty e^{-(t_0+s)u}du\) was used. Therefore the Laplace transform of (0.1) is

\[
zV(z)-h_1+3pJ(z)+\gamma z^{\alpha-1}\bigl(V(z)+h_0\bigr)=0.
\tag{3.4}
\]

Dividing by \(z\) and inverting the Laplace transform term by term gives exactly (V): indeed
\(\mathcal L^{-1}\{z^{\alpha-2}V\}=I_{2-\alpha}v\) (the Riemann–Liouville integral of order \(2-\alpha\), with kernel \((s-u)^{1-\alpha}/\Gamma(2-\alpha)\)) and
\(\mathcal L^{-1}\{J(z)/z\}=\int_0^s v(u)/(t_0+u)\,du\), while
\(\mathcal L^{-1}\{z^{\alpha-2}\}=s^{1-\alpha}/\Gamma(2-\alpha)\).

**Existence and uniqueness for (V).** Write (V) as
\[
v(s)+\int_0^s K(s,u)v(u)\,du=f(s),
\tag{3.5}
\]
where
\[
K(s,u)=\frac{3p}{t_0+u}+\frac{\gamma}{\Gamma(2-\alpha)}(s-u)^{1-\alpha},\qquad
f(s)=h_1-\frac{\gamma h_0}{\Gamma(2-\alpha)}s^{1-\alpha}.
\]
For \(0<\alpha<2\), the kernel \((s-u)^{1-\alpha}\) is weakly singular integrable in \(u\) and continuous in \(s>u\), and \(f\in L^1_{\mathrm{loc}}[0,\infty)\). The standard existence-uniqueness theorem for weakly singular Volterra integral equations of the second kind (for example Gripenberg–Londen–Staffans, *Volterra Integral and Functional Equations*, Theorem 2.3.1; or the elementary Picard iteration in \(L^1(0,T)\) using integrability of \(K\)) yields a unique solution \(v\in L^1_{\mathrm{loc}}[0,\infty)\), continuous on \((0,\infty)\). Since \(K\ge0\) and \(f\) has at most \(s^{1-\alpha}\) growth (which is subexponential), the iteration (or a standard Gronwall estimate with the nondecreasing majorant \(\int_0^s K(s,u)\,du\)) gives \(|v(s)|\le C_1e^{C_2s}\) for some constants \(C_1,C_2<\infty\); hence the Laplace transform \(V(z)\) converges for \(\operatorname{Re}z>C_2\), and \(h(s)=h_0+\int_0^s v(u)\,du\) has the stated regularity.

### 3.2 The first-order ODE for the Laplace transform

Assume for the moment \(\operatorname{Re}z\) large and put

\[
A(z):=z^2+\gamma z^\alpha=z^\alpha(z^\beta+\gamma),\qquad
G_{\!F}(z):=A(z)F(z)-zh_0-h_1.
\tag{3.6}
\]

Using \(V=zF-h_0\), equation (3.4) reads
\(A(z)F(z)-zh_0-h_1=-3pJ(z)\), i.e.
\(G_{\!F}(z)=-3pJ(z)\). From (3.3),
\[
J(z)=\int_0^\infty e^{-t_0u}V(z+u)\,du
=\int_z^\infty e^{-t_0(v-z)}(vF(v)-h_0)\,dv,
\tag{3.7}
\]
hence \(J'(z)=t_0J(z)-V(z)=t_0J(z)-(zF(z)-h_0)\). Differentiating \(G_{\!F}=-3pJ\) gives

\[
G_{\!F}'(z)-t_0G_{\!F}(z)=3p\,(zF(z)-h_0).
\tag{3.8}
\]

Substituting \(G_{\!F}=AF-zh_0-h_1\) and \(G_{\!F}'=(AF)'-h_0\) yields

\[
(AF)'-t_0AF-3pzF=h_0(1-3p-t_0z)-t_0h_1,
\]
which is (2.2). Conversely, if \(F\) solves (2.2), then \(G_{\!F}'-t_0G_{\!F}=3p(zF-h_0)\), while \(J'-t_0J=-(zF-h_0)\); hence \((G_{\!F}+3pJ)'-t_0(G_{\!F}+3pJ)=0\). Both \(G_{\!F}\) and \(J\) tend to \(0\) as \(z\to+\infty\) (for \(G_{\!F}\): \(AF-zh_0-h_1\to0\) from \(F=h_0/z+O(z^{-2})\); for \(J\): the integral representation (3.7) with \(V(z)\to0\)), so \(G_{\!F}+3pJ\equiv0\), which is (3.4). Thus (2.2) with the asymptotic norming condition at infinity is equivalent to the Laplace equation.

**Integrating factor.** With \(A=z^\alpha(z^\beta+\gamma)\) define
\[
\mu(z):=A(z)e^{-t_0z}\exp\left(-3p\int \frac{z}{A(z)}\,dz\right).
\tag{3.9}
\]
For \(\alpha\ne1\) (in fact for all \(\alpha\in(0,2)\) with the continuous interpretation at \(\alpha=1\)), substituting \(u=z^\beta\), \(du=\beta z^{\beta-1}dz\) and using \(\beta-1=1-\alpha\),
\[
\int\frac{z}{z^\alpha(z^\beta+\gamma)}\,dz
=\int\frac{z^{1-\alpha}}{z^\beta+\gamma}\,dz
=\frac1\beta\log(z^\beta+\gamma)+\text{const}.
\tag{3.10}
\]
Hence, up to a multiplicative constant,
\[
\mu(z)=z^\alpha e^{-t_0z}(z^\beta+\gamma)^{1-3p/\beta},
\tag{3.11}
\]
which is (2.3). The equation (2.2) is \((\mu F)'=G_{\!F,\mathrm{rhs}}\), where
\[
\mu(z)\frac{h_0(1-3p-t_0z)-t_0h_1}{A(z)}
=e^{-t_0z}(z^\beta+\gamma)^{-3p/\beta}\bigl[h_0(1-3p-t_0z)-t_0h_1\bigr]=G(z).
\tag{3.12}
\]
Since \(G(z)\) is integrable at \(+\infty\) along the positive real axis and
\[
\mu(z)F(z)=h_0z^{1-3p}e^{-t_0z}\bigl(1+O(z^{-1})\bigr)\longrightarrow0
\qquad(z\to+\infty),
\tag{3.13}
\]
integrating from \(z\) to \(+\infty\) gives
\[
\mu(z)F(z)=-\int_z^\infty G(w)\,dw,
\]
which is (2.1). The right-hand side is analytic in \(\operatorname{Re}z>0\), giving the claimed analytic continuation. \(\square\)

### 3.3 Analytic structure and proof of Proposition 2.3

The explicit formula (2.1) shows that, for \(\operatorname{Re}z>0\),
\[
F(z)=-\,z^{-\alpha}P(z)\,\mathcal H(z),
\quad
P(z):=e^{t_0z}(z^\beta+\gamma)^a,
\quad
\mathcal H(z):=\int_z^\infty G(w)\,dw,
\tag{3.14}
\]
with \(G\) from (1.5). The integrand \(G(w)\) is holomorphic in the cut plane minus the zeros of \(w^\beta+\gamma\). On the principal branch:

- if \(1<\alpha<2\), then \(0<\beta<1\) and \(\arg(w^\beta)\in(-\beta\pi,\beta\pi)\), which does not contain \(\pi\); hence \(w^\beta+\gamma\) never vanishes on the principal sheet. The only singularity near the origin is the branch point \(z=0\) (the cut along \((-\infty,0]\)).
- if \(0<\alpha<1\), then \(1<\beta<2\) and the zeros of \(w^\beta+\gamma\) on the principal sheet are
\(w_\pm=\gamma^{1/\beta}e^{\pm i\pi/\beta}\). Since \(\pi/\beta\in(\pi/2,\pi)\), both have
\(\operatorname{Re}w_\pm=\gamma^{1/\beta}\cos(\pi/\beta)<0\). They lie strictly in the left half-plane; their branch cuts can be chosen inside \(\{\operatorname{Re}w<0\}\), and they contribute exponentially small terms \(O(e^{-c s})\) with \(c>0\) to the late-time asymptotics.
- at \(\alpha=1\) (\(\beta=1\)) the zero is \(w=-\gamma\), also strictly in the left half-plane.

Inside the disk \(|z|<\gamma^{1/\beta}\), the functions \(P(z)\) and \(\mathcal H(z)\) are holomorphic in the cut disk and have the absolutely convergent expansions (2.6) and
\[
\mathcal H(z)=C_\infty-\int_0^zG(w)\,dw
=C_\infty-\sum_{k,m\ge0}\frac{g_{k,m}}{k\beta+m+1}z^{k\beta+m+1},
\tag{3.15}
\]
where (2.4)–(2.5) is the absolutely convergent binomial/exponential expansion of \(G\). Multiplying the two expansions and using (2.8) yields (2.9), and reading off the first three terms yields (2.10)–(2.11). Proposition 2.3 is proved. \(\square\)

### 3.4 Laplace inversion lemma and the proof of Theorem 2.4

We use the following standard consequence of the Bromwich formula and Watson's lemma for algebraic branch points (see e.g. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Ch. 37, or Olver, *Asymptotics and Special Functions*, Ch. 3).

**Lemma 3.1 (algebraic branch-point inversion).**  
Let \(F\) be holomorphic in the cut plane \(\mathbb C\setminus(-\infty,0]\) with possible isolated singularities in \(\operatorname{Re}z\le-a_0<0\) and at most polynomial growth at infinity in the cut plane. Suppose that for a finite set of exponents \(\rho_j\notin\mathbb Z_{\le0}\) and coefficients \(d_j\),
\[
F(z)=\sum_{j=1}^{N}d_j z^{-\rho_j}+O\!\left(|z|^{-R}\right)
\qquad(z\to0,\ |\arg z|\le\pi-\delta)
\tag{3.16}
\]
with \(R<1\). Then the inverse Laplace transform satisfies, as \(s\to\infty\),
\[
h(s)=\sum_{j=1}^{N}\frac{d_j}{\Gamma(\rho_j)}s^{\rho_j-1}
+O\!\left(s^{R-1}\right)+O\!\left(e^{-a_0's}\right)
\tag{3.17}
\]
for some \(0<a_0'<a_0\). Positive integer \(\rho_j=n\) are interpreted by residues, \(1/\Gamma(n)=1/(n-1)!\).

**Proof sketch.** For \(s>0\), \(h(s)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}e^{sz}F(z)\,dz\) with \(c>0\). Deform the contour to a Hankel contour around the cut \((-\infty,0]\), together with contours around the isolated singularities in \(\operatorname{Re}z<0\) and a large circle in the left half-plane; the latter and the isolated-singularity contours give \(O(e^{-a_0's})\) (with a harmless polynomial factor absorbed by choosing \(a_0'<a_0\)). On the two sides of the negative real axis write \(z=re^{\pm i\pi}\); for a non-integer power \(z^{-\rho}\) the discontinuity is
\[
(re^{-i\pi})^{-\rho}-(re^{i\pi})^{-\rho}
=2i\sin(\pi\rho)r^{-\rho}.
\]
The Hankel contribution of the term \(d_jz^{-\rho_j}\) is therefore
\[
\frac{d_j}{2\pi i}\int_0^\infty e^{-rs}\,2i\sin(\pi\rho_j)r^{-\rho_j}\,dr
=\frac{d_j\sin(\pi\rho_j)}{\pi}\Gamma(1-\rho_j)s^{\rho_j-1}
=\frac{d_j}{\Gamma(\rho_j)}s^{\rho_j-1},
\]
where the reflection formula \(\Gamma(\rho)\Gamma(1-\rho)=\pi/\sin(\pi\rho)\) was used. (For \(\rho_j=n\in\mathbb Z_{\ge1}\), the cut discontinuity vanishes and the contribution is the residue \(\operatorname{Res}_{z=0}e^{sz}d_jz^{-n}=d_js^{n-1}/(n-1)!\).) For an integer \(\rho_j\le0\), \(z^{-\rho_j}\) is analytic at \(0\) and is already accounted for by a distribution at \(s=0\), with zero contribution for \(s>0\). The remainder \(O(|z|^{-R})\), \(R<1\), is integrable at \(r=0\) along the cut, and Watson's lemma for \(\int_0^\infty e^{-rs}r^{-R}\,dr=\Gamma(1-R)s^{R-1}\) gives \(O(s^{R-1})\). \(\square\)

**Proof of Theorem 2.4.** We apply Lemma 3.1 to (2.9) with principal branch and \(d_{K,M}=-c_{K,M}\), \(\rho_{K,M}=\alpha-K\beta-M\). Since the double series (2.9) converges absolutely for \(|z|<\gamma^{1/\beta}\) in the cut sector \(|\arg z|<\pi\), any finite truncation gives an estimate of the required form. To have an integrable remainder at the origin one retains a finite set \(S\) containing every pair with \(\rho_{K,M}\ge1\); then the first omitted exponent \(R_S<1\) satisfies \(R_S-1<0\), and Lemma 3.1 gives (2.17). This proves the general expansion (2.17).

For (2.13), in the range \(0<\alpha<1\) one has \(\rho_{0,0}=\alpha<1\), so no term with \(\rho\ge1\) exists. Retaining \((0,0)\) and \((0,1)\) gives the two explicit terms and the largest omitted exponent is
\(\rho_{1,0}=\alpha-\beta=2\alpha-2<0\), so \(R_S-1=\rho_{1,0}-1=2\alpha-3\), which is (2.13).

For (2.14), in the range \(1<\alpha<2\) the largest exponent is \(\rho_{0,0}=\alpha\), the next is \(\rho_{1,0}=\alpha-\beta=2\alpha-2\), giving \(s^{2\alpha-3}\). The largest omitted exponent after retaining \((0,0)\) and \((1,0)\) is
\(\max\{\alpha-2\beta,\alpha-1\}=\alpha-\min(2\beta,1)=\alpha-\delta_2\), so Lemma 3.1 (after retaining the finitely many additional terms with \(\rho\ge1\) and bounding them by the largest of them, \(s^{\alpha-\delta_2-1}\)) gives (2.14).

For (2.15), if \(C_\infty=0\), then by (2.10) \(c_{0,0}=c_{1,0}=0\), while \(c_{0,1}=-\gamma^aG_0\). Hence the leading term of (2.9) is
\(F(z)=\gamma^aG_0z^{1-\alpha}+\cdots\), and the inversion rule gives (2.15). \(\square\)

### 3.5 Proof of Proposition 2.7 (the order \(\alpha=1\))

At \(\alpha=1\), (0.1) is \(h''+(3p/t+\gamma)h'=0\). Setting \(v=h'\) gives the linear first-order equation
\(v'/v=-3p/(t_0+s)-\gamma\), so
\[
v(s)=v_0\exp\left(-\gamma s-3p\log\frac{t_0+s}{t_0}\right)
=v_0e^{-\gamma s}\left(\frac{t_0}{t_0+s}\right)^{3p}.
\]
Integrating from \(0\) to \(s\) gives (2.20). Since \(p,\gamma>0\), the integrand is integrable on \([0,\infty)\) and the limit (2.21) exists; the tail estimate (2.22) follows from
\(\int_s^\infty e^{-\gamma u}(t_0+u)^{-3p}du=e^{-\gamma s}s^{-3p}(1/\gamma+O(s^{-1}))\). \(\square\)

---

## 4. Reading of the result and comparison with de Sitter

The theorem identifies the exact effect of replacing de Sitter constant \(H\) by power-law \(H(t)=p/t\) in the superhorizon fractional memory model. The main qualitative conclusion is that the sharp \(\alpha=1\) threshold survives but the \(1<\alpha<2\) behaviour changes from finite plateau to algebraic growth.

- For \(0<\alpha<1\), the operator \(\mathsf D_\alpha\) is lower order than \(\ddot h\) at low frequencies; the branch point \(z=0\) produces the decaying mode \(s^{\alpha-1}\). This parallels the de Sitter decay \(t^{\alpha-1}\) of Part VII Theorem 4.2(1). The coefficient (2.13) depends on the full history through the explicit integral \(C_\infty\).
- For \(1<\alpha<2\), \(\mathsf D_\alpha\) dominates \(\ddot h\) at low frequency. On de Sitter, the constant friction term \(3Hs\) dominates \(s^\alpha\) as \(s\to0\), producing the finite limit \(1/(3H)\). On power-law FLRW, the friction term \(3p/t\) is not a constant multiple of \(s\); its Laplace transform tends to a constant integral, and the branch point \(z=0\) of \(z^\alpha\) survives. The resulting slowest mode is \(s^{\alpha-1}\), which grows when \(\alpha>1\). Only the codimension-one data (2.16) remove this mode, in which case the next branch-cut term \(s^{\alpha-2}\) is decaying.
- At \(\alpha=1\), the local equation gives a finite nonzero limit (2.21), with exponential relaxation of rate \(\gamma\). The relation between the fractional multiplier convention and the classical derivative is stated in Remark 2.8.

As a check of the formulas, setting \(p=0\) (zero friction, flat static background) and \(h_0=0,h_1=1\) in (2.18) gives
\(w^\beta+\gamma\) to the power \(0\), the integral \(\int_0^\infty e^{-t_0w}dw=1/t_0\), exponent \(3p/\beta-1=-1\), and the coefficient \(t_0\gamma^{-1}/t_0\cdot1/\Gamma(\alpha)=1/(\gamma\Gamma(\alpha))\), exactly the small-\(s\) coefficient of the elementary Laplace transform \(F(z)=1/(z^2+\gamma z^\alpha)\sim 1/(\gamma z^\alpha)\). Thus the power-law formula reduces correctly to the frictionless/de Sitter impulse coefficient in the appropriate limit. Similarly, as \(p\to0\) with general data, \(C_\infty=-h_1\) and (2.13)–(2.14) reproduce the exact two-term large-\(s\) expansion of \(\mathcal L^{-1}\{(h_0z+h_1)/(z^2+\gamma z^\alpha)\}\).

---

## 5. Computational verification record

The deterministic script `verify.py` (Python 3, SymPy, mpmath, NumPy/SciPy) performs and asserts the following; complete stdout is saved in `verification_output.txt`.

1. **Symbolic ODE identity.** Using SymPy it verifies
   \[
   \frac{d}{dz}\log\mu=\frac{A'}A-t_0-\frac{3pz}A
   \]
   with \(\mu=z^\alpha e^{-t_0z}(z^\beta+\gamma)^{1-3p/\beta}\), \(A=z^2+\gamma z^\alpha\), and verifies that \(F=-\mathcal H/\mu\), \(\mathcal H'=-G\), satisfies (2.2) identically.
2. **Exact Laplace transform versus direct Volterra solution.** It implements a deterministic product-integration solver for the weakly singular Volterra equation (V) and compares \(h(t_0+s)\) with high-precision numerical Laplace inversion of (2.1) for \(0<\alpha<1\) (and, with the explicit singularity subtraction, for \(1<\alpha<2\)).
3. **Local expansion.** It evaluates the two-variable expansion (2.9)–(2.10) numerically against the exact integral (2.1) at small complex \(z\), checking that the relative error decreases at the predicted power.
4. **Late-time theorem.** Using the exact integral (2.1) and mpmath's Laplace inversion, it checks the leading coefficient (and the second coefficient in both ranges \(0<\alpha<1\) and \(1<\alpha<2\)) at several values of \(s\), verifying that the relative error after the second term decays at the predicted rate and is much smaller than the leading error.
5. **Exceptional data.** It computes the condition (2.16) numerically for \(1<\alpha<2\), verifies \(C_\infty=0\) to numerical precision, and checks the exceptional decay law (2.15).
6. **The order \(\alpha=1\).** It checks the exact formula (2.20) against quadrature and verifies the limit (2.21) and the distributional slope-shift relation \(v_0=h_1-\gamma h_0\).
7. **Scaling and limiting checks.** It verifies the \(p\to0\) impulse-coefficient reduction to \(1/(\gamma\Gamma(\alpha))\) and the time-slice scaling \(h_{\gamma_0,t_0}(t_0+s)=H_{\varepsilon,1}(s/t_0)\) with \(\varepsilon=\gamma_0t_0^{2-\alpha}\).

All assertions pass; the output ends with `ALL CHECKS PASSED`. These checks verify the algebra and asymptotics of the stated linear effective model; they are not numerical relativity simulations and do not verify a fundamental nonlinear theory.

---

## 6. Scope, limitations, and open points

1. **Model.** The result concerns the linear effective tensor equation (0.1) with a phenomenological fractional Kelvin–Voigt memory term, not a covariant nonlinear gravitational theory. It does not address the nonlinear-covariant-completion open point of Part VII.
2. **Background.** Only the exact flat power-law FLRW family \(a(t)\propto t^p\), \(H=p/t\), in the exact superhorizon limit \(k=0\) is treated. The finite-\(k\) mode equation, spatial gradients, and general \(H(t)\) histories (in particular \(\Lambda\)CDM) are not covered. Since \(\Lambda\)CDM approaches de Sitter at late times, one expects the constant-friction classification to be restored at asymptotically late times, but the crossover and uniform asymptotics remain open.
3. **Initial-value formulation.** The causal whole-line operator is used with zero past history before a regular slice \(t_0>0\), i.e. an initial-value/impulse problem starting at \(t_0\). A general pre-existing past history adds a known source term to the Laplace/Volterra equation; the method extends in principle but is not worked out here. The initial slice is at \(t_0>0\), not the Big Bang \(t=0\), where \(H(t)\) is singular.
4. **Order range.** The passive/hyperbolic window \(0<\alpha<2\) is treated. The order \(\alpha=1\) requires the separate local treatment of Proposition 2.7; orders \(\alpha\ge2\) are outside the passive window of Part VII (the principal part is lost) and are not discussed. The boundary \(\alpha=0\) is the classical Bessel case, where the branch points \(w_\pm=\pm i\sqrt\gamma\) reach the imaginary axis and oscillatory terms appear; the algebraic tail statement is specific to \(0<\alpha<2\).
5. **No physical/observational claim and no literature-priority claim.** The result is a mathematical statement about the controlled linear model of Part VII.
6. **Open points.** Natural next questions are: (i) the rigorous late-time asymptotics for \(\Lambda\)CDM or more general \(H(t)\) with \(H(t)\to H_\Lambda>0\); (ii) finite-\(k\) power-law FLRW; (iii) the exceptional-data manifold for more than two initial parameters; and (iv) the Schwarzschild/Eddington–Finkelstein branch-cut tail problem left open in Part VII.

---

## 7. Verification files

- `report.md`: this report.
- `sources.md`: separation of classical, archived, and new material.
- `verify.py`: deterministic symbolic/numerical verification script.
- `verification_output.txt`: saved stdout of `python3 verify.py`, ending with `ALL CHECKS PASSED`.
