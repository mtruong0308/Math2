# Operator-order and self-adjoint-extension classification for the Wheeler–DeWitt minisuperspace Hamiltonian on the half-line

**Member:** `m6`  
**Swarm:** `smy55p1ko`  
**Direction:** `d8` (Target P6, Part IV quantum minisuperspace)  
**Status:** one self-contained theorem package settling the operator-order/self-adjoint-extension part of Part IV Open point 5 for the local (α=1) archived minisuperspace constraint. No literature-priority claim is made.

---

## 0. Result in one paragraph

Part IV of the archived fractional-GR volume reduced the flat FLRW minisuperspace action to the half-line variable \(q=a^{3/2}>0\) and explicitly left open the quantum Wheeler–DeWitt problem: “operator-order prescriptions and self-adjoint extensions on the half-line \(a>0\)” (Open point 5). For the local archived constraint
\[
H=-\frac{p_q^2}{4B}+V_0(\rho_\Lambda q^2+\rho_{m0})=0,\qquad B=\frac{V_0}{6\pi G},
\]
we prove the following complete classification. Every symmetric divergence-form operator ordering of the archived kinetic term on \(L^2((0,\infty),a^\beta da)\), \(\beta>-1\), is unitarily equivalent on the DeWitt Hilbert space \(L^2((0,\infty),dq)\) to
\[
\eta\Bigl(\frac{d^2}{dq^2}-\frac{g_\beta}{q^2}\Bigr),\qquad
\eta=\frac{\hbar^2}{4B}=\frac{3\pi G\hbar^2}{2V_0},\qquad
g_\beta=\frac{(2\beta-1)(2\beta-7)}{36}.
\]
Writing \(g_\beta=\nu_\beta^2-\tfrac14\), one has \(\nu_\beta=|\beta-2|/3\). The endpoint \(q=0\) is limit-circle (deficiency indices \((1,1)\), a \(U(1)\) family of self-adjoint extensions) exactly for \(-1<\beta<5\), and limit-point (essentially self-adjoint, unique extension) for \(\beta\ge 5\); the threshold \(\beta=5\) is \(g=3/4\), \(\nu=1\). The Hardy threshold is \(\beta=2\) (\(g=-1/4\)); for \(g<-1/4\) no self-adjoint realization of the positive spectral operator is bounded below. For \(\rho_\Lambda>0\) and \(\rho_{m0}\ge0\), the Friedrichs extension has the exact spectrum
\[
E_n^{\mathrm F}=V_0\rho_{m0}+2\eta\omega(2n+1+\nu)
=V_0\rho_{m0}+\frac{\sqrt3}{2}\hbar\sqrt\Lambda\,(2n+1+\nu),
\qquad \omega=\sqrt{\frac{V_0\rho_\Lambda}{\eta}},
\]
and for \(-1/4<g<3/4\) the singular extension has \(E_n^{\mathrm S}=V_0\rho_{m0}+2\eta\omega(2n+1-\nu)\); every extension is described by an explicit secular equation. For the Lorentzian constraint operator \(\mathcal W_g=\eta(d^2/dq^2-g/q^2)+V\) itself, no self-adjoint realization has a normalizable zero mode, and for \(\rho_\Lambda>0\) every realization has purely continuous spectrum \(\mathbb R\). Explicitly, the DeWitt ordering \(\beta=\tfrac12\) gives \(g=0\), \(\nu=\tfrac12\) and a Dirichlet-versus-Neumann ground-state splitting \(2\eta\omega=\tfrac{\sqrt3}{2}\hbar\sqrt\Lambda\), while the flat \(a\)-measure ordering \(\beta=0\) gives \(g=\tfrac7{36}\), \(\nu=\tfrac23\), shifting the Friedrichs ground energy by \(\eta\omega/3=\tfrac{\sqrt3}{12}\hbar\sqrt\Lambda\).

---

## 1. Archived minisuperspace model and conventions

We use verbatim the classical reduction of Part IV of `results/fractional_general_relativity_findings.tex` and `.ultramath/smy3iinmw/m6/report.md` (equations (1.1)–(1.9)), not re-proved here. With \(c=1\), spatially flat FLRW on \(\mathbb T^3\) of coordinate volume \(V_0\), lapse \(N\), scale factor \(a>0\),
\[
ds^2=-N(t)^2dt^2+a(t)^2\delta_{ij}dx^idx^j,
\]
the Einstein–Hilbert plus dust action is
\[
S_0=\int dt\left[-A\,a\,\frac{\dot a^2}{N}-V_0N\,U(a)\right],
\qquad A=\frac{3V_0}{8\pi G},\quad U(a)=\rho_\Lambda a^3+\rho_{m0}.
\tag{1.1}
\]
With
\[
q:=a^{3/2}>0,\qquad B:=\frac{V_0}{6\pi G},
\tag{1.2}
\]
one has \(A\,a\dot a^2=\tfrac49 A\dot q^2=B\dot q^2\), hence
\[
S_0=\int dt\left[-B\,\frac{\dot q^2}{N}-V_0N\bigl(\rho_\Lambda q^2+\rho_{m0}\bigr)\right].
\tag{1.3}
\]
The canonical momentum and Hamiltonian constraint are
\[
p_q=\frac{\partial L}{\partial\dot q}=-\frac{2B\dot q}{N},\qquad
H=-\frac{p_q^2}{4B}+V(q)=0,\qquad
V(q):=V_0(\rho_\Lambda q^2+\rho_{m0}).
\tag{1.4}
\]
The DeWitt minisuperspace metric is \(G_{aa}=-2Aa\), so its volume element is \(|G_{aa}|^{1/2}da\propto a^{1/2}da=(2/3)^{-1}dq\); the natural Hilbert space is therefore
\[
\mathcal H=L^2((0,\infty),dq).
\tag{1.5}
\]
We also record the two exact constant identities
\[
\frac{9}{16A}=\frac{1}{4B},\qquad
\eta:=\frac{\hbar^2}{4B}=\frac{3\pi G\hbar^2}{2V_0}.
\tag{1.6}
\]
Quantizing \(p_q=-i\hbar\,d/dq\) in the naive DeWitt ordering gives the Wheeler–DeWitt differential expression
\[
\mathcal W_0=\eta\frac{d^2}{dq^2}+V(q)=-\frac{\hbar^2}{4B}\frac{d^2}{dq^2}+V_0(\rho_\Lambda q^2+\rho_{m0}).
\tag{1.7}
\]
We study all self-adjoint realizations of (1.7), and of its one-parameter operator-order deformation, on the half-line. In addition, to display the spectral effect of the extension choice we use the positive-sign (confining) spectral comparison operator
\[
\mathcal E_g:=-\eta\Bigl(\frac{d^2}{dq^2}-\frac{g}{q^2}\Bigr)+V(q)
=-\eta\frac{d^2}{dq^2}+\eta\frac{g}{q^2}+V_0(\rho_\Lambda q^2+\rho_{m0}),
\tag{1.8}
\]
whose kinetic term is the negative of that of \(\mathcal W_g=\eta(d^2/dq^2-g/q^2)+V(q)\). The sign of a differential expression does not affect its limit-point/limit-circle classification, and \(\mathcal E_g\) has the standard Schrödinger form to which Friedrichs theory applies. The physical Lorentzian constraint results are stated separately in Theorem 6 below.

All potentials are real and nonnegative for \(\rho_\Lambda,\rho_{m0}\ge0\). The case \(\rho_\Lambda>0\) is the confining case in which \(\mathcal E_g\) has compact resolvent and discrete spectrum.

---

## 2. Complete family of symmetric divergence-form operator orderings

### Theorem 1 (operator-order normal form)

Let \(\beta>-1\), so that \(a^\beta da\) is locally finite at \(a=0\), and let
\[
\mathcal H_\beta=L^2((0,\infty),a^\beta da).
\]
The unique symmetric divergence-form quantization of the archived kinetic term on \(\mathcal H_\beta\) with the classical principal symbol \(-\frac{\hbar^2}{4Aa}\xi^2\) is
\[
\widehat T_\beta
=\frac{\hbar^2}{4A}\,a^{-\beta}\partial_a\bigl(a^{\beta-1}\partial_a\bigr),
\tag{2.1}
\]
acting on \(C_c^\infty(0,\infty)\). Set
\[
\kappa:=\frac{2\beta-1}{6},\qquad
g_\beta:=\kappa(\kappa-1)=\frac{(2\beta-1)(2\beta-7)}{36},
\qquad \nu_\beta:=\sqrt{g_\beta+\frac14}=\frac{|\beta-2|}{3}.
\tag{2.2}
\]
The unitary map \(U_\beta:\mathcal H_\beta\to\mathcal H=L^2((0,\infty),dq)\),
\[
(U_\beta f)(q)=\Bigl(\frac23\Bigr)^{1/2}q^\kappa\,f(q^{2/3}),
\tag{2.3}
\]
satisfies
\[
U_\beta\widehat T_\beta U_\beta^{-1}
=\eta\Bigl(\frac{d^2}{dq^2}-\frac{g_\beta}{q^2}\Bigr).
\tag{2.4}
\]
In particular:

1. \(\beta=\tfrac12\) (the DeWitt measure \(a^{1/2}da\propto dq\)) gives \(g=0\), \(\nu=\tfrac12\), and \(\widehat T_{1/2}=\eta\,d^2/dq^2\).
2. \(\beta=0\) (flat \(a\)-measure \(da\)) gives \(g=\tfrac7{36}\), \(\nu=\tfrac23\).
3. \(\beta=2\) gives \(g=-\tfrac14\), \(\nu=0\) (the critical Hardy value).
4. \(\beta=5\) gives \(g=\tfrac34\), \(\nu=1\) (the limit-point threshold).
5. For all \(\beta>-1\), \(g_\beta\ge-\tfrac14\); hence all these orderings are at or above the Hardy threshold.

**Proof.** Symmetry on \(\mathcal H_\beta\): for \(f,g\in C_c^\infty(0,\infty)\),
\[
\langle f,\widehat T_\beta g\rangle_\beta
=\frac{\hbar^2}{4A}\int_0^\infty \overline f\,\partial_a(a^{\beta-1}\partial_a g)\,da
=-\frac{\hbar^2}{4A}\int_0^\infty a^{\beta-1}\overline{f'}\,g'\,da
=\langle \widehat T_\beta f,g\rangle_\beta,
\]
with vanishing boundary terms. The principal symbol of (2.1) is computed on \(e^{i\xi a}\):
\[
a^{-\beta}\partial_a(a^{\beta-1}\partial_a e^{i\xi a})
=\Bigl[a^{-1}(i\xi)^2+O(\xi)\Bigr]e^{i\xi a}
=-a^{-1}\xi^2 e^{i\xi a}+\cdots,
\]
so multiplying by \(\hbar^2/(4A)\) gives the archived symbol \(-\hbar^2\xi^2/(4Aa)\). Conversely, if a symmetric divergence-form operator on \(\mathcal H_\beta\) has the form \(-w^{-1}\partial_a(p\partial_a)\) with \(w=a^\beta\), symmetry is automatic and matching its principal symbol \(-p/w\,\xi^2\) to \(-\hbar^2\xi^2/(4Aa)\) forces \(p\propto a^{\beta-1}\); fixing the constant gives (2.1).

Now put \(q=a^{3/2}\), so \(a=q^{2/3}\), \(\partial_a=\frac32 q^{1/3}\partial_q\). A direct computation gives
\[
a^{-\beta}\partial_a(a^{\beta-1}\partial_a)
=\frac94 q^{(1-2\beta)/3}\partial_q\bigl(q^{(2\beta-1)/3}\partial_q\bigr)
=\frac94\Bigl(\partial_q^2+\frac{2\beta-1}{3q}\partial_q\Bigr).
\]
Since \(\kappa=(2\beta-1)/6\), this first-order term is \(2\kappa/q\). Conjugating by \(q^\kappa\) gives, for every \(f\in C_c^\infty(0,\infty)\),
\[
q^\kappa\Bigl(\partial_q^2+\frac{2\kappa}{q}\partial_q\Bigr)q^{-\kappa}f
=f''+\frac{\kappa(1-\kappa)}{q^2}f
=f''-\frac{g_\beta}{q^2}f,
\]
because \(g_\beta=\kappa(\kappa-1)\). Multiplying by \(\hbar^2/(4A)\) and using \(\frac94\frac{\hbar^2}{4A}=\frac{9\hbar^2}{16A}=\frac{\hbar^2}{4B}=\eta\) from (1.6) gives (2.4). Finally
\[
g_\beta+\frac14=\frac{(2\beta-1)(2\beta-7)+9}{36}
=\frac{4\beta^2-16\beta+16}{36}
=\frac{(\beta-2)^2}{9},
\]
which proves the formula for \(\nu_\beta\); the special values follow by substitution. \(\square\)

**Remark 2.1.** Once the classical principal symbol and symmetry are fixed, the operator-order ambiguity in this divergence-form class is exactly the real parameter \(\beta>-1\) (equivalently \(g_\beta\ge-\frac14\) in the standard inverse-square coefficient \(g\)). The usual DeWitt ordering is \(\beta=\frac12\); quantizing on the flat scale-factor measure \(da\) is \(\beta=0\). Changing \(\beta\) is a unitary change of the wavefunction normalisation together with a finite shift of the inverse-square potential; it is not invisible on the half-line, because it changes the endpoint index \(\nu_\beta\).

---

## 3. Limit-point/limit-circle classification and deficiency indices

### Theorem 2 (sharp threshold at \(\beta=5\), equivalently \(g=3/4\))

Let \(g\in\mathbb R\) and let
\[
\mathcal W_g=\eta\Bigl(\frac{d^2}{dq^2}-\frac{g}{q^2}\Bigr)+V(q),
\qquad
\mathcal E_g=-\eta\Bigl(\frac{d^2}{dq^2}-\frac{g}{q^2}\Bigr)+V(q),
\tag{3.1}
\]
with \(V(q)=V_0(\rho_\Lambda q^2+\rho_{m0})\), \(\rho_\Lambda,\rho_{m0}\ge0\), and \(\eta>0\). Let \(T_g^{\min}\) be the minimal symmetric operator defined by either expression on \(C_c^\infty(0,\infty)\) and \(L^2((0,\infty),dq)\). Then:

1. The endpoint \(q=0\) is limit-circle iff \(g<\tfrac34\) and limit-point iff \(g\ge\tfrac34\).
2. The endpoint \(q=\infty\) is limit-point for every \(g\in\mathbb R\).
3. Consequently the deficiency indices of \(T_g^{\min}\) are
\[
(n_+,n_-)=
\begin{cases}
(1,1), & g<\tfrac34,\\[2mm]
(0,0), & g\ge\tfrac34.
\end{cases}
\tag{3.2}
\]
Thus for \(g\ge\tfrac34\) (in particular for \(\beta\ge5\) in the divergence-form family) both operators are essentially self-adjoint on \(C_c^\infty(0,\infty)\) and have a unique self-adjoint extension. For \(g<\tfrac34\) every self-adjoint extension is determined by one real boundary condition between the two local Frobenius solutions at \(q=0\); the extensions form a \(U(1)\cong\mathbb{RP}^1\) family.

**Proof.** Near \(q=0\), the potential \(V(q)/\eta\) is bounded (indeed \(V(q)=V_0\rho_{m0}+O(q^2)\)), so the indicial equation of either sign is \(r(r-1)=g\). Its roots satisfy \(r_\pm=\frac12\pm\nu\) with \(\nu^2=g+\frac14\) when \(g\ge-\frac14\); at \(g=-\frac14\) they are \(r=\frac12,\frac12\) with second solution \(q^{1/2}\log q\); for \(g<-\frac14\) they are \(r_\pm=\frac12\pm i\tau\), \(\tau=\sqrt{-g-\frac14}\). Standard Frobenius theory gives two linearly independent solutions asymptotic to these powers as \(q\downarrow0\). A function \(|q^r|^2=q^{2\operatorname{Re}r}\) is square-integrable on \((0,1)\) iff \(\operatorname{Re}r>-\frac12\). For \(g\ge-\frac14\), \(r_+=\frac12+\nu>-\frac12\) always, while \(r_-=\frac12-\nu>-\frac12\) iff \(\nu<1\), i.e. \(g<\frac34\). At \(\nu=1\) (\(g=\frac34\)) the second solution is square-integrable only logarithmically: \(\int_0^1 q^{-1}dq=\infty\). For \(g<-\frac14\), \(\operatorname{Re}r_\pm=\frac12>-\frac12\), so both solutions are square-integrable. Hence \(q=0\) is limit-circle exactly for \(g<\frac34\).

At infinity, put \(x=\sqrt{\omega}q\) when \(\rho_\Lambda>0\), \(\omega=\sqrt{V_0\rho_\Lambda/\eta}\). The equations for \(\mathcal E_g\) and \(\mathcal W_g\) become, up to a bounded constant shift in the spectral parameter,
\[
u''=\bigl(x^2+O(1)+O(x^{-2})\bigr)u\quad(\mathcal E_g),\qquad
u''+\bigl(x^2+O(1)+O(x^{-2})\bigr)u=0\quad(\mathcal W_g).
\tag{3.3}
\]
The standard Liouville–WKB asymptotics (obtained by the Liouville transform \(t=\frac12x^2+\cdots\), or by substitution of the asymptotic series) give, for \(x\to\infty\),
\[
u_\pm(x)=x^{-1/2}e^{\pm x^2/2}\bigl(1+O(x^{-2})\bigr)
\quad\text{for the first equation},
\]
\[
u_\pm(x)=x^{-1/2}e^{\pm i(x^2/2+\cdots)}\bigl(1+O(x^{-2})\bigr)
\quad\text{for the second}.
\tag{3.4}
\]
In the first case one solution decays and is in \(L^2\), while the other grows; in the second case both solutions have \(|u_\pm(x)|^2\asymp x^{-1}\), whose integral over \((1,\infty)\) diverges logarithmically. Thus \(q=\infty\) is limit-point in both cases. When \(\rho_\Lambda=0\), the same conclusion follows from the elementary asymptotics of \(u''=(\kappa+O(q^{-2}))u\) and \(u''+(\kappa+O(q^{-2}))u=0\) for a constant \(\kappa\): an exponential dichotomy when \(\kappa>0\) in the first case (and an oscillatory bounded-amplitude solution when \(\kappa<0\)), the reverse in the second, and power solutions when \(\kappa=0\).

The deficiency-index statement is the Weyl limit-point/limit-circle theorem: with one limit-circle and one limit-point endpoint the deficiency indices are \((1,1)\); with both limit-point they are \((0,0)\). The parametrisation of extensions by a real boundary condition follows from the same theorem (the boundary form is a nondegenerate symplectic form on the two-dimensional space of local solutions at \(q=0\)). \(\square\)

### Corollary 2.2 (the archived divergence-form orderings)

For the family \(\widehat T_\beta\), \(\beta>-1\), of Theorem 1:
\[
\nu_\beta=\frac{|\beta-2|}{3};\qquad
q=0\text{ is limit-circle}\iff -1<\beta<5,\qquad
q=0\text{ is limit-point}\iff \beta\ge5.
\tag{3.5}
\]
In particular, the DeWitt ordering \(\beta=\frac12\) and the flat-measure ordering \(\beta=0\) both require a self-adjoint extension; the critical Hardy case is \(\beta=2\), and \(\beta=5\) is the first ordering in this family that is essentially self-adjoint.

---

## 4. Hardy threshold and semiboundedness

### Theorem 3 (Hardy threshold at \(g=-1/4\))

For the positive operator \(\mathcal E_g\) of (3.1):

1. If \(g\ge-\frac14\), the quadratic form
\[
\mathfrak q_g[u]
=\eta\int_0^\infty\Bigl(|u'(q)|^2+g\,\frac{|u(q)|^2}{q^2}\Bigr)\,dq
+\int_0^\infty V(q)|u(q)|^2\,dq
\tag{4.1}
\]
is nonnegative and closable on \(C_c^\infty(0,\infty)\); its Friedrichs extension is a nonnegative self-adjoint operator with form domain \(\operatorname{Dom}(\mathfrak q_g)\).
2. If \(g<-\frac14\), \(\mathfrak q_g\) is unbounded below on \(C_c^\infty(0,\infty)\), and every self-adjoint extension of \(T_g^{\min}\) for \(\mathcal E_g\) is unbounded below.

**Proof.** For \(u\in C_c^\infty(0,\infty)\) we have the exact Hardy identity
\[
\int_0^\infty |u'(q)|^2dq-\frac14\int_0^\infty\frac{|u(q)|^2}{q^2}dq
=\int_0^\infty\left|u'(q)-\frac{u(q)}{2q}\right|^2dq\ge0.
\tag{4.2}
\]
Indeed the cross term is
\[
-\operatorname{Re}\int_0^\infty \frac{u'(q)\overline{u(q)}}{q}dq
=-\frac12\int_0^\infty\frac{(|u|^2)'}{q}dq
=-\frac12\left[\frac{|u|^2}{q}\right]_0^\infty
-\frac12\int_0^\infty\frac{|u|^2}{q^2}dq
=-\frac12\int_0^\infty\frac{|u|^2}{q^2}dq,
\]
with the boundary term zero for compact support; combining gives (4.2). Thus for \(g\ge-\frac14\),
\[
\eta\int\bigl(|u'|^2+g|u|^2/q^2\bigr)dq
=\eta\int\left|u'-\frac{u}{2q}\right|^2dq
+\eta\Bigl(g+\frac14\Bigr)\int\frac{|u|^2}{q^2}dq\ge0.
\tag{4.3}
\]
Since \(V\ge0\), \(\mathfrak q_g\ge0\); closability is standard for a nonnegative form obtained from a symmetric nonnegative differential expression (the form is lower semicontinuous in the norm \(\mathfrak q_g[u]+\|u\|_2^2\); equivalently, it is the restriction to \(C_c^\infty\) of a closed form on the inverse-square Sobolev space).

If \(g=-\frac14-\delta\) with \(\delta>0\), choose \(p\in(\frac12,-2g)=(\frac12,\frac12+2\delta)\). For \(u(q)=q^p e^{-q}\) we have \(u\in H^1(0,\infty)\) and
\[
\int_0^\infty\frac{|u(q)|^2}{q^2}\,dq
=\int_0^\infty q^{2p-2}e^{-2q}\,dq<\infty,
\qquad
\int_0^\infty|u'(q)|^2\,dq
=\frac{p}{2}\int_0^\infty\frac{|u(q)|^2}{q^2}\,dq.
\tag{4.4}
\]
Indeed, with the Gamma weight \(q^{2p-2}e^{-2q}\), writing \(u'=q^{p-1}(p-q)e^{-q}\) gives
\[
\int|u'|^2=\int q^{2p-2}(p-q)^2e^{-2q}dq,
\]
and under the probability density proportional to \(q^{2p-2}e^{-2q}\) (shape \(2p-1\), rate \(2\)), \(q\) has mean \(p-\tfrac12\) and variance \((2p-1)/4\), so \(\mathbb E[(p-q)^2]=\tfrac14+\tfrac{2p-1}{4}=\tfrac p2\); hence the ratio is \(p/2\). Therefore
\[
\int_0^\infty\Bigl(|u'(q)|^2+g\,\frac{|u(q)|^2}{q^2}\Bigr)\,dq
=\Bigl(\frac{p}{2}+g\Bigr)\int_0^\infty\frac{|u(q)|^2}{q^2}\,dq<0,
\tag{4.5}
\]
because \(p<-2g\). Truncating \(u\) smoothly at infinity if desired, and then setting \(u_\varepsilon(q)=\varepsilon^{-1/2}u(q/\varepsilon)\), gives
\[
\frac{\mathfrak q_g[u_\varepsilon]}{\|u_\varepsilon\|_2^2}
=\varepsilon^{-2}\frac{\eta\int(|u'|^2+g|u|^2/q^2)dq}{\|u\|_2^2}
+\frac{\int V(\varepsilon q)|u(q)|^2dq}{\|u\|_2^2}
\longrightarrow-\infty
\qquad(\varepsilon\downarrow0),
\tag{4.6}
\]
since \(V(\varepsilon q)\to V_0\rho_{m0}\) boundedly on the support of \(u\) while the first term is negative of order \(\varepsilon^{-2}\).
Finally, every self-adjoint extension \(L\) of \(T_g^{\min}\) contains \(C_c^\infty(0,\infty)\) in its domain and agrees with the differential expression there, so \(\langle u,L u\rangle=\mathfrak q_g[u]\) for \(u\in C_c^\infty(0,\infty)\). Choosing (after the harmless truncation at infinity) \(u=u_\varepsilon\) shows that \(L\) is not bounded below. \(\square\)

---

## 5. Exact spectra for the positive spectral operator

In this section assume \(\rho_\Lambda>0\) and \(\rho_{m0}\ge0\). Define
\[
\omega:=\sqrt{\frac{V_0\rho_\Lambda}{\eta}}>0,\qquad
2\eta\omega=\hbar\sqrt{6\pi G\rho_\Lambda}
=\frac{\sqrt3}{2}\hbar\sqrt\Lambda,
\tag{5.1}
\]
where the last equality uses \(\rho_\Lambda=\Lambda/(8\pi G)\).

### Theorem 4 (Friedrichs and singular spectra)

Let \(g\ge-\frac14\) and set \(\nu=\sqrt{g+\frac14}\ge0\). For the operator
\[
\mathcal E_g=-\eta\frac{d^2}{dq^2}+\eta\frac{g}{q^2}+V_0(\rho_\Lambda q^2+\rho_{m0})
\tag{5.2}
\]
on \(L^2((0,\infty),dq)\):

1. The Friedrichs extension (which is the unique self-adjoint extension when \(g\ge\frac34\), i.e. \(\nu\ge1\)) has simple eigenvalues
\[
E_n^{\mathrm F}
=V_0\rho_{m0}+2\eta\omega(2n+1+\nu),
\qquad n=0,1,2,\ldots,
\tag{5.3}
\]
with eigenfunctions
\[
\psi_n^{\mathrm F}(q)
=q^{\nu+1/2}e^{-\omega q^2/2}L_n^{(\nu)}(\omega q^2).
\tag{5.4}
\]
2. If \(-\frac14<g<\frac34\) (equivalently \(0<\nu<1\)), there is a second distinguished self-adjoint extension, the singular (small-exponent) extension whose domain contains the branch \(q^{1/2-\nu}\), with simple eigenvalues
\[
E_n^{\mathrm S}
=V_0\rho_{m0}+2\eta\omega(2n+1-\nu),
\qquad n=0,1,2,\ldots,
\tag{5.5}
\]
and eigenfunctions
\[
\psi_n^{\mathrm S}(q)
=q^{1/2-\nu}e^{-\omega q^2/2}L_n^{(-\nu)}(\omega q^2).
\tag{5.6}
\]
3. At the critical Hardy value \(g=-\frac14\) (\(\nu=0\)), the Friedrichs extension has
\[
E_n^{\mathrm F}=V_0\rho_{m0}+2\eta\omega(2n+1),\qquad
\psi_n^{\mathrm F}(q)=q^{1/2}e^{-\omega q^2/2}L_n^{(0)}(\omega q^2).
\tag{5.7}
\]

All these eigenvalues are positive (strictly above \(V_0\rho_{m0}\)); the Friedrichs eigenvalues have gap \(2\eta\omega(1+\nu)\) above \(V_0\rho_{m0}\).

**Proof.** Put \(x=\sqrt{\omega}q\) and \(\epsilon=(E-V_0\rho_{m0})/(\eta\omega)\). Then \(\mathcal E_g\psi=E\psi\) becomes
\[
-u''(x)+\frac{\nu^2-\frac14}{x^2}u(x)+x^2u(x)=\epsilon\,u(x),
\qquad u(x)=\psi(x/\sqrt\omega).
\tag{5.8}
\]
For integer \(n\ge0\), the associated Laguerre polynomial \(L_n^{(\nu)}\) satisfies the Laguerre equation
\[
x y''+(\nu+1-x)y'+ny=0.
\]
Direct substitution of \(u_n(x)=x^{\nu+1/2}e^{-x^2/2}L_n^{(\nu)}(x^2)\) into (5.8) gives
\[
-u_n''+\Bigl(\frac{\nu^2-\frac14}{x^2}+x^2\Bigr)u_n=2(2n+1+\nu)u_n,
\tag{5.9}
\]
as verified either by the chain rule or symbolically in `verify.py`. Returning to \(q=x/\sqrt\omega\) gives (5.3)–(5.4), with \(\epsilon\omega=2\omega(2n+1+\nu)\) and \(\eta\omega\epsilon=2\eta\omega(2n+1+\nu)\).

For the choice \(u\sim x^{1/2+\nu}\) at the origin, standard Sturm–Liouville theory identifies the Friedrichs extension when \(-\frac14\le g<\frac34\): the form closure of \(C_c^\infty\) cannot contain the singular branch \(x^{1/2-\nu}\) (for \(0<\nu<1\)) or the logarithmic branch at \(\nu=0\), so \(\operatorname{Dom}(\mathcal E_g^{\mathrm F})\) consists precisely of the functions whose decaying-at-infinity solution has zero coefficient of \(x^{1/2-\nu}\) (respectively of \(x^{1/2}\log x\)). The functions (5.4) have exactly the regular branch \(q^{1/2+\nu}\) at \(0\) and decay at infinity, so they belong to the Friedrichs domain and are eigenfunctions. For \(g\ge\frac34\) there is no boundary condition to impose and these are the unique eigenfunctions.

For \(0<\nu<1\), the functions (5.6) have the pure small branch \(q^{1/2-\nu}\in L^2(0,1)\) (since \(1/2-\nu>-1/2\)), decay at infinity, and satisfy the same differential equation because \(\nu^2\) is unchanged under \(\nu\mapsto-\nu\). The boundary condition that kills the \(q^{1/2+\nu}\) coefficient is a Lagrangian (self-adjoint) boundary condition at the limit-circle endpoint, so (5.6) are the eigenfunctions of a self-adjoint extension. At \(\nu=0\) equation (5.9) remains valid and gives (5.7).

Finally, the functions \(\{x^{\nu/2}e^{-x/2}L_n^{(\nu)}(x)\}_{n\ge0}\) form the standard Laguerre orthogonal basis of \(L^2((0,\infty),dx)\) for every \(\nu>-1\) (with weight \(x^\nu e^{-x}\)); in the variable \(x=\omega q^2\), with \(dq=(2\sqrt{\omega x})^{-1}dx\), the unitary map \(\psi\mapsto (2\sqrt{\omega})^{-1/2}x^{-1/4}\psi\) sends the functions (5.4) to constant multiples of this basis, and the functions (5.6) similarly use \(\nu\mapsto-\nu\in(-1,0)\). Hence the listed eigenfunctions are complete in \(L^2((0,\infty),dq)\). Since they are orthogonal eigenfunctions of a self-adjoint operator, their eigenvalues are the entire spectrum and are simple. Positivity follows from \(2n+1\pm\nu>0\) for \(n\ge0\), \(0\le\nu<1\). \(\square\)

### Theorem 5 (secular equation for every self-adjoint extension)

Assume \(\rho_\Lambda>0\), \(-\frac14<g<\frac34\), and \(0<\nu=\sqrt{g+\frac14}<1\). For every real \(E\), the unique (up to scalar) solution of \(\mathcal E_g u=Eu\) decaying at infinity is
\[
u_E(q)=x^{\nu+1/2}e^{-x^2/2}
U\!\left(a(E),1+\nu,x^2\right),
\qquad x=\sqrt{\omega}q,
\tag{5.10}
\]
where
\[
a(E):=\frac{1+\nu}{2}-\frac{E-V_0\rho_{m0}}{4\eta\omega},
\tag{5.11}
\]
and \(U\) is the confluent hypergeometric function of the second kind. As \(x\downarrow0\),
\[
U(a,1+\nu,x^2)
=\frac{\Gamma(-\nu)}{\Gamma(a-\nu)}+\frac{\Gamma(\nu)}{\Gamma(a)}x^{-2\nu}+O(x^{2-2\nu}),
\tag{5.12}
\]
so the decaying solution has small-\(q\) expansion
\[
u_E(q)=\omega^{\nu/2+1/4}A(E)\,q^{1/2+\nu}
+\omega^{1/4-\nu/2}B(E)\,q^{1/2-\nu}
+o(q^{1/2+2-\nu}),
\tag{5.13}
\]
with
\[
A(E)=\frac{\Gamma(-\nu)}{\Gamma(a(E)-\nu)},\qquad
B(E)=\frac{\Gamma(\nu)}{\Gamma(a(E))}.
\tag{5.14}
\]
Since \(\omega>0\) is fixed, every self-adjoint extension of \(\mathcal E_g\) is specified by a real pair \((\alpha,\beta)\ne(0,0)\) in a boundary condition
taking the same form in the rescaled coefficients \(\omega^{\pm\nu/2+1/4}A,\omega^{1/4\mp\nu/2}B\), equivalently (after absorbing these fixed nonzero powers into \(\alpha,\beta\)) in the boundary condition
\[
\alpha A(E)+\beta B(E)=0,
\tag{5.15}
\]
and its eigenvalues are exactly the real zeros of
\[
\boxed{\;
\alpha\,\frac{\Gamma(-\nu)}{\Gamma(a(E)-\nu)}
+\beta\,\frac{\Gamma(\nu)}{\Gamma(a(E))}=0,
\qquad
a(E)=\frac{1+\nu}{2}-\frac{E-V_0\rho_{m0}}{4\eta\omega}.
\;}
\tag{5.16}
\]
The choice \((\alpha,\beta)=(0,1)\) gives the Friedrichs extension (5.3); the choice \((1,0)\) gives the singular extension (5.5). Each extension has discrete spectrum with compact resolvent.

**Proof.** Equation (5.10) is the standard decaying solution of the Kummer equation obtained from (5.8) by setting \(z=x^2\); \(U(a,b,z)\sim z^{-a}\) as \(z\to\infty\), so \(u_E\) decays like a Gaussian for every real \(E\). The connection formula (5.12) is the standard small-\(z\) expansion of \(U\) for \(b=1+\nu\), \(0<\nu<1\) (the omitted terms are analytic in \(z\) times the two displayed powers).

At the limit-circle endpoint \(q=0\), the boundary form for two solutions with small-\(q\) expansions \(C_+q^{1/2+\nu}+C_-q^{1/2-\nu}\) is proportional to
\[
\lim_{q\downarrow0}q\bigl(u'\bar v-u\bar v'\bigr)
=2\nu\bigl(C_+(u)\overline{C_-(v)}-C_-(u)\overline{C_+(v)}\bigr),
\]
which is nondegenerate. A maximal isotropic (Lagrangian) subspace of \(\mathbb C^2\) for this symplectic form is given by a real linear equation \(\alpha C_++\beta C_-=0\) with \((\alpha,\beta)\in\mathbb R^2\setminus\{0\}\); this is the standard Weyl–Titchmarsh parametrization of all self-adjoint extensions. Since \(u_E\) is the unique decaying solution, \(E\) is an eigenvalue of the extension iff its coefficients satisfy (5.15), which, by (5.14), is (5.16).

For the confining potential \(V(q)=V_0\rho_\Lambda q^2+\cdots\to+\infty\), every self-adjoint realization of \(\mathcal E_g\) has compact resolvent (the resolvent is a Hilbert–Schmidt integral operator for large negative spectral parameter, by the standard Sturm–Liouville estimate), so the zeros of (5.16) are a discrete sequence exhausting the spectrum. For \((\alpha,\beta)=(0,1)\), \(B(E)=0\) means \(\Gamma(\nu)/\Gamma(a)=0\), i.e. \(1/\Gamma(a)=0\), so \(a=-n\), giving \(E=E_n^{\mathrm F}\). For \((1,0)\), \(A(E)=0\) means \(1/\Gamma(a-\nu)=0\), so \(a=\nu-n\), giving \(E=E_n^{\mathrm S}\). \(\square\)

**Remark 5.1.** At \(\nu=\frac12\) (\(g=0\), the DeWitt ordering), \(x^{1/2\pm\nu}=x,\ 1\), so the boundary condition (5.15) is exactly the Robin condition \(\psi'(0)=\lambda\psi(0)\) in the scaled variable with \(\lambda=-\beta/\alpha\) (when \(\alpha\ne0\)); in particular the Friedrichs extension is the Dirichlet condition \(\psi(0)=0\) and the singular extension is the Neumann condition \(\psi'(0)=0\). At \(\nu=\frac12\) the two spectra are \(E_n^{\mathrm F}=V_0\rho_{m0}+\eta\omega(4n+3)\) and \(E_n^{\mathrm S}=V_0\rho_{m0}+\eta\omega(4n+1)\).

---

## 6. The Lorentzian Wheeler–DeWitt constraint: no normalizable zero mode

### Theorem 6 (spectrum of the Lorentzian constraint operator)

Let
\[
\mathcal W_g=\eta\Bigl(\frac{d^2}{dq^2}-\frac{g}{q^2}\Bigr)+V_0(\rho_\Lambda q^2+\rho_{m0}),
\qquad g\in\mathbb R,
\]
on \(L^2((0,\infty),dq)\).

1. If \(\rho_\Lambda>0\) and \(\rho_{m0}\ge0\), then for every self-adjoint realization \(W\) of \(\mathcal W_g\) (unique for \(g\ge\frac34\), any of the extension family for \(g<\frac34\)),
\[
\sigma(W)=\mathbb R\quad\text{and}\quad \sigma_{\mathrm{point}}(W)=\varnothing.
\tag{6.1}
\]
In particular \(\ker W=\{0\}\): the Lorentzian Wheeler–DeWitt constraint has no nonzero normalizable zero-energy state.
2. If \(\rho_\Lambda=0\) and \(\rho_{m0}>0\), still \(\ker W=\{0\}\) for every self-adjoint realization.
3. If \(\rho_\Lambda=\rho_{m0}=0\), still \(\ker W=\{0\}\) for every self-adjoint realization.

**Proof.** Let \(u\in L^2((0,\infty),dq)\) satisfy \(\mathcal W_g u=Eu\) for some \(E\in\mathbb R\). On \((0,\infty)\) (away from \(0\)) it solves
\[
u''+Q_E(q)u=0,\qquad
Q_E(q)=\frac{V(q)-E}{\eta}-\frac{g}{q^2}.
\tag{6.2}
\]
For \(\rho_\Lambda>0\), \(Q_E(q)=\omega^2q^2-\frac{g}{q^2}+\frac{V_0\rho_{m0}-E}{\eta}\). The Liouville–WKB asymptotics (3.4) recalled in the proof of Theorem 2 give two linearly independent solutions with
\[
|u_\pm(q)|^2\asymp q^{-1}\qquad(q\to\infty),
\]
so neither is square-integrable on \((1,\infty)\); there is no nonzero \(L^2\) solution for any real \(E\). Hence \(\sigma_{\mathrm{point}}(W)=\varnothing\). After multiplying by \(-1\), \(\mathcal W_g\) becomes a half-line Sturm–Liouville operator whose potential tends to \(-\infty\); by the standard Weyl essential-spectrum theorem for such potentials, \(\sigma_{\mathrm{ess}}(W)=\mathbb R\). Since the operator is self-adjoint and has no eigenvalues, its spectrum is \(\sigma(W)=\sigma_{\mathrm{ess}}(W)=\mathbb R\), purely continuous.

If \(\rho_\Lambda=0\), \(\rho_{m0}>0\), then at \(E=0\) one has \(Q_0(q)\to V_0\rho_{m0}/\eta>0\), so the solutions of (6.2) oscillate with nonzero constant amplitude and no nonzero solution is in \(L^2(1,\infty)\); hence \(0\notin\sigma_{\mathrm{point}}(W)\). If \(\rho_\Lambda=\rho_{m0}=0\), then at \(E=0\) equation (6.2) is \(u''-(g/q^2)u=0\); its solutions are the power-like Frobenius solutions \(q^{1/2\pm\nu}\) (or \(q^{1/2\pm i\tau}\), or \(q^{1/2},q^{1/2}\log q\)), none of which is square-integrable on \((1,\infty)\): for \(g>-\frac14\) the only decaying power is \(q^{1/2-\nu}\), which is not in \(L^2\) at \(q=\infty\) when \(\nu<1\) and not in \(L^2\) at \(q=0\) when \(\nu\ge1\); the oscillatory powers have modulus squared \(\asymp q\). Thus \(\ker W=\{0\}\) in all cases. \(\square\)

**Remark 6.1.** Thus the positive operator \(\mathcal E_g\) of Theorems 4–5 and the Lorentzian constraint \(\mathcal W_g\) have sharply different spectra: \(\mathcal E_g\) is confining with discrete spectrum (5.3)–(5.6), while \(\mathcal W_g\) has spectrum \(\mathbb R\). This is the minisuperspace conformal-factor sign: \(\mathcal W_g=-\mathcal E_g+2V(q)\). The self-adjoint extension classification (Theorem 2) is common to both because it is local at \(q=0\).

---

## 7. Explicit operator-order and extension ambiguities

Collecting Theorems 1, 2, 4 and (5.1) gives the following explicit numbers for the archived model. Here the listed \(\beta\) values are the weights in \(L^2(a^\beta da)\); \(\nu_\beta=|\beta-2|/3\).

| ordering | \(\beta\) | \(g_\beta\) | \(\nu_\beta\) | endpoint \(q=0\) | Friedrichs ground gap above \(V_0\rho_{m0}\) |
|---|---:|---:|---:|---|---:|
| flat \(a\)-measure \(da\) | \(0\) | \(7/36\) | \(2/3\) | limit-circle | \(2\eta\omega\cdot\frac53=\frac{5\sqrt3}{6}\hbar\sqrt\Lambda\) |
| DeWitt \(a^{1/2}da\propto dq\) | \(1/2\) | \(0\) | \(1/2\) | limit-circle | \(2\eta\omega\cdot\frac32=\frac{3\sqrt3}{4}\hbar\sqrt\Lambda\) |
| critical Hardy | \(2\) | \(-1/4\) | \(0\) | limit-circle | \(2\eta\omega\cdot 1=\frac{\sqrt3}{2}\hbar\sqrt\Lambda\) |
| threshold | \(5\) | \(3/4\) | \(1\) | limit-point | \(2\eta\omega\cdot 2=\sqrt3\hbar\sqrt\Lambda\) |
| \(\beta>5\) | \(\beta\) | \(>\frac34\) | \(\frac{\beta-2}{3}>1\) | limit-point | \(2\eta\omega\bigl(1+\frac{\beta-2}{3}\bigr)\) |

For comparison, the singular extension at \(\beta=\frac12\) has eigenvalues
\[
E_n^{\mathrm S}=V_0\rho_{m0}+\eta\omega(4n+1),
\qquad
E_n^{\mathrm S}-E_n^{\mathrm F}=-2\eta\omega=-\frac{\sqrt3}{2}\hbar\sqrt\Lambda,
\tag{7.1}
\]
so Dirichlet versus Neumann boundary conditions at the classical Big Bang \(a=0\) shift every level by the same gap \(2\eta\omega\). At \(\beta=0\) the Friedrichs ground state is shifted relative to the DeWitt Friedrichs ground state by
\[
E_0^{\mathrm F}(\beta=0)-E_0^{\mathrm F}(\beta=\tfrac12)
=2\eta\omega\Bigl(\frac53-\frac32\Bigr)
=\frac{\eta\omega}{3}
=\frac{\sqrt3}{12}\hbar\sqrt\Lambda.
\tag{7.2}
\]
All admissible divergence-form orderings \(\beta>-1\) have \(g_\beta+\frac14=(\beta-2)^2/9\ge0\), hence lie above the Hardy threshold; the critical Hardy value is \(\beta=2\), and the first essentially self-adjoint ordering is \(\beta=5\).

---

## 8. Verification

The deterministic script `verify.py` (Python 3 with SymPy, NumPy/SciPy and mpmath) performs 133 independent checks and writes `verify_output.txt` ending in `ALL CHECKS PASSED`.

1. Symbolic derivation of the unitary conjugation of \(\widehat T_\beta\) to \(\eta(\partial_q^2-g_\beta/q^2)\), of \(g_\beta=(2\beta-1)(2\beta-7)/36\) and of \(g_\beta+1/4=(\beta-2)^2/9\); exact special values at \(\beta=0,\frac12,2,5\); symbolic identities (1.6) and (5.1).
2. Symbolic verification that the Laguerre functions (5.4) and (5.6) solve the radial oscillator equation (5.9) with \(\epsilon=2(2n+1\pm\nu)\) for \(n=0,1,2,3\) and symbolic \(\nu\), and at \(\nu=0\); plus the Laguerre orthogonality weight identity.
3. High-precision (60-digit) verification of the confluent-hypergeometric expansion (5.12) and of the small-\(x\) coefficients (5.14) for several \(\nu\in(0,1)\) and \(\epsilon\); verification that \(a=-n\) gives \(B=0\) and \(a=\nu-n\) gives \(A=0\).
4. High-precision root finding of the secular equation (5.16) for several \(\nu\) and boundary parameters \((\alpha,\beta)\), including the Friedrichs and singular cases; comparison with independent finite-difference eigenvalues of \(-\psi''+x^2\psi\) on \((0,L)\) with Robin boundary condition at \(x=0\) (Dirichlet/Neumann/general Robin), with Richardson extrapolation showing convergence to the secular roots.
5. High-precision evaluation of the small-\(x\) branch coefficients at the Friedrichs/singular eigenvalues and verification of the confluent-hypergeometric–Laguerre identities \(U(-n,1+\nu,z)=(-1)^n n!L_n^{(\nu)}(z)\) and its Kummer transform for \(\nu=2/3\) and \(\nu=0.4\).
6. Symbolic and numerical checks of the Hardy identity (4.2), the explicit test function \(u(q)=q^p e^{-q}\) with ratio \(\int|u'|^2/\int|u|^2q^{-2}=p/2\) giving negativity for \(g<-1/4\), and the divergence of \(\int_0^1 q^{1-2\nu}dq\) at \(\nu\ge1\).
7. Symbolic checks of the WKB condition \(Q'/(Q^{3/2})=O(q^{-2})\to0\), the amplitude \(Q^{-1/4}\sim q^{-1/2}\), the logarithmic divergence of \(\int_1^R q^{-1}dq\), and the constant/gap formulas (7.1)–(7.2).

---

## 9. Scope, limitations, and what is not claimed

- **Local \(\alpha=1\) Wheeler–DeWitt operator only.** The archived Part IV fractional action involves the Caputo quadratic form \(J_\alpha[q]=\|{}^CD_{0+}^\alpha q\|_2^2\) on a finite interval. This report does not construct a fractional quantum operator from \(J_\alpha\), nor a nonlocal half-line fractional Laplacian; it settles the operator-order/self-adjoint-extension structure of the local archived minisuperspace constraint to which the archived open point explicitly refers. A fractional quantum minisuperspace operator would be a separate problem.
- **No choice of physical extension.** Theorem 2 and Theorem 5 show that for every divergence-form ordering with \(-1<\beta<5\) there is a \(U(1)\) family of self-adjoint extensions and the spectrum depends on the boundary condition. We do not claim that one extension (e.g. Friedrichs/Dirichlet, corresponding to the DeWitt condition \(\psi(0)=0\) at \(\beta=\frac12\)) is physically preferred. The DeWitt condition is one self-adjoint extension, not a consequence of the equation.
- **Positive comparison operator.** The exact confining spectra (5.3)–(5.6) are for \(\mathcal E_g=-\eta(d^2/dq^2-g/q^2)+V(q)\), the kinetic-sign-reversed partner of the archived Lorentzian constraint. The Lorentzian constraint \(\mathcal W_g\) itself has spectrum \(\mathbb R\) and no normalizable zero mode (Theorem 6); its self-adjoint extension classification is nevertheless identical because that classification is local at \(q=0\).
- **Background and symmetry.** Only the archived spatially flat FLRW minisuperspace on \(\mathbb T^3\) and the homogeneous scale factor \(q>0\) are treated. No anisotropic Bianchi models, no inhomogeneous modes, no lapse-varying constraint algebra, and no full quantum gravity are addressed.
- **Parameter ranges.** Discrete spectra are stated for \(\rho_\Lambda>0\), \(\rho_{m0}\ge0\). At \(\rho_\Lambda=0\) the essential spectra change (a half-line threshold/continuous spectrum) and we only state the universal absence of a normalizable zero mode.
- **No literature-priority claim.** All classical inputs (Weyl limit-point/limit-circle theory, Friedrichs extensions, Hardy inequality, Laguerre functions, confluent hypergeometric connection formula, WKB asymptotics) are standard; the new content is their exact application and constants for the archived minisuperspace model. `sources.md` separates classical, archived and new material.

---

## 10. Exact formulas summary

For the archived parameters \(A=3V_0/(8\pi G)\), \(B=V_0/(6\pi G)\), \(\eta=\hbar^2/(4B)\), \(V(q)=V_0(\rho_\Lambda q^2+\rho_{m0})\), \(\omega=\sqrt{V_0\rho_\Lambda/\eta}\), \(2\eta\omega=\hbar\sqrt{6\pi G\rho_\Lambda}=\frac{\sqrt3}{2}\hbar\sqrt\Lambda\):

\[
\boxed{\;
U_\beta\Bigl[\frac{\hbar^2}{4A}a^{-\beta}\partial_a(a^{\beta-1}\partial_a)\Bigr]U_\beta^{-1}
=\eta\Bigl(\frac{d^2}{dq^2}-\frac{(2\beta-1)(2\beta-7)}{36\,q^2}\Bigr),\quad
\nu_\beta=\frac{|\beta-2|}{3}.
\;}
\]
\[
\boxed{\;
\text{limit-circle}\iff g<\frac34\iff -1<\beta<5,\qquad
\text{limit-point}\iff g\ge\frac34\iff \beta\ge5.
\;}
\]
\[
\boxed{\;
E_n^{\mathrm F}=V_0\rho_{m0}+\frac{\sqrt3}{2}\hbar\sqrt\Lambda\,(2n+1+\nu),\qquad
E_n^{\mathrm S}=V_0\rho_{m0}+\frac{\sqrt3}{2}\hbar\sqrt\Lambda\,(2n+1-\nu)\quad(0<\nu<1).
\;}
\]
\[
\boxed{\;
\ker W_g=\{0\}\ \text{for every self-adjoint realization};\qquad
\sigma(W_g)=\mathbb R\ \text{(purely continuous) if }\rho_\Lambda>0.
\;}
\]
