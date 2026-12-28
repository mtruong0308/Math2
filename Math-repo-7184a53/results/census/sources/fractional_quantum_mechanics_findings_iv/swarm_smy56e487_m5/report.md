# Exact Airy spectrum of the one-dimensional fractional oscillator at $(\alpha,p)=(1,2)$ and $(2,1)$

**Member:** m5, swarm `smy56e487` (direction d9).
**Target:** the archived Part V open point 1 ("Exact spectra for fractional oscillators", report of `smy3ieoz7/m8`, volume I §7.1): whether any $(\alpha,p)\ne(2,2)$ is exactly solvable.
**Status:** complete, self-contained proofs of all statements below, with explicit constants; deterministic numerical verification in `verify.py`, saved output in `verification_output.txt` (ends in `ALL CHECKS PASSED`). No claim of literature priority is made. Archived inputs are quoted and identified in `sources.md`; no archived result is re-proved as the main claim.

---

## 0. Result in one page

Let $\kappa,g>0$ and, on $L^2(\mathbb R)$,
$$
H_{\kappa,g}^{(1,2)}:=\kappa\,|D|+g\,x^2,
\qquad |D|=(-\Delta)^{1/2},
\qquad \widehat{|D|f}(\xi)=|\xi|\,\widehat f(\xi),
$$
be the self-adjoint operator of the archived fractional-oscillator form with $\alpha=1$, $p=2$, $d=1$. Let $a_1>a_2>\cdots$ be the negative zeros of the Airy function $\operatorname{Ai}$, and $a'_1>a'_2>\cdots$ the negative zeros of $\operatorname{Ai}'$. Define
$$
\lambda^e_k:=-a'_k,\qquad \lambda^o_k:=-a_k,\qquad k\ge1,
\qquad
\{\lambda_n\}_{n\ge1}:=\{\lambda^e_k,\lambda^o_k:k\ge1\}\ \text{in increasing order}.
\tag{0.1}
$$
Then the following hold.

**(A) Exact spectrum.** The operator $H_{\kappa,g}^{(1,2)}$ has purely discrete, simple spectrum given by
$$
\sigma\!\left(H_{\kappa,g}^{(1,2)}\right)
=\left\{\kappa^{2/3}g^{1/3}\,\lambda_n:\ n\ge1\right\}.
\tag{0.2}
$$
The sequence is interlaced:
$$
\lambda_{2k-1}=\lambda^e_k=-a'_k,\qquad \lambda_{2k}=\lambda^o_k=-a_k,\qquad k\ge1.
\tag{0.3}
$$
Equivalently, the positive numbers $\lambda$ in the spectrum of the unscaled operator are exactly the positive zeros of the entire function
$$
F(\lambda):=\operatorname{Ai}(-\lambda)\operatorname{Ai}'(-\lambda).
\tag{0.4}
$$

**(B) Exact eigenfunctions.** Put
$$
c^e_k:=\frac{1}{\sqrt{2\lambda^e_k}\,|\operatorname{Ai}(-\lambda^e_k)|},
\qquad
c^o_k:=\frac{1}{\sqrt2\,|\operatorname{Ai}'(-\lambda^o_k)|}.
\tag{0.5}
$$
In the Fourier variable $\xi$ the normalized eigenfunctions of the unscaled operator $H_{1,1}^{(1,2)}$ are
$$
\widehat{\Phi}^{\,e}_k(\xi)
=c^e_k\,\operatorname{Ai}\!\left(|\xi|-\lambda^e_k\right),
\qquad
\widehat{\Phi}^{\,o}_k(\xi)
=c^o_k\,\operatorname{sgn}(\xi)\,\operatorname{Ai}\!\left(|\xi|-\lambda^o_k\right).
\tag{0.6}
$$
They are even, respectively odd, and $\{\widehat{\Phi}^{\,e}_k,\widehat{\Phi}^{\,o}_k\}_{k\ge1}$ is an orthonormal basis of $L^2(\mathbb R)$. In position space,
$$
\Phi^{e}_k(x)
=c^e_k\sqrt{\frac{2}{\pi}}\int_0^\infty \operatorname{Ai}(\xi-\lambda^e_k)\cos(x\xi)\,d\xi,
\qquad
\Phi^{o}_k(x)
=c^o_k\sqrt{\frac{2}{\pi}}\int_0^\infty \operatorname{Ai}(\xi-\lambda^o_k)\sin(x\xi)\,d\xi,
\tag{0.7}
$$
where the second formula is the real odd eigenfunction $-i$ times the inverse Fourier transform of (0.6) (the phase is immaterial). Both integrals converge absolutely. Moreover
$$
\Phi^{e}_k(x)=O(|x|^{-4}),\qquad \Phi^{o}_k(x)=O(|x|^{-5})\qquad (|x|\to\infty).
\tag{0.8}
$$

**(C) Exact normalization identity.** For every $\lambda\in\mathbb R$,
$$
\int_{-\lambda}^{\infty}\operatorname{Ai}(t)^2\,dt
=\operatorname{Ai}'(-\lambda)^2+\lambda\,\operatorname{Ai}(-\lambda)^2.
\tag{0.9}
$$
Consequently the squared norms of the functions in (0.6) are $2\lambda^e_k\operatorname{Ai}(-\lambda^e_k)^2$ and $2\operatorname{Ai}'(-\lambda^o_k)^2$, respectively, which proves the constants (0.5).

**(D) Hadamard product and exact spectral zeta values.** The function $F$ has order at most $3/2$, simple positive zeros $\{\lambda_n\}$, and
$$
F(0)=\operatorname{Ai}(0)\operatorname{Ai}'(0)=-\frac{1}{2\pi\sqrt3}.
\tag{0.10}
$$
It admits the genus-one Hadamard factorization
$$
\frac{F(z)}{F(0)}
=e^{r z}\prod_{n=1}^{\infty}\left(1-\frac{z}{\lambda_n}\right)e^{z/\lambda_n},
\qquad
r:=-\frac{\operatorname{Ai}'(0)}{\operatorname{Ai}(0)}
=3^{1/3}\frac{\Gamma(2/3)}{\Gamma(1/3)}>0.
\tag{0.11}
$$
For every integer $m\ge2$ the spectral zeta values
$$
\zeta_A(m):=\sum_{n=1}^{\infty}\lambda_n^{-m}
\tag{0.12}
$$
converge absolutely and are given exactly by
$$
\zeta_A(m)
=-m\,[z^m]\log\!\left(\frac{F(z)}{F(0)}\right)
=-[z^{m-1}]\frac{F'(z)}{F(z)}
\qquad(m\ge2).
\tag{0.13}
$$
more precisely, with
$$
U(z):=\frac{\operatorname{Ai}(-z)}{\operatorname{Ai}(0)},\qquad
V(z):=\frac{\operatorname{Ai}'(-z)}{\operatorname{Ai}'(0)},
\qquad
\frac{F(z)}{F(0)}=U(z)V(z),
\tag{0.14}
$$
one has $U'=rV$, $V'=-(z/r)U$, and
$$
\zeta_A(m)=-[z^{m-1}]\left(r\frac{V(z)}{U(z)}-\frac{z}{r}\frac{U(z)}{V(z)}\right),\qquad m\ge2.
\tag{0.15}
$$
In particular, in terms of $r$ in (0.11),
$$
\begin{aligned}
\zeta_A(2)&=r^2+\frac1r,\\
\zeta_A(3)&=\frac32-r^3,\\
\zeta_A(4)&=\frac{6r^6-2r^3+3}{6r^2},\\
\zeta_A(5)&=\frac{8+5r^3-12r^6}{12r},\\
\zeta_A(6)&=\frac{20r^9-10r^6+6r^3+5}{20r^3},\\
\zeta_A(7)&=\frac{84-13r^3+105r^6-180r^9}{180r^2},\\
\zeta_A(8)&=\frac{2520r^{12}-1680r^9+278r^6+770r^3+315}{2520r^4}.
\end{aligned}
\tag{0.16}
$$
The genus-one regularized product at $z=1$ equals
$$
\prod_{n=1}^{\infty}\left(1-\frac{1}{\lambda_n}\right)e^{1/\lambda_n}
=
\frac{\operatorname{Ai}(-1)\operatorname{Ai}'(-1)}
     {\operatorname{Ai}(0)\operatorname{Ai}'(0)}\,e^{-r}.
\tag{0.17}
$$

**(E) Second exactly solvable case.** Since the unitary Fourier transform interchanges multiplication by $x^2$ and $-\partial_\xi^2$, it maps $H_{\kappa,g}^{(1,2)}$ onto
$$
g(-\partial_\xi^2)+\kappa|\xi|=H_{g,\kappa}^{(2,1)}.
\tag{0.18}
$$
Hence the case $(\alpha,p)=(2,1)$ in $d=1$,
$$
H_{\kappa,g}^{(2,1)}=-\kappa\,\partial_x^2+g|x|,
\qquad
\sigma\!\left(H_{\kappa,g}^{(2,1)}\right)
=\left\{\kappa^{1/3}g^{2/3}\,\lambda_n:\ n\ge1\right\},
\tag{0.19}
$$
is exactly solvable as well, with the same Airy eigenvalues $\{\lambda_n\}$.

Thus archived Part V §7.1 has an affirmative answer: besides $(\alpha,p)=(2,2)$, the one-dimensional cases $(1,2)$ and $(2,1)$ are exactly solvable. No assertion about other pairs $(\alpha,p)$ is made.

---

## 1. Setting, archived inputs, and the precise open point

We use the unitary Fourier transform
$$
\widehat f(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}e^{-ix\xi}f(x)\,dx,
\qquad
f(x)=(2\pi)^{-1/2}\int_{\mathbb R}e^{ix\xi}\widehat f(\xi)\,d\xi,
\qquad
\|\widehat f\|_2=\|f\|_2 .
\tag{1.1}
$$

**Archived inputs (not reproved here; see `sources.md`).** From the accepted report of `smy3ieoz7/m8` (volume I, Part V, Theorem 3), specialized to $d=1$:

* **(A1)** For all $\alpha,p,\kappa,g>0$ the form
  $$
  q^{\mathrm O}_{\alpha,p;\kappa,g}(f)
  =\kappa\int_{\mathbb R}|\xi|^\alpha|\widehat f(\xi)|^2\,d\xi
   +g\int_{\mathbb R}|x|^p|f(x)|^2\,dx
  $$
  on $H^{\alpha/2}(\mathbb R)\cap L^2(\mathbb R,|x|^p dx)$ is closed, bounded below and has compact resolvent; the associated self-adjoint operator $H_{\mathrm O}(\alpha,p;\kappa,g)$ has purely discrete real spectrum $0<E_0\le E_1\le\cdots\to\infty$.
* **(A2)** Exact scaling:
  $$
  E_n(\alpha,p;\kappa,g)
  =\kappa^{p/(\alpha+p)}g^{\alpha/(\alpha+p)}E_n(\alpha,p;1,1),
  \qquad n=0,1,\dots .
  \tag{1.2}
  $$

**The open point.** Volume I, Part V, §7 item 1 reads: *"Exact spectra for fractional oscillators. For $\alpha\ne2$ or $p\ne2$ no closed-form eigenvalues are derived here; Theorem 3 reduces the two-parameter family to the single shape $\kappa=g=1$ exactly, but does not solve it. Whether any $(\alpha,p)\ne(2,2)$ is exactly solvable is not addressed."* The present report settles this question for $(\alpha,p)=(1,2)$ and $(2,1)$ in $d=1$. It does not duplicate the archived small-$\alpha$ asymptotic (volume II, `smy530777/m1`) or the archived general Weyl law (volume I, Theorem 3(4)); neither is used as a premise.

---

## 2. Fourier reduction and parity decomposition

### 2.1 Fourier transform of the operator

For $f\in\mathcal S(\mathbb R)$ one has
$$
\widehat{xf}=i\,\partial_\xi\widehat f,
\qquad
\widehat{x^2f}=-\partial_\xi^2\widehat f,
\qquad
\widehat{|D|f}(\xi)=|\xi|\widehat f(\xi).
\tag{2.1}
$$
Therefore the quadratic form of $H_{1,1}^{(1,2)}$ becomes
$$
q^{\mathrm O}_{1,2;1,1}(f)
=\int_{\mathbb R}\Bigl(|\partial_\xi\widehat f(\xi)|^2+|\xi|\,|\widehat f(\xi)|^2\Bigr)\,d\xi
=:\mathfrak a_0(\widehat f,\widehat f),
\tag{2.2}
$$
on the closed form domain
$$
\mathcal D_0:=H^1(\mathbb R)\cap L^2(\mathbb R,|\xi|\,d\xi).
\tag{2.3}
$$
The closure of $\mathcal S(\mathbb R)$ in the form norm is $\mathcal D_0$, so the self-adjoint operator associated with $\mathfrak a_0$ is unitarily equivalent to $H_{1,1}^{(1,2)}$. We denote it by
$$
A_0:=-\frac{d^2}{d\xi^2}+|\xi|
\qquad\text{on }L^2(\mathbb R).
\tag{2.4}
$$
More generally, for $\kappa,g>0$, the same computation gives the unitary equivalence
$$
\mathcal F\,H_{\kappa,g}^{(1,2)}\,\mathcal F^{-1}=A_{\kappa,g},
\qquad
A_{\kappa,g}:=-g\frac{d^2}{d\xi^2}+\kappa|\xi|.
\tag{2.5}
$$

### 2.2 Scaling in the Fourier variable

Let
$$
a:=\left(\frac{\kappa}{g}\right)^{1/3},\qquad
(S_a\psi)(\xi):=a^{1/2}\psi(a\xi).
\tag{2.6}
$$
Then $S_a$ is unitary on $L^2(\mathbb R)$ and a direct calculation gives
$$
S_a^{-1}A_{\kappa,g}S_a
=\left(-g a^2\frac{d^2}{dy^2}+\frac{\kappa}{a}|y|\right)
=\kappa^{2/3}g^{1/3}\left(-\frac{d^2}{dy^2}+|y|\right)
=\kappa^{2/3}g^{1/3}A_0,
\tag{2.7}
$$
because $g a^2=\kappa/a=\kappa^{2/3}g^{1/3}$ when $a^3=\kappa/g$. Consequently
$$
A_{\kappa,g}S_a=\kappa^{2/3}g^{1/3}S_aA_0,
\tag{2.8}
$$
so the eigenvalues of $A_{\kappa,g}$ are $\kappa^{2/3}g^{1/3}$ times those of $A_0$, and its eigenfunctions are $S_a$ applied to those of $A_0$. This agrees with the archived scaling law (1.2) with $\alpha=1,p=2$.

### 2.3 Parity reduction to half-line Sturm–Liouville operators

The reflection $R\psi(\xi)=\psi(-\xi)$ is unitary and commutes with the form $\mathfrak a_0$, hence with $A_0$. Thus
$$
L^2(\mathbb R)=L^2_{\mathrm{even}}(\mathbb R)\oplus L^2_{\mathrm{odd}}(\mathbb R),
\qquad
A_0=A_0^{\mathrm{even}}\oplus A_0^{\mathrm{odd}}.
\tag{2.9}
$$
Define on $L^2(0,\infty)$ the half-line quadratic forms
$$
q_N(u):=\int_0^\infty\bigl(|u'(x)|^2+x|u(x)|^2\bigr)\,dx,
\qquad
u\in H^1(0,\infty)\cap L^2(x\,dx),
\tag{2.10}
$$
and
$$
q_D(u):=q_N(u),
\qquad
u\in H^1_0(0,\infty)\cap L^2(x\,dx)
:=\overline{C_c^\infty(0,\infty)}^{\,H^1}.
\tag{2.11}
$$
The maps
$$
(J_eu)(\xi):=\frac{1}{\sqrt2}u(|\xi|),\qquad
(J_ou)(\xi):=\frac{1}{\sqrt2}\operatorname{sgn}(\xi)u(|\xi|)
\tag{2.12}
$$
are unitary from $L^2(0,\infty)$ onto $L^2_{\mathrm{even}}(\mathbb R)$ and $L^2_{\mathrm{odd}}(\mathbb R)$, respectively; $J_e$ maps the form domain of $q_N$ onto $\mathcal D_0\cap L^2_{\mathrm{even}}$, and $J_o$ maps the form domain of $q_D$ onto $\mathcal D_0\cap L^2_{\mathrm{odd}}$. Moreover
$$
\mathfrak a_0(J_eu,J_ev)=q_N(u,v),\qquad
\mathfrak a_0(J_ou,J_ov)=q_D(u,v).
\tag{2.13}
$$
Let $h_N$ and $h_D$ be the self-adjoint operators on $L^2(0,\infty)$ associated with $q_N$ and $q_D$. Then
$$
A_0\cong h_N\oplus h_D
\tag{2.14}
$$
via the unitary map $J_e\oplus J_o$, and $h_N$ has the Neumann boundary condition $u'(0)=0$ in its operator domain, while $h_D$ has the Dirichlet condition $u(0)=0$.

---

## 3. Exact solution of the half-line and full-line Airy operators

### 3.1 Classical Airy facts

We use the standard Airy function $\operatorname{Ai}$, entire and real on $\mathbb R$, characterized by
$$
\operatorname{Ai}''(z)=z\operatorname{Ai}(z),\qquad
\operatorname{Ai}(z)\to0\quad (z\to+\infty),
\tag{3.1}
$$
and normalized by $\operatorname{Ai}(0)=1/(3^{2/3}\Gamma(2/3))$, $\operatorname{Ai}'(0)=-1/(3^{1/3}\Gamma(1/3))$. We shall use the following classical facts (see `sources.md`):

1. all zeros of $\operatorname{Ai}$ and $\operatorname{Ai}'$ are real, simple, and negative;
2. they interlace: if $a_1>a_2>\cdots$ are the zeros of $\operatorname{Ai}$ and $a'_1>a'_2>\cdots$ those of $\operatorname{Ai}'$, then
   $$
   0>a'_1>a_1>a'_2>a_2>a'_3>a_3>\cdots;
   \tag{3.2}
   $$
3. the Ai function grows at most of order $3/2$: for every $\varepsilon>0$ there is $C_\varepsilon<\infty$ with
   $$
   |\operatorname{Ai}(z)|+|\operatorname{Ai}'(z)|
   \le C_\varepsilon\exp\!\left(|z|^{3/2+\varepsilon}\right)
   \qquad(z\in\mathbb C).
   \tag{3.3}
   $$

For completeness, (3.1)–(3.2) can be derived from the Sturm–Liouville theory used in Lemma 3.1 below: the functions $\operatorname{Ai}(x-\lambda)$ solve $-\operatorname{Ai}''(x-\lambda)+x\operatorname{Ai}(x-\lambda)=\lambda\operatorname{Ai}(x-\lambda)$; Dirichlet and Neumann eigenvalues on the half-line are precisely $-a_k$ and $-a'_k$, and Sturm comparison gives (3.2). The absence of nonreal zeros is the classical Airy theorem; see `sources.md`.

### 3.2 Lemma (the half-line Airy operators)

The operators $h_N$ (Neumann) and $h_D$ (Dirichlet) of (2.10)–(2.11) are self-adjoint with compact resolvent, strictly positive spectrum, and simple eigenvalues
$$
0<\mu_1<\mu_2<\cdots\to\infty,
\qquad
0<\nu_1<\nu_2<\cdots\to\infty,
\qquad
\mu_k<\nu_k<\mu_{k+1}.
\tag{3.4}
$$
They are given by
$$
\mu_k=-a'_k,\qquad \nu_k=-a_k,\qquad k\ge1,
\tag{3.5}
$$
and the corresponding one-dimensional eigenspaces are spanned by
$$
u^N_k(x)=\operatorname{Ai}(x-\mu_k)=\operatorname{Ai}(x+a'_k),
\qquad
u^D_k(x)=\operatorname{Ai}(x-\nu_k)=\operatorname{Ai}(x+a_k).
\tag{3.6}
$$

**Proof.** The forms $q_N,q_D$ are closed (they are the restrictions of the closed form $\mathfrak a_0$ to the indicated subspaces). Both are nonnegative; $q_N(u)=0$ implies $u'=0$ and $x^{1/2}u=0$, hence $u=0$ (and similarly for $q_D$), so both operators are strictly positive. To see compactness of the resolvent, suppose $u_j$ is bounded in the form norm, i.e.
$$
\|u_j\|_{L^2(0,\infty)}^2+\|u'_j\|_{L^2(0,\infty)}^2
+\int_0^\infty x|u_j(x)|^2\,dx\le C.
\tag{3.7}
$$
Then $\{u_j\}$ is bounded in $H^1(0,\infty)$, hence precompact in $L^2(0,R)$ for every $R>0$ by Rellich's theorem, and
$$
\int_R^\infty |u_j(x)|^2\,dx
\le \frac1R\int_0^\infty x|u_j(x)|^2\,dx
\le\frac{C}{R}
\tag{3.8}
$$
uniformly in $j$. A diagonal subsequence argument therefore gives strong convergence in $L^2(0,\infty)$. Thus the form embedding is compact, and both operators have compact resolvent.

By standard one-dimensional Sturm–Liouville theory (regular at $0$, limit-point at $\infty$ because $x\to+\infty$), the eigenvalues are simple and form the sequences in (3.4), and the Neumann/Dirichlet eigenvalues interlace strictly because the potential is the same and no eigenfunction can satisfy both boundary conditions at $0$ simultaneously.

If $h_Nu=\lambda u$ with $\lambda\in\mathbb R$, then $u\in H^2_{\mathrm{loc}}(0,\infty)$ and solves $-u''+xu=\lambda u$ classically; moreover $u\in L^2$. The general solution is $c_1\operatorname{Ai}(x-\lambda)+c_2\operatorname{Bi}(x-\lambda)$; since $\operatorname{Bi}(x-\lambda)$ grows exponentially as $x\to+\infty$ while $\operatorname{Ai}(x-\lambda)\to0$ super-exponentially, $L^2$ forces $c_2=0$. Thus $u=c\operatorname{Ai}(x-\lambda)$. The Neumann condition gives $u'(0)=c\operatorname{Ai}'(-\lambda)=0$, i.e. $\operatorname{Ai}'(-\lambda)=0$, and the Dirichlet condition gives $\operatorname{Ai}(-\lambda)=0$. Since both operators are positive, the corresponding $\lambda$'s are positive, so the Airy zeros in question are negative. Conversely, each positive solution of $\operatorname{Ai}'(-\lambda)=0$ or $\operatorname{Ai}(-\lambda)=0$ gives an $L^2$ eigenfunction. This proves (3.5)–(3.6). $\square$

### 3.3 Theorem (exact spectrum of $A_0$ and of $H_{\kappa,g}^{(1,2)}$)

Define $\lambda^e_k,\lambda^o_k$ by (0.1). Then the spectrum of $A_0=-d^2/d\xi^2+|\xi|$ is
$$
\sigma(A_0)=\{\lambda^e_k,\lambda^o_k:k\ge1\}
=\{\lambda_n:n\ge1\},
\tag{3.9}
$$
each eigenvalue being simple. In increasing order, (0.3) holds. The functions
$$
\phi^e_k(\xi):=\operatorname{Ai}\!\left(|\xi|-\lambda^e_k\right),
\qquad
\phi^o_k(\xi):=\operatorname{sgn}(\xi)\operatorname{Ai}\!\left(|\xi|-\lambda^o_k\right)
\tag{3.10}
$$
satisfy
$$
A_0\phi^e_k=\lambda^e_k\phi^e_k,\qquad
A_0\phi^o_k=\lambda^o_k\phi^o_k.
\tag{3.11}
$$
With the constants (0.5), the functions $\widehat{\Phi}^{\,e}_k=c^e_k\phi^e_k$ and $\widehat{\Phi}^{\,o}_k=c^o_k\phi^o_k$ form an orthonormal basis of $L^2(\mathbb R)$.

**Proof.** By (2.14), $A_0\cong h_N\oplus h_D$. Under $J_e$, the Neumann eigenfunction $u^N_k(x)=\operatorname{Ai}(x-\mu_k)$ extends evenly:
$$
(J_eu^N_k)(\xi)
=\frac1{\sqrt2}\operatorname{Ai}(|\xi|-\mu_k).
\tag{3.12}
$$
Since $\mu_k=\lambda^e_k$, this is a scalar multiple of $\phi^e_k$. Similarly, the odd extension of $u^D_k$ is
$$
(J_ou^D_k)(\xi)
=\frac1{\sqrt2}\operatorname{sgn}(\xi)\operatorname{Ai}(|\xi|-\nu_k),
\tag{3.13}
$$
a scalar multiple of $\phi^o_k$. Hence the spectra and eigenfunctions of $A_0$ are exactly as stated. The eigenvalue list is simple by the simplicity in Lemma 3.2 and interlacing; the orthonormal-basis statement follows because compact-resolvent self-adjoint operators with simple discrete spectrum have an orthonormal basis of eigenfunctions. $\square$

### 3.4 Normalization identity

**Proof of (0.9).** For real $t$,
$$
\frac{d}{dt}\left(t\operatorname{Ai}(t)^2-\operatorname{Ai}'(t)^2\right)
=\operatorname{Ai}(t)^2+2t\operatorname{Ai}(t)\operatorname{Ai}'(t)
 -2\operatorname{Ai}'(t)\operatorname{Ai}''(t)
=\operatorname{Ai}(t)^2,
\tag{3.14}
$$
because $\operatorname{Ai}''=t\operatorname{Ai}$. Integrating from $-\lambda$ to $R$ and using $\operatorname{Ai}(R),\operatorname{Ai}'(R)\to0$ as $R\to+\infty$ gives
$$
\int_{-\lambda}^{R}\operatorname{Ai}(t)^2\,dt
=\left[t\operatorname{Ai}(t)^2-\operatorname{Ai}'(t)^2\right]_{-\lambda}^{R}
\longrightarrow
\operatorname{Ai}'(-\lambda)^2+\lambda\operatorname{Ai}(-\lambda)^2,
\tag{3.15}
$$
which is (0.9). Now, for $\lambda=\lambda^e_k$, $\operatorname{Ai}'(-\lambda)=0$, so
$$
\int_{\mathbb R}|\phi^e_k(\xi)|^2\,d\xi
=2\int_0^\infty\operatorname{Ai}(\xi-\lambda^e_k)^2\,d\xi
=2\int_{-\lambda^e_k}^\infty\operatorname{Ai}(t)^2\,dt
=2\lambda^e_k\operatorname{Ai}(-\lambda^e_k)^2.
\tag{3.16}
$$
For $\lambda=\lambda^o_k$, $\operatorname{Ai}(-\lambda)=0$, so
$$
\int_{\mathbb R}|\phi^o_k(\xi)|^2\,d\xi
=2\int_{-\lambda^o_k}^\infty\operatorname{Ai}(t)^2\,dt
=2\operatorname{Ai}'(-\lambda^o_k)^2.
\tag{3.17}
$$
The denominators in (0.5) are nonzero because Airy zeros and zeros of its derivative are simple and disjoint. This proves (0.5)–(0.6). $\square$

### 3.5 Position-space eigenfunctions and decay

By Fourier inversion, for the unscaled operator $H_{1,1}^{(1,2)}$,
$$
\Phi^e_k(x)=(2\pi)^{-1/2}\int_{\mathbb R}e^{ix\xi}\widehat{\Phi}^{\,e}_k(\xi)\,d\xi,
\qquad
\Phi^o_k(x)=(2\pi)^{-1/2}\int_{\mathbb R}e^{ix\xi}\widehat{\Phi}^{\,o}_k(\xi)\,d\xi.
\tag{3.18}
$$
Using the even/odd forms (0.6) gives (0.7). The functions $\operatorname{Ai}(\xi-\lambda)$ are bounded on $[0,\infty)$ and decay super-exponentially as $\xi\to+\infty$, so the integrals in (0.7) converge absolutely and define bounded continuous functions vanishing at infinity.

For the decay statement (0.8), note the following derivative matching at $\xi=0$. Put $\phi^e(\xi)=\phi^e_k(\xi)$ and $\phi^o(\xi)=\phi^o_k(\xi)$. Because $\operatorname{Ai}'(-\lambda^e_k)=0$ and $\operatorname{Ai}''(t)=t\operatorname{Ai}(t)$, the function $\phi^e$ is $C^2$ on $\mathbb R$ with $\phi^{e\prime\prime}$ continuous and with a jump of its third derivative at $0$:
$$
\phi^{e\prime\prime\prime}(0+)-\phi^{e\prime\prime\prime}(0-)
=2\operatorname{Ai}(-\lambda^e_k)\ne0.
\tag{3.19}
$$
All derivatives decay rapidly at $\pm\infty$. For $x\ne0$, three integrations by parts give
$$
\int_{\mathbb R}e^{ix\xi}\phi^e(\xi)\,d\xi
=\frac{1}{(-ix)^3}\int_{\mathbb R}e^{ix\xi}\phi^{e\prime\prime\prime}(\xi)\,d\xi.
\tag{3.20}
$$
The function $\phi^{e\prime\prime\prime}$ is integrable, piecewise smooth, and of bounded variation (its derivative is integrable and it has a single finite jump at $0$). Hence its Fourier transform is $O(|x|^{-1})$ as $|x|\to\infty$, and (3.20) yields $O(|x|^{-4})$. Similarly, using $\operatorname{Ai}(-\lambda^o_k)=0$ and $\operatorname{Ai}'(-\lambda^o_k)\ne0$, the odd function $\phi^o$ is $C^3$ with a jump of its fourth derivative at $0$ equal to $4\operatorname{Ai}'(-\lambda^o_k)\ne0$; four integrations by parts give $O(|x|^{-5})$. This proves (0.8). $\square$

### 3.6 Scaling to general $\kappa,g$ and the case $(2,1)$

For general $\kappa,g>0$, (2.7)–(2.8) give
$$
\sigma\!\left(A_{\kappa,g}\right)
=\kappa^{2/3}g^{1/3}\sigma(A_0),
\tag{3.21}
$$
and the unitary Fourier transform (2.5) gives (0.2). The normalized eigenfunctions of $H_{\kappa,g}^{(1,2)}$ are $\mathcal F^{-1}S_a\widehat{\Phi}^{\,e}_k$ and $\mathcal F^{-1}S_a\widehat{\Phi}^{\,o}_k$ with $a=(\kappa/g)^{1/3}$; we do not need their expanded form.

Finally, (0.18) is the Fourier identity $\mathcal F x^2\mathcal F^{-1}=-\partial_\xi^2$, $\mathcal F|D|\mathcal F^{-1}=|\xi|$. Thus the spectral problem for $H_{\kappa,g}^{(2,1)}=-\kappa\,\partial_x^2+g|x|$ in $d=1$ is unitarily equivalent to $A_{g,\kappa}=-g\partial_\xi^2+\kappa|\xi|$, whose eigenvalues are $g^{2/3}\kappa^{1/3}\lambda_n$. This proves (0.19). Alternatively, dilating $x=(\kappa/g)^{1/3}y$ in $-\kappa\partial_x^2+g|x|$ gives the same factor $\kappa^{1/3}g^{2/3}$. $\square$

---

## 4. Hadamard product and exact spectral zeta values

### 4.1 The characteristic function $F$

Let
$$
F(z):=\operatorname{Ai}(-z)\operatorname{Ai}'(-z).
\tag{4.1}
$$
By the classical Airy zero theorem, the zeros of $\operatorname{Ai}(-z)$ are $z=-a_k=\lambda^o_k$ and the zeros of $\operatorname{Ai}'(-z)$ are $z=-a'_k=\lambda^e_k$; all are simple and positive. Hence the zeros of $F$ are exactly $\{\lambda_n\}_{n\ge1}$, all simple. Also
$$
F(0)=\operatorname{Ai}(0)\operatorname{Ai}'(0)
=-\frac{1}{3^{2/3}\Gamma(2/3)\,3^{1/3}\Gamma(1/3)}
=-\frac{1}{3\,\Gamma(1/3)\Gamma(2/3)}
=-\frac{1}{2\pi\sqrt3},
\tag{4.2}
$$
using Euler's reflection formula $\Gamma(1/3)\Gamma(2/3)=2\pi/\sqrt3$. Moreover
$$
\frac{F'(0)}{F(0)}
=-\frac{\operatorname{Ai}'(0)}{\operatorname{Ai}(0)}
=3^{1/3}\frac{\Gamma(2/3)}{\Gamma(1/3)}=:r>0.
\tag{4.3}
$$
Indeed, with $u(z)=\operatorname{Ai}(-z)$ and $v(z)=\operatorname{Ai}'(-z)$, one has $u'=-v$, $v'=-u''(-z)=z u$, so at $z=0$, $u(0)=a:=\operatorname{Ai}(0)$, $v(0)=b:=\operatorname{Ai}'(0)$, $u'(0)=-b$, $v'(0)=0$, and $(uv)'(0)=-b^2$, $(uv)(0)=ab$.

### 4.2 Hadamard factorization

By (3.3), both $\operatorname{Ai}(-z)$ and $\operatorname{Ai}'(-z)$ are entire of order at most $3/2$ (in fact exactly $3/2$), so $F$ has order at most $3/2<2$. A finite-order entire function of order $<2$ has genus at most $1$; since the zeros $\lambda_n$ satisfy $\sum_n\lambda_n^{-2}<\infty$ (the exponent of convergence is at most the order $3/2$), the Hadamard factorization theorem gives
$$
F(z)=e^{A+Bz}\prod_{n=1}^{\infty}\left(1-\frac{z}{\lambda_n}\right)e^{z/\lambda_n}
\tag{4.4}
$$
for some constants $A,B\in\mathbb C$. Evaluating at $z=0$ gives $e^A=F(0)$. Differentiating $\log(F(z)/F(0))$ at $0$, the product contributes $\sum_n(-1/\lambda_n+1/\lambda_n)=0$, so $B=F'(0)/F(0)=r$. This proves (0.11).

**Remark (convergence and genus).** Since $\sum_n\lambda_n^{-2}<\infty$, the product in (0.11) converges absolutely and locally uniformly on $\mathbb C$, and the exponential factor $e^{rz}$ is the genus-one renormalization. This is the canonical genus-one spectral determinant of $A_0-z$.

### 4.3 Exact spectral zeta values

**Proof of (0.13)–(0.16).** For $|z|<\lambda_1=1.01879\ldots$, all factors in the product are nonzero and the logarithm has the convergent expansion
$$
\log\frac{F(z)}{F(0)}
=rz+\sum_{n=1}^{\infty}\left[\log\left(1-\frac{z}{\lambda_n}\right)+\frac{z}{\lambda_n}\right]
=rz-\sum_{m=2}^{\infty}\frac{z^m}{m}\sum_{n=1}^{\infty}\lambda_n^{-m}.
\tag{4.5}
$$
Indeed, for $|z|\le r_0<\lambda_1$ the double series is absolutely convergent because $\sum_n\sum_m |z|^m\lambda_n^{-m}/m\le \sum_n |z|^2/(\lambda_n(\lambda_n-|z|))<\infty$. Hence for every $m\ge2$,
$$
\sum_{n=1}^{\infty}\lambda_n^{-m}
=-m\,[z^m]\log\frac{F(z)}{F(0)}.
\tag{4.6}
$$
Since $\frac{d}{dz}\log(F(z)/F(0))=F'(z)/F(z)$, this also gives $\zeta_A(m)=-[z^{m-1}](F'/F)$ for $m\ge2$.

To obtain (0.15)–(0.16) without expanding products manually, set
$$
U(z):=\frac{\operatorname{Ai}(-z)}{\operatorname{Ai}(0)},\qquad
V(z):=\frac{\operatorname{Ai}'(-z)}{\operatorname{Ai}'(0)}.
\tag{4.7}
$$
Then $U(0)=V(0)=1$, $F/F(0)=UV$, and the Airy ODE gives
$$
U'(z)=-V(z)\,\frac{\operatorname{Ai}'(0)}{\operatorname{Ai}(0)}=rV(z),
\tag{4.8}
$$
while
$$
V'(z)=-\frac{\operatorname{Ai}''(-z)}{\operatorname{Ai}'(0)}
=-\frac{(-z)\operatorname{Ai}(-z)}{\operatorname{Ai}'(0)}
=\frac{z\operatorname{Ai}(-z)}{\operatorname{Ai}'(0)}
=z\,\frac{\operatorname{Ai}(0)}{\operatorname{Ai}'(0)}\,U(z)
=-\frac{z}{r}\,U(z),
\tag{4.9}
$$
because $\operatorname{Ai}'(0)/\operatorname{Ai}(0)=-r$. Consequently
$$
\frac{F'}{F}=\frac{U'}U+\frac{V'}V
=r\frac{V}{U}-\frac{z}{r}\frac{U}{V},
\tag{4.10}
$$
and comparing with the derivative of (4.5) gives (0.15). Expanding $U,V$ recursively from $U'=rV$, $V'=-(z/r)U$ with $U(0)=V(0)=1$ yields rational functions of $r$; carrying this out through order $z^7$ gives (0.16). For example, the first coefficients are $U(z)=1+rz-\frac{z^3}{6}-\frac{r z^4}{12}+O(z^5)$ and $V(z)=1-\frac{z^2}{2r}-\frac{z^3}{3}+O(z^5)$, from which $\zeta_A(2)=r^2+1/r$, $\zeta_A(3)=3/2-r^3$, and so on. $\square$

**Numerical values.** With $r=0.7290111329472269814\ldots$,
$$
\zeta_A(2)=1.9031783961594478001\ldots,\quad
\zeta_A(3)=1.1125617612151145794\ldots,\quad
\zeta_A(4)=0.9802525545762118305\ldots,
$$
and the exact formulas (0.16) reproduce the numerical sums over the first $50000$ eigenvalues to $10^{-10}$ for $m\ge4$; see `verify.py`.

### 4.4 Regularized product at $z=1$

Since $\lambda_1=1.0187929716\ldots>1$, all factors $1-1/\lambda_n$ are positive, and the product
$$
\prod_{n=1}^{\infty}\left(1-\frac1{\lambda_n}\right)e^{1/\lambda_n}
\tag{4.11}
$$
converges absolutely because $\log[(1-1/\lambda_n)e^{1/\lambda_n}]=-1/(2\lambda_n^2)+O(\lambda_n^{-3})$ and $\sum\lambda_n^{-2}<\infty$. Evaluating (0.11) at $z=1$ gives (0.17).

---

## 5. Scope, limitations, and non-claims

1. **Exact scope.** The exact spectrum is proved for $d=1$ and $(\alpha,p)=(1,2)$, and equivalently $(2,1)$ by Fourier transform. The higher-dimensional problem $|D|+g|x|^2$ in $d\ge2$ is not separable and is not solved here.
2. **Other orders and powers.** No claim is made about exact solvability for any other pair $(\alpha,p)\ne(1,2),(2,1),(2,2)$, nor about the small-$\alpha$ asymptotics (archived volume II) or the general Weyl law (archived volume I, Theorem 3(4)). The only asymptotic input used is the classical order $3/2$ growth of the Airy function.
3. **Eigenfunctions in position space.** The formulas (0.7) are exact Fourier integrals; they are not claimed to reduce to elementary or named special functions. The decay rates (0.8) are upper bounds; no sharp asymptotic coefficients are asserted.
4. **Spectral zeta values.** Formula (0.13) gives $\zeta_A(m)$ exactly for every integer $m\ge2$ (absolute convergence follows from $\lambda_n\ge\lambda_1>0$ and $\sum_n\lambda_n^{-2}<\infty$). Values at noninteger $s$ and the analytic continuation at $s=0$, $s<0$ are not addressed.
5. **Archived inputs.** Self-adjointness, compact resolvent and the scaling law (1.2) are quoted from archived Part V, Theorem 3. The present report supplies the exact solvability that archived §7.1 explicitly left open.
6. **Non-claims.** No claim of literature priority, no physical interpretation, and no assertion that the Airy identities are new as classical special-function identities. All statements are about the spectral problem defined in §1.

---

## 6. Numerical verification

`verify.py` is deterministic (no random numbers; mpmath/scipy quadrature, scipy Airy zeros, symmetric tridiagonal diagonalization) and ends with `ALL CHECKS PASSED`. It checks:

1. **Airy constants and identities.** $\operatorname{Ai}(0)$, $\operatorname{Ai}'(0)$, $F(0)=-1/(2\pi\sqrt3)$ and $r=3^{1/3}\Gamma(2/3)/\Gamma(1/3)$ to $10^{-40}$; $\operatorname{Ai}''=z\operatorname{Ai}$ at sample points.
2. **Airy zeros and interlacing.** Refined zeros of $\operatorname{Ai}$ and $\operatorname{Ai}'$ (mpmath Newton from scipy initial values), zeros satisfy the Airy equations to $10^{-40}$; interlacing (3.2) for the first ten zeros; $\lambda^e_k=-a'_k$, $\lambda^o_k=-a_k$ satisfy $F(\lambda)=0$ and the eigenfunction matching conditions.
3. **Normalization identity (0.9).** Independent numerical quadrature of $\int_{-\lambda}^\infty\operatorname{Ai}(t)^2dt$ against $\operatorname{Ai}'(-\lambda)^2+\lambda\operatorname{Ai}(-\lambda)^2$ for several $\lambda$; squared norms of $\phi^e_k,\phi^o_k$ and positivity of the constants (0.5).
4. **Finite-difference spectra.** Symmetric tridiagonal discretization of $A_0=-d^2/d\xi^2+|\xi|$ on $[-L,L]$ with Dirichlet ends; the first twelve eigenvalues agree with $\{\lambda_n\}$ up to $O(h^2)$ with the expected factor-four error reduction on grid doubling; scaling (2.7) checked for $\kappa=2,g=3$ and for the $(2,1)$ operator $-\kappa\partial_x^2+g|x|$ with $\kappa=1.5,g=0.8$.
5. **Hadamard product and zeta values.** Exact derivatives of $\log(F/F_0)$ at $z=0$ compared with (0.16) for $m=2,\dots,8$; partial sums over the first $50000$ eigenvalues compared with (0.16); the finite truncated Hadamard product at $z=1,\ 0.5,\ -0.5$ and a complex point compared with the right side of (0.11) at $10^{-3}$ level (the truncation error is the tail of $\sum\lambda_n^{-2}$); the regularized product identity (0.17).
6. **Derivative jumps.** The jumps (3.19) and the fourth-derivative jump of $\phi^o$ are evaluated from Airy derivatives at the exact zeros and shown nonzero, confirming the mechanism of (0.8).

Numerical results corroborate the proofs; they are not used as premises.

---

## 7. Sources

See `sources.md` for the separation of classical inputs, archived material, and new results.
