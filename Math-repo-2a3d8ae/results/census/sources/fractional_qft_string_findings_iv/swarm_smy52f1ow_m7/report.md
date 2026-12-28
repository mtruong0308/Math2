# Curved-space zeta anomaly of fractional Dirac operators on round spheres

**Swarm `smy52f1ow`, member `m7`, direction `d1` (target Q7).**

**Status.** This report contains complete proofs of Lemma 1, Theorems 1–3 and Proposition 1 below. All classical/imported inputs are listed explicitly in §1, §2 and `sources.md`. Deterministic verification is in `verify.py`; its saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 0. Summary of results

Let $(S^d,g_0)$ be the unit round sphere, $D$ its spin Dirac operator, and let $0<\lambda\le\tfrac12$ (the fractional order is $2\lambda\in(0,1]$). We study two spectral families of order $2\lambda$ acting on the same spinor eigenspaces:

- the **spectral fractional Dirac operator** $A_\lambda^{\rm sp}:=\operatorname{sgn}(D)|D|^{2\lambda}$;
- the **spherical conformal-fractional (Gamma-ratio) Dirac family**
  $$A_\lambda^{\rm conf}\psi_k=\operatorname{sgn}(\mu_k)\,
  \frac{\Gamma\bigl(k+\tfrac{d-1}{2}+\lambda\bigr)}
       {\Gamma\bigl(k+\tfrac{d-1}{2}-\lambda\bigr)}\psi_k ,
  \qquad k\ge1, \tag{0.1}$$
  where $\pm\mu_k=\pm\bigl(k+\tfrac{d-2}{2}\bigr)$ are the Dirac eigenvalues. At $\lambda=\tfrac12$, $A_{1/2}^{\rm conf}=D$. The eigenvalues in (0.1) are the round-sphere spectral formula for the conformal fractional Dirac operator (see §1.2 for the source and status of this identification; the formula itself is taken as the _definition_ of $A_\lambda^{\rm conf}$, so none of the proofs depend on other properties of that operator).

Write $\zeta_\lambda(s):=\zeta_{(A_\lambda^{\rm conf})^2}(s)=\operatorname{Tr}|A_\lambda^{\rm conf}|^{-2s}$ and let
$$\mathcal F_\lambda(g):=-\frac12\log\det\nolimits_\zeta\bigl((A_\lambda^{\rm conf})^2\bigr)$$
be the zeta-regularized effective action functional (so $\mathcal F=-\log|\det_\zeta A|$). The main new results are:

1. **Exact $\zeta(0)$ / constant-Weyl anomaly on $S^d$ (Theorem 1).** For every $d\ge1$ and $0<\lambda\le\tfrac12$, $\zeta_\lambda(s)$ extends meromorphically near $s=0$ and is regular there. Its value is the explicit finite Bernoulli/Hurwitz sum
   $$\zeta_\lambda(0)=\sum_{m=0}^{d-1}p_m\,\zeta_H(-m,\tfrac{d+1}{2})
   -\frac1{2\lambda}\sum_{m=0}^{d-1}p_m\,c_{m+1}(\lambda),$$
   where $p_m=[K^m]\,2^{\lfloor d/2\rfloor+1}\binom{K+(d-3)/2}{d-1}$ and
   $$c_j(\lambda)=\frac{(-1)^{j+1}}{j(j+1)}
   \bigl[B_{j+1}(\lambda)-B_{j+1}(-\lambda)\bigr].$$
   Explicitly:
   $$\begin{array}{c|c}
   d & \zeta_\lambda(0)\\ \hline
   2 & \dfrac{4\lambda^2-3}{6}\\[2mm]
   4 & \dfrac{48\lambda^4-200\lambda^2+135}{720}\\[2mm]
   6 & \dfrac{192\lambda^6-2352\lambda^4+7252\lambda^2-4725}{60480}
   \end{array}
   \qquad\text{and}\qquad \zeta_\lambda(0)=0\quad(d=1,3,5).$$
   At $\lambda=\tfrac12$ this reduces to $\zeta_{D^2}(0)$ of the ordinary Dirac Laplacian.

2. **Trace anomaly and its local density (Theorem 2).** Under a constant Weyl rescaling $g_\omega=e^{2\omega}g_0$ ($\omega\in\mathbb R$),
   $$\mathcal F_\lambda(g_\omega)-\mathcal F_\lambda(g_0)=2\lambda\,\omega\,\zeta_\lambda(0),$$
   so the integrated constant-Weyl anomaly coefficient is $\mathcal A_d(\lambda):=2\lambda\,\zeta_\lambda(0)$. In particular on $S^2$
   $$\mathcal A_2(\lambda)=\frac{4}{3}\lambda^3-\lambda,$$
   and the (constant, hence local) trace density at the round metric is
   $$\rho_\lambda=\frac{\lambda(4\lambda^2-3)}{24\pi}\,R
   \qquad(R=2\ \text{on the unit }S^2),$$
   reducing to $-R/(24\pi)$ at $\lambda=\tfrac12$. By $SO(d+1)$-invariance the same constant is the density for every infinitesimal nonconstant Weyl variation at the round metric (§4.2).

3. **Sharp distinction from the spectral fractional Dirac operator (Proposition 1).** On $S^d$ the spectral family has $\zeta_{(A_\lambda^{\rm sp})^2}(0)=\zeta_{D^2}(0)$, independent of $\lambda$. Thus on $S^2$, where $\zeta_{D^2}(0)=-\tfrac13$,
   $$\zeta_{(A_\lambda^{\rm sp})^2}(0)=-\frac13,\qquad
   \zeta_{(A_\lambda^{\rm conf})^2}(0)-\zeta_{(A_\lambda^{\rm sp})^2}(0)
   =\frac{4\lambda^2-1}{6},$$
   and the two families agree in this invariant only at $\lambda=\tfrac12$ in $(0,\tfrac12]$. On $S^4$ the difference is
   $$\frac1{15}\Bigl(\lambda^2-\frac14\Bigr)\Bigl(\lambda^2-\frac{47}{12}\Bigr),$$
   whose only zero in $(0,\tfrac12]$ is again $\lambda=\tfrac12$. The difference is explicitly controlled by the first differing lower-order spectral coefficient $c_2$ (and $c_3,c_4$ in $d=4$); see (3.12)–(3.15).

4. **Exact zeta determinants (Theorem 3).**
   $$|\det\nolimits_\zeta A_\lambda^{\rm sp}|=A_G^{8\lambda}e^{-2\lambda/3}
   \quad\text{on }S^2,\qquad
   |\det\nolimits_\zeta D_{S^2}|=A_G^4e^{-1/3},$$
   $$|\det\nolimits_\zeta D_{S^3}|=2^{-1/4}\exp\!\Bigl(-\frac{3\zeta(3)}{8\pi^2}\Bigr),$$
   with $A_G$ the Glaisher–Kinkelin constant. At $\lambda=\tfrac12$ the $S^2$ formula is the common value of both fractional families, since $A_{1/2}^{\rm conf}=A_{1/2}^{\rm sp}=D$.

All assertions are proved below; numerical checks are in §5 and `verify.py`.

---

## 1. Setup and imported facts

### 1.1 Dirac spectrum on the unit round sphere

Let $d\ge1$ and $S^d\subset\mathbb R^{d+1}$ be the unit round sphere. Its spin Dirac operator $D$ has discrete spectrum
$$\operatorname{spec}(D)=\{\pm\mu_k:\ k\ge1\},\qquad
\mu_k:=k+\frac{d-2}{2},$$
with multiplicity, _for each sign separately_,
$$r_d\binom{k+d-2}{d-1},\qquad r_d:=2^{\lfloor d/2\rfloor}. \tag{1.1}$$
Equivalently, writing $n=k-1\ge0$, the positive eigenvalues are $n+d/2$ with multiplicity $r_d\binom{n+d-1}{d-1}$. For instance, on $S^2$: $\pm k$ with multiplicity $2k$ each; on $S^3$: $\pm(k+\tfrac12)$ with multiplicity $k(k+1)$ each. Formula (1.1) is the classical round-sphere Dirac spectrum (Camporesi–Higuchi; Bär; Ginoux; see `sources.md`).

Set
$$\alpha:=\frac{d-1}{2},\qquad K_k:=k+\alpha=\mu_k+\frac12,\qquad
a:=1+\alpha=\frac{d+1}{2}. \tag{1.2}$$
Then $\mu_k=K_k-\tfrac12$, and the total multiplicity of the eigenvalue of $D^2$ (or of $|D|$) indexed by $K_k$ is
$$q_k:=2r_d\binom{k+d-2}{d-1}
   =2r_d\binom{K_k+\alpha-1}{d-1}. \tag{1.3}$$
Thus $q_k=P_d(K_k)$ where
$$P_d(K):=2r_d\binom{K+(d-3)/2}{d-1}=\sum_{m=0}^{d-1}p_mK^m\in\mathbb Q[K]. \tag{1.4}$$

### 1.2 The two fractional families

For $0<\lambda\le\tfrac12$:

**(a) Spectral fractional Dirac operator.** By functional calculus of the self-adjoint operator $D$,
$$A_\lambda^{\rm sp}:=\operatorname{sgn}(D)|D|^{2\lambda},\qquad
(A_\lambda^{\rm sp})^2=|D|^{4\lambda}=(D^2)^{2\lambda}. \tag{1.5}$$
Its squared eigenvalues are $\mu_k^{4\lambda}$, each with multiplicity $q_k$.

**(b) Conformal-fractional (Gamma-ratio) spherical family.** Motivated by the scattering/Caffarelli–Silvestre construction of fractional powers of the Dirac operator, whose round-sphere spectral formula is
$$\mathcal D^{2\lambda}_{h_0}
 =\frac{\Gamma\bigl(|\nu\!\cdot\! D_{h_0}|+\frac12+\lambda\bigr)}
        {\Gamma\bigl(|\nu\!\cdot\! D_{h_0}|+\frac12-\lambda\bigr)}
 \frac{\nu\!\cdot\! D_{h_0}}{|\nu\!\cdot\! D_{h_0}|}$$
(see Maalaoui, arXiv:2505.05706v1, §2.4 and Appendix A.2; earlier conformal-powers literature is listed in `sources.md`), and noting $|\nu\!\cdot\!D|=|D|$ with eigenvalues $\mu_k=K_k-\tfrac12$, we _define_
$$A_\lambda^{\rm conf}:=m_\lambda(|D|)\operatorname{sgn}(D),\qquad
m_\lambda(K):=\frac{\Gamma(K+\lambda)}{\Gamma(K-\lambda)},\quad
K=K_k. \tag{1.6}$$
This is an explicit self-adjoint spectral multiplier on the round sphere. At $\lambda=\tfrac12$,
$m_{1/2}(K)=\Gamma(K+\tfrac12)/\Gamma(K-\tfrac12)=K-\tfrac12=\mu_k$, so
$$A_{1/2}^{\rm conf}=D. \tag{1.7}$$
For $0<\lambda<\tfrac12$ the arguments $K-\lambda\ge 1+\alpha-\lambda>0$ so $m_\lambda(K)>0$. The formula (1.6) is taken as a definition in this report; no theorem about the general curved-space operator is used in the proofs.

### 1.3 Zeta functions, determinants, and scaling

For an operator with nonzero real discrete spectrum, we use
$$\zeta_{(A)^2}(s):=\operatorname{Tr}|A|^{-2s}=\sum_n|a_n|^{-2s},\qquad
|\det\nolimits_\zeta A|:=\exp\!\Bigl(-\frac12\zeta_{A^2}'(0)\Bigr),\qquad
\mathcal F(g):=-\frac12\log\det\nolimits_\zeta(A_g^2). \tag{1.8}$$
This is the standard zeta regularization (Ray–Singer; see `sources.md`). If all eigenvalues are multiplied by a positive constant $c$, then
$$\zeta_{c^2A^2}(s)=c^{-2s}\zeta_{A^2}(s),\qquad
\zeta_{c^2A^2}'(0)=\zeta_{A^2}'(0)-2(\log c)\zeta_{A^2}(0), \tag{1.9}$$
hence $\log\det_\zeta(cA)=\log\det_\zeta A-(\log c)\zeta_{A^2}(0)$ and
$\mathcal F(cA)-\mathcal F(A)=(\log c)\zeta_{A^2}(0)$.

Under the constant Weyl scaling $g_\omega=e^{2\omega}g_0$ of the round sphere, the spectral family (1.6) has eigenvalues scaled by $e^{-2\lambda\omega}$:
$$A_\lambda^{\rm conf}(g_\omega)=e^{-2\lambda\omega}A_\lambda^{\rm conf}(g_0) \quad\text{(in eigenvalues)}. \tag{1.10}$$
Indeed, the radius changes by $e^\omega$, and the fractional order $2\lambda$ scales as length$^{-2\lambda}$. For the spectral family (1.5) the same scaling $e^{-2\lambda\omega}$ holds because $D$ scales by $e^{-\omega}$. (For (1.10) one may also verify it directly from the definition of the conformal fractional family; in this report (1.10) is the defining scaling law of the round-sphere family.)

---

## 2. A Dirichlet-series continuation lemma

We shall need the following elementary but precise lemma.

**Lemma 1 (asymptotic Hurwitz continuation).** Let $a>0$, $D\ge0$, $\lambda>0$, $p_0,\dots,p_D\in\mathbb C$, and $P(K)=\sum_{m=0}^Dp_mK^m$. Let $(m_n)_{n\ge0}$ be positive numbers and suppose that for some $M\ge D+1$,
$$m_n=K_n^{2\lambda}\exp\!\Bigl(\sum_{j=1}^{M}c_jK_n^{-j}+O(K_n^{-M-1})\Bigr),
\qquad K_n:=a+n, \tag{2.1}$$
as $n\to\infty$, with constants $c_j\in\mathbb C$. Define
$$F(s):=\sum_{n=0}^{\infty}P(K_n)\,m_n^{-2s} \tag{2.2}$$
for $\Re s$ sufficiently large. Then $F$ extends meromorphically to a neighbourhood of $s=0$, is analytic at $s=0$, and
$$F(0)=\sum_{m=0}^{D}p_m\,\zeta_H(-m,a)
-\frac{1}{2\lambda}\sum_{m=0}^{D}p_m\,c_{m+1}. \tag{2.3}$$

**Proof.** For fixed small $s$, put $K=K_n$. From (2.1),
$$m_n^{-2s}=K^{-4\lambda s}\exp\!\Bigl(-2s\sum_{j=1}^{M}c_jK^{-j}+O_s(K^{-M-1})\Bigr). \tag{2.4}$$
Expand the exponential of the finite sum in powers of $K^{-1}$:
$$\exp\!\Bigl(-2s\sum_{j=1}^{M}c_jK^{-j}\Bigr)
=\sum_{j=0}^{M}d_j(s)K^{-j}+O_s(K^{-M-1}), \tag{2.5}$$
where $d_0(s)\equiv1$, the $d_j$ are polynomials in $s$, and for $j\ge1$
$$d_j(0)=0,\qquad d_j(s)=-2s\,c_j+O(s^2). \tag{2.6}$$
(The $O(s^2)$ includes products of the $c_\ell$ arising from the exponential.) Choose $N_0$ so large that the asymptotic relation holds for $n\ge N_0$. Splitting (2.2) at $N_0$, the finite sum is entire in $s$, while in the tail we insert (2.4)–(2.5):
$$\sum_{n=N_0}^{\infty}P(K_n)m_n^{-2s}
=\sum_{m=0}^{D}\sum_{j=0}^{M}p_md_j(s)
 \sum_{n=N_0}^{\infty}K_n^{\,m-4\lambda s-j}
 +R_{N_0}(s), \tag{2.7}$$
where the inner sums are Hurwitz zeta functions
$$\sum_{n=N_0}^{\infty}K_n^{m-4\lambda s-j}
=\zeta_H(4\lambda s+j-m,a+N_0), \tag{2.8}$$
and $R_{N_0}(s)$ is absolutely convergent and analytic in a disc around $s=0$ (the error exponent satisfies $D-4\lambda\Re s-M-1<-1$ near $0$ because $M\ge D+1$). Since Hurwitz zeta functions are meromorphic with a single simple pole at $w=1$ and residue $1$, (2.7)–(2.8) give the meromorphic continuation near $s=0$. (In fact only simple poles occur.)

At $s=0$, use $d_0(0)=1$ and $d_j(0)=0$ ($j\ge1$). The argument $\zeta_H(4\lambda s+j-m,a+N_0)$ has a pole at $s=0$ only when $j=m+1$. In that case, as $s\to0$,
$$\zeta_H(1+4\lambda s,a+N_0)=\frac{1}{4\lambda s}+O(1),$$
so by (2.6) the contribution of the $(m,j=m+1)$ term is
$$p_m\frac{(-2s\,c_{m+1})}{4\lambda s}+O(s)
=-\frac{p_mc_{m+1}}{2\lambda}+O(s).$$
All other terms with $j\ge1$ vanish at $s=0$ because $d_j(0)=0$ and their Hurwitz factor is finite. The $j=0$ terms contribute $\sum_mp_m\zeta_H(-m,a+N_0)$; adding the finite part $\sum_{n<N_0}$ and using
$$\zeta_H(w,a)=\zeta_H(w,a+N_0)+\sum_{n=0}^{N_0-1}(a+n)^{-w}$$
at $w=-m$, $j=0$, produces $\sum_mp_m\zeta_H(-m,a)$. This proves (2.3). ∎

*Remark.* Formula (2.3) shows that only the asymptotic coefficients $c_1,\dots,c_{D+1}$ can affect the value at $s=0$; the remainder of the asymptotic expansion only affects derivatives/poles elsewhere.

---

## 3. Exact $\zeta(0)$ of the spherical conformal-fractional family

### 3.1 Boundary-value calculation

We apply Lemma 1 to the sequence $m_k(\lambda)=m_\lambda(K_k)$ of (1.6), with $K_k=k+\alpha=a+(k-1)$, so the index $n$ of Lemma 1 is $n=k-1\ge0$ and the multiplicity polynomial is $P_d(K)$ from (1.4). Its degree is $D=d-1$ and we choose $M\ge d$.

The classical Stirling expansion of $\log\Gamma$ with Bernoulli polynomials $B_j$,
$$\log\Gamma(K+z)
=(K+z-\tfrac12)\log K-K+\tfrac12\log(2\pi)
+\sum_{j=1}^{M}\frac{(-1)^{j+1}B_{j+1}(z)}{j(j+1)}K^{-j}
+O(K^{-M-1}), \tag{3.1}$$
is uniform for $z$ in a compact set (see `sources.md`). Taking $z=\lambda$ minus $z=-\lambda$ yields
$$\log m_\lambda(K)=2\lambda\log K+\sum_{j=1}^{M}c_j(\lambda)K^{-j}+O(K^{-M-1}), \tag{3.2}$$
with
$$\boxed{\ c_j(\lambda)=\frac{(-1)^{j+1}}{j(j+1)}
 \bigl[B_{j+1}(\lambda)-B_{j+1}(-\lambda)\bigr]\ }. \tag{3.3}$$
In particular
$$c_1(\lambda)=-\lambda,\qquad
c_2(\lambda)=-\frac{\lambda(2\lambda^2+1)}{6},\qquad
c_3(\lambda)=-\frac{\lambda^3}{3}. \tag{3.4}$$
(Bernoulli polynomials: $B_2(x)=x^2-x+\tfrac16$, $B_3(x)=x^3-\tfrac32x^2+\tfrac12x$, $B_4(x)=x^4-2x^3+x^2-\tfrac1{30}$.)

Lemma 1 gives at once the following.

**Theorem 1 (exact $\zeta(0)$).** Let $d\ge1$, $0<\lambda\le\tfrac12$, and let $A_\lambda^{\rm conf}$ be the spectral family (1.6) on the unit round $S^d$. Then $\zeta_\lambda(s)=\zeta_{(A_\lambda^{\rm conf})^2}(s)$ is regular at $s=0$ and
$$\zeta_\lambda(0)
=\sum_{m=0}^{d-1}p_m\,\zeta_H\!\left(-m,\frac{d+1}{2}\right)
-\frac{1}{2\lambda}\sum_{m=0}^{d-1}p_m\,c_{m+1}(\lambda), \tag{3.5}$$
where $p_m$ are the coefficients of $P_d(K)$ in (1.4) and $c_j$ are given by (3.3).

**Proof.** Immediate from Lemma 1 with $a=(d+1)/2$, $D=d-1$ and (3.2)–(3.3). ∎

### 3.2 Explicit low-dimensional evaluation

Using $\zeta_H(-m,a)=-B_{m+1}(a)/(m+1)$ and the polynomials $P_d(K)$ from (1.4):

- $d=1$: $P_1(K)=2$, $\zeta_H(0,1)=-\tfrac12$, $c_1=-\lambda$; hence
  $\zeta_\lambda(0)=2(-\tfrac12)-\frac{1}{2\lambda}\,2(-\lambda)=0$.
- $d=2$: $\alpha=\tfrac12$, $P_2(K)=4K-2$ ($p_0=-2,p_1=4$), $a=\tfrac32$:
  $$\sum_m p_m\zeta_H(-m,\tfrac32)=\frac16,\qquad
  \sum_m p_mc_{m+1}=\frac{4\lambda(1-\lambda^2)}{3},$$
  so
  $$\zeta_\lambda(0)=\frac16-\frac{2(1-\lambda^2)}{3}
  =\frac{4\lambda^2-3}{6}. \tag{3.6}$$
- $d=3$: $P_3(K)=2K^2-2K$, $a=2$; the same computation gives
  $\sum_mp_m\zeta_H(-m,2)=\frac16$ and
  $\sum_mp_mc_{m+1}=\frac{\lambda}{3}$; hence $\zeta_\lambda(0)=\frac16-\frac16=0$.
- $d=4$: $P_4(K)=\frac43K^3-2K^2-\frac13K+\frac12$, $a=\tfrac52$; exact algebra gives
  $$\zeta_\lambda(0)=\frac{48\lambda^4-200\lambda^2+135}{720}. \tag{3.7}$$
- $d=5$: $P_5(K)=\frac13K^4-\frac23K^3-\frac13K^2+\frac23K$, $a=3$; exact algebra gives $0$.
- $d=6$: $P_6(K)=\frac{2}{15}K^5-\frac13K^4-\frac13K^3+\frac56K^2+\frac3{40}K-\frac3{16}$, $a=\tfrac72$; exact algebra gives
  $$\zeta_\lambda(0)=\frac{192\lambda^6-2352\lambda^4+7252\lambda^2-4725}{60480}. \tag{3.8}$$

At $\lambda=\tfrac12$ these values are
$$\zeta_{D^2}(0)=\begin{cases}
-\tfrac13,&d=2,\\ 0,&d=3,\\ \tfrac{11}{90},&d=4,\\ 0,&d=5,\\ -\tfrac{191}{3780},&d=6,
\end{cases} \tag{3.9}$$
in agreement with the direct evaluation of $\zeta_{D^2}(s)$ from the Dirac spectrum (and with the Seeley–DeWitt coefficient in $d=2$, see §4.3).

### 3.3 Lower-order coefficients and the spectral-fractional comparison

For the spectral fractional family (1.5), $|D|$ has eigenvalues $\mu_k=K-\tfrac12$ (independently of $d$), so in the same variable $K=K_k$ one has
$m_\lambda^{\rm sp}(K)=\mu_k^{2\lambda}=(K-\tfrac12)^{2\lambda}$, hence
$$\log m_\lambda^{\rm sp}(K)
=2\lambda\log K-2\lambda\sum_{j\ge1}\frac{1}{j\,2^j}\,K^{-j},
\qquad
c_j^{\rm sp}(\lambda)=-\frac{2\lambda}{j\,2^j}. \tag{3.10}$$
The value $\zeta_{(A_\lambda^{\rm sp})^2}(0)$ equals $\zeta_{D^2}(0)$ independently of $\lambda$ because
$$\zeta_{(A_\lambda^{\rm sp})^2}(s)=\zeta_{D^2}(2\lambda s). \tag{3.11}$$
Indeed, $(A_\lambda^{\rm sp})^2=(D^2)^{2\lambda}$ spectrally, so $\zeta_{(A_\lambda^{\rm sp})^2}(s)=\zeta_{D^2}(2\lambda s)$ and at $s=0$ the argument is $0$.

**Proposition 1 (sharp spectral/conformal mismatch).** On the unit $S^d$,
$$\zeta_{(A_\lambda^{\rm conf})^2}(0)-\zeta_{(A_\lambda^{\rm sp})^2}(0)
=-\frac{1}{2\lambda}\sum_{m=0}^{d-1}p_m
\bigl(c_{m+1}(\lambda)-c_{m+1}^{\rm sp}(\lambda)\bigr). \tag{3.12}$$
In particular:
- On $S^2$, $\alpha=\tfrac12$ and $p_0=-2,p_1=4$. Both families have $c_1(\lambda)=c_1^{\rm sp}(\lambda)=-\lambda$, while
  $$c_2(\lambda)-c_2^{\rm sp}(\lambda)
  =-\frac{\lambda(2\lambda^2+1)}{6}+\frac{\lambda}{4}
  =\frac{\lambda(1-4\lambda^2)}{12}. \tag{3.13}$$
  Therefore
  $$\zeta_{(A_\lambda^{\rm conf})^2}(0)-\zeta_{(A_\lambda^{\rm sp})^2}(0)
  =\frac{4\lambda^2-1}{6}, \tag{3.14}$$
  which vanishes in $0<\lambda\le\tfrac12$ only at $\lambda=\tfrac12$.
- On $S^4$,
  $$\zeta_{(A_\lambda^{\rm conf})^2}(0)-\zeta_{(A_\lambda^{\rm sp})^2}(0)
  =\frac1{15}\Bigl(\lambda^2-\frac14\Bigr)\Bigl(\lambda^2-\frac{47}{12}\Bigr), \tag{3.15}$$
  whose only zero in $(0,\tfrac12]$ is $\lambda=\tfrac12$.

**Proof.** Both families have the same multiplicity polynomial $P_d$; Lemma 1 applies to both. The pure $j=0$ term in (2.3) is independent of the family, giving (3.12). Substituting (3.4), (3.10) and the stated $p_m$ yields (3.14)–(3.15). ∎

*Interpretation.* The two operators share the leading order $2\lambda$; their $\zeta(0)$ agree at $\lambda=\tfrac12$ because both equal the Dirac operator there, but for $0<\lambda<\tfrac12$ the conformal-fractional family carries nonvanishing lower-order symbol corrections $c_j(\lambda)-c_j^{\rm sp}(\lambda)$, starting at $j=2$ on $S^2$ (because $\alpha=\tfrac12$ makes $c_1$ agree there). This gives a sharp curved-space invariant separating the two notions of fractional Dirac operator.

---

## 4. Trace anomaly, local density, and exact determinants

### 4.1 Constant-Weyl anomaly

Under $g_\omega=e^{2\omega}g_0$ the eigenvalues scale by $e^{-2\lambda\omega}$ (formula (1.10)), so by (1.9)
$$\mathcal F_\lambda(g_\omega)-\mathcal F_\lambda(g_0)
=\omega\,\zeta_\lambda(0)\cdot 2\lambda
=2\lambda\,\omega\,\zeta_\lambda(0). \tag{4.1}$$
We call
$$\mathcal A_d(\lambda):=\left.\frac{d}{d\omega}\mathcal F_\lambda(e^{2\omega}g_0)\right|_{\omega=0}
=2\lambda\,\zeta_\lambda(0) \tag{4.2}$$
the integrated constant-Weyl (trace) anomaly coefficient.

**Theorem 2.** On the unit round $S^d$,
$$\mathcal A_d(\lambda)=2\lambda\,\zeta_\lambda(0)$$
with $\zeta_\lambda(0)$ given by Theorem 1. In particular:
- $d=2$:
  $$\mathcal A_2(\lambda)
  =2\lambda\frac{4\lambda^2-3}{6}
  =\frac{4}{3}\lambda^3-\lambda,
  \qquad \mathcal A_2\!\left(\frac12\right)=-\frac13, \tag{4.3}$$
  and the trace density (constant on the round $S^2$) is
  $$\rho_\lambda=\frac{\mathcal A_2(\lambda)}{4\pi}
  =\frac{\lambda(4\lambda^2-3)}{12\pi}
  =\frac{\lambda(4\lambda^2-3)}{24\pi}\,R
  \quad(R=2). \tag{4.4}$$
  At $\lambda=\tfrac12$, $\rho_{1/2}=-R/(24\pi)$.
- $d=4$:
  $$\mathcal A_4(\lambda)
  =2\lambda\frac{48\lambda^4-200\lambda^2+135}{720}
  =\frac{\lambda(48\lambda^4-200\lambda^2+135)}{360},
  \qquad \mathcal A_4\!\left(\frac12\right)=\frac{11}{90}. \tag{4.5}$$
- $d=1,3,5$: $\mathcal A_d(\lambda)=0$ for all $0<\lambda\le\tfrac12$.

**Proof.** (4.1) is the scaling identity; insert the values of Theorem 1. The density on $S^2$ follows by dividing by the area $4\pi$; $R=2$ on the unit $S^2$. ∎

For comparison, on a general closed oriented spin surface $(M,g)$, the spectral fractional family obeys the exact local formula
$$\zeta_{(A_\lambda^{\rm sp})^2}(0)=\zeta_{D^2}(0)=-\frac{\chi(M)}{6},
\qquad
\delta_\omega\mathcal F_\lambda^{\rm sp}
=2\lambda\,a_2^{D^2}(x)\,\delta\omega(x),
\quad
a_2^{D^2}(x)=-\frac{R(x)}{24\pi}. \tag{4.6}$$
Here we used $D^2=\nabla^*\nabla+\tfrac14R$ (Lichnerowicz) acting on the rank-two spinor bundle and the Seeley–DeWitt coefficient $a_2=(4\pi)^{-1}(E+R/6)$ with $E=-R/4$ (so $\operatorname{tr}(E+R/6)=-R/6$); this gives $\zeta_{D^2}(0)=-\frac1{24\pi}\int R=-\chi/6$ by Gauss–Bonnet. Thus for the spectral family on $S^2$ the anomaly density is $-\lambda R/(12\pi)$, integrating to $-2\lambda/3$, in agreement with $\zeta^{\rm sp}(0)=-1/3$. On $S^2$ the two densities differ by $\lambda(4\lambda^2-1)/(12\pi)$, which vanishes precisely at $\lambda=\tfrac12$ (matching (3.14)).

### 4.2 Linearized nonconstant Weyl variation at the round metric

Let $F_\lambda(g)=\mathcal F_\lambda(g)$ be the zeta-regularized effective action in a neighbourhood of the round metric (for the conformal-fractional family as defined by its round-sphere spectral data and conformal scaling). At $g_0$ the first variation in a Weyl direction $\delta\omega\in C^\infty(S^d)$ is a distribution of order zero,
$$\delta F_\lambda=\int_{S^d}\langle T^\mu{}_\mu\rangle_{g_0}(x)\,\delta\omega(x)\,d\operatorname{vol}_{g_0}(x).$$
Since $(S^d,g_0)$ is homogeneous under $SO(d+1)$ and $F_\lambda$ is isometry-invariant, the one-point trace $\langle T^\mu{}_\mu\rangle_{g_0}$ is $SO(d+1)$-invariant, hence constant. Its constant value is fixed by the constant-Weyl variation (4.2), namely
$$\langle T^\mu{}_\mu\rangle_{g_0}=\frac{\mathcal A_d(\lambda)}{\operatorname{Vol}(S^d)}. \tag{4.7}$$
Thus Theorem 2 gives the exact local trace anomaly at the round metric for every infinitesimal Weyl variation. For example, on $S^2$ formula (4.4) holds pointwise; on $S^4$ with $\operatorname{Vol}(S^4)=8\pi^2/3$,
$$\langle T^\mu{}_\mu\rangle_{g_0}
=\frac{3\mathcal A_4(\lambda)}{8\pi^2}
=\frac{\lambda(48\lambda^4-200\lambda^2+135)}{960\pi^2}. \tag{4.8}$$
We emphasize that (4.7) is the linearized (one-point) anomaly at the round metric; we do not compute the finite nonconstant conformal-factor Polyakov formula.

### 4.3 Exact zeta determinants

**Theorem 3 (determinants).**
1. On the unit $S^2$, for every $0<\lambda\le\tfrac12$,
   $$\zeta_{(A_\lambda^{\rm sp})^2}(s)=4\zeta_R(4\lambda s-1),\qquad
   \zeta_{(A_\lambda^{\rm sp})^2}(0)=-\frac13,$$
   $$|\det\nolimits_\zeta A_\lambda^{\rm sp}|
   =A_G^{8\lambda}e^{-2\lambda/3}, \tag{4.9}$$
   where $A_G$ is the Glaisher–Kinkelin constant ($\zeta_R'(-1)=\tfrac1{12}-\log A_G$).
2. On the unit $S^2$ (ordinary Dirac operator, $\lambda=\tfrac12$),
   $$|\det\nolimits_\zeta D_{S^2}|=A_G^4e^{-1/3}. \tag{4.10}$$
3. On the unit $S^3$ (ordinary Dirac operator),
   $$|\det\nolimits_\zeta D_{S^3}|
   =2^{-1/4}\exp\!\Bigl(-\frac{3\zeta(3)}{8\pi^2}\Bigr). \tag{4.11}$$

**Proof.** (1) On $S^2$, $|D|$ has eigenvalues $k$ with total multiplicity $4k$ ($k\ge1$), so
$\zeta_{|A_\lambda^{\rm sp}|}(s)=4\sum_{k\ge1}k^{1-2\lambda s}=4\zeta_R(2\lambda s-1)$
and $\zeta_{(A_\lambda^{\rm sp})^2}(s)=\zeta_{|A_\lambda^{\rm sp}|}(s/2)=4\zeta_R(4\lambda s-1)$. Then
$\log|\det_\zeta A_\lambda^{\rm sp}|=-\zeta_{|A_\lambda^{\rm sp}|}'(0)=-8\lambda\zeta_R'(-1)=-8\lambda(\tfrac1{12}-\log A_G)=8\lambda\log A_G-\tfrac23\lambda$.
(2) is the case $\lambda=\tfrac12$, where $A_{1/2}^{\rm sp}=D$.
(3) On $S^3$, $\mu_k=k+\tfrac12$ with total multiplicity $2k(k+1)$. With $K=k+\tfrac12\in\{\tfrac32,\tfrac52,\dots\}$ we have $k(k+1)=K^2-\tfrac14$, hence
$$\zeta_{|D_{S^3}|}(w)
=2\sum_{K\in\frac32+\mathbb N_0}(K^2-\tfrac14)K^{-w}
=2\left[\zeta_H(w-2,\tfrac32)-\frac14\zeta_H(w,\tfrac32)\right].$$
Using $\zeta_H(s,\tfrac32)=(2^s-1)\zeta_R(s)-2^s$, we get
$$\zeta_H(0,\tfrac32)=-1,\qquad
\zeta_H'(0,\tfrac32)=-\frac32\log2,\qquad
\zeta_H'(-2,\tfrac32)=-\frac34\zeta_R'(-2)-\frac14\log2.$$
Since $\zeta_R'(-2)=-\zeta(3)/(4\pi^2)$ and $\zeta_H(-2,\tfrac32)=-\tfrac14$, $\zeta_H(0,\tfrac32)=-1$ give cancellation at $w=0$ (verifying $\zeta_{|D_{S^3}|}(0)=0$), while
$$\zeta_{|D_{S^3}|}'(0)
=2\left[\zeta_H'(-2,\tfrac32)-\frac14\zeta_H'(0,\tfrac32)\right]
=-\frac32\zeta_R'(-2)+\frac14\log2
=\frac{3\zeta(3)}{8\pi^2}+\frac14\log2.$$
Therefore $\log|\det_\zeta D_{S^3}|=-\zeta_{|D_{S^3}|}'(0)=-\frac{3\zeta(3)}{8\pi^2}-\frac14\log2$, which is (4.11). ∎

At $\lambda=\tfrac12$ on $S^2$, (4.9) and (4.10) agree, as they must because $A_{1/2}^{\rm sp}=A_{1/2}^{\rm conf}=D$.

---

## 5. Deterministic verification

`verify.py` uses fixed precision (`mpmath.mp.dps = 40`), symbolic algebra in `sympy`, and deterministic finite sums; no random numbers or adaptive external data. It checks:

1. **Spectrum reduction.** For $d=1,\dots,6$ and $k=1,\dots,30$, $m_{1/2}(K_k)=\mu_k$ numerically and exactly; the multiplicity polynomial $P_d(K_k)$ matches $2r_d\binom{k+d-2}{d-1}$ exactly for integer $d,k$.
2. **Stirling coefficients.** High-precision numerical extraction of the first six coefficients of $\log(\Gamma(K+\lambda)/\Gamma(K-\lambda))-2\lambda\log K$ at $K=10^4$, $\lambda=0.3$ and $0.7$, matches (3.3).
3. **Exact $\zeta(0)$ formula.** Symbolic evaluation of (3.5) reproduces the table in the summary for $d=1,\dots,6$; at $\lambda=\tfrac12$ it equals the independently computed direct Dirac zeta value for $d=1,\dots,8$ (including $d=8$: $2497/113400$).
4. **Analytic continuation check.** For $d=2,3,4,5,6$ and several $\lambda$, a finite-sum-plus-Hurwitz-tail regularization at $s=0$ reproduces (3.5) to better than $10^{-25}$; at convergent $s$ (e.g. $d=2,\lambda=0.3,s=10$, $d=4,\lambda=0.3,s=10$, $d=6,\lambda=0.2,s=12$) the asymptotic-Hurwitz representation agrees with the direct spectral sum extended to $2N$ within the expected tail error.
5. **Traces and anomalies.** Symbolic checks of (4.1)–(4.5), including $\mathcal A_2(\tfrac12)=-\tfrac13$, $\rho_{1/2}=-R/(24\pi)$ with $R=2$, and the closed-spin-surface identity (4.6) integrated on $S^2$.
6. **Comparison.** Symbolic verification of (3.14) and (3.15), including that their only zero in $(0,\tfrac12]$ is $\lambda=\tfrac12$.
7. **Determinants.** High-precision numerical derivatives of the zeta functions agree with (4.9)–(4.11) to better than $10^{-25}$; the numerical values are $\log|\det_\zeta D_{S^2}|\approx0.6616845748$ and $\log|\det_\zeta D_{S^3}|\approx-0.2189594807$.

The saved output `verify_output.txt` records the individual pass lines and ends in `ALL CHECKS PASSED`.

---

## 6. Scope, what is new, and what is not claimed

**New results proved here.**
- Lemma 1 (asymptotic Hurwitz continuation) and its application to Gamma-ratio spectral sequences.
- Theorem 1: exact meromorphic value $\zeta_\lambda(0)$ of the spherical Gamma-ratio (conformal-fractional) Dirac family for every $d\ge1$ and $0<\lambda\le\tfrac12$, with explicit polynomials for $d=2,4,6$ and zero values for $d=1,3,5$.
- Theorem 2 and §4.2: exact constant-Weyl anomaly coefficient and linearized local trace density at the round metric, with explicit formulas (4.3)–(4.8).
- Proposition 1: sharp comparison with the spectral fractional Dirac operator and identification of the first differing lower-order coefficient ($c_2$ on $S^2$).
- Theorem 3: exact zeta determinants on $S^2$ for all $0<\lambda\le\tfrac12$ (spectral fractional family) and on $S^2,S^3$ for the ordinary Dirac operator.

**Imported/classical inputs (not re-proved).**
- Round-sphere Dirac eigenvalues and multiplicities (1.1).
- Stirling/Bernoulli expansion (3.1), Hurwitz zeta analytic continuation and Bernoulli special values, $\zeta_R'(-1)=\tfrac1{12}-\log A_G$, $\zeta_R'(-2)=-\zeta(3)/(4\pi^2)$.
- Zeta determinant definition and scaling law (1.8)–(1.9).
- Lichnerowicz formula and Seeley–DeWitt $a_2$ coefficient (4.6), Gauss–Bonnet.
- The round-sphere spectral formula (1.6) of the conformal fractional Dirac operator is quoted from the scattering-operator literature; it is taken here as the definition of $A_\lambda^{\rm conf}$. Full conformal covariance on non-round metrics is not re-proved and is not used in the proofs.

**Not claimed.**
- No finite nonconstant conformal-factor Polyakov formula is computed; §4.2 gives the exact linearized (one-point) local anomaly at the round metric.
- No claim is made that $\zeta_\lambda(0)$ vanishes for all odd $d$ beyond the explicitly computed $d=1,3,5$; the general formula (3.5) is proved, but higher odd-dimensional cancellations are not asserted as a theorem here.
- No claim about interacting fractional fields, reflection positivity, unitarity, or a physical fractional string model.
- No claim of literature priority.

### Files
- `report.md` (this file)
- `sources.md`
- `verify.py`
- `verify_output.txt`
