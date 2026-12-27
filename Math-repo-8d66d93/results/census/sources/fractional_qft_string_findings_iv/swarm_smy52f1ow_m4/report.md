# Fractional Maxwell on the round two-sphere: magnetic-flux sectors, curved-space completions, and exact determinants

**Swarm `smy52f1ow`, member `m4`, direction `d6` (target Q2).**

**Status.** Complete proofs of Lemmas 1–4.3, Theorems 3.2–5.1, and Corollary 5.2 below, with deterministic numerical verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). Imported classical and archived facts are listed in §1 and detailed in `sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

Let $(S^2_R,g_R)$ be the round two-sphere of radius $R>0$ and area $4\pi R^2$, and let $L$ denote the Hodge Laplacian. On $2$-forms its eigenvalues are
$$
0\quad(\text{multiplicity }1,\ \text{span}\{\mathrm{dvol}_{g_R}\}),
\qquad
\lambda_\ell=\frac{\ell(\ell+1)}{R^2}\quad(\ell\ge1,\ \text{multiplicity }2\ell+1).
\tag{0.1}
$$
A compact $U(1)$ bundle of Chern number $n\in\mathbb Z$ carries curvature $2$-forms $F$ with $\int_{S^2_R}F=2\pi n$. Its harmonic component is
$$
F_h=\frac{n}{2R^2}\,\mathrm{dvol}_{g_R},
\qquad
\|F_h\|_{L^2}^2=\frac{\pi n^2}{R^2}.
\tag{0.2}
$$
The spectral fractional Maxwell action of the archive, on a fixed flux sector, is $S_\sigma[F]=\frac12\langle F,L^{\sigma-1}F\rangle$. We prove:

1. **Flux-sector obstruction for the spectral-power completion (Theorem 3.2).**
   The eigenvalue $0$ of $L$ makes the multiplier $\lambda\mapsto\lambda^{\sigma-1}$ non-finite at the harmonic mode for $0<\sigma<1$. With the spectral cutoff $L_\varepsilon=L+\varepsilon$, the flux-dependent part of the action is exactly
   $$
   \Delta S_\sigma(n;\varepsilon)=\frac{\pi n^2}{2R^2}\,\varepsilon^{\sigma-1}.
   \tag{0.3}
   $$
   Consequently, in the zeta-regularized fixed-flux partition function,
   $$
   \frac{Z_n^{\rm spec}}{Z_0^{\rm spec}}
   =\exp\!\left(-\frac{\pi n^2}{2R^2}\,\varepsilon^{\sigma-1}\right)
   \ \longrightarrow\
   \begin{cases}
   0,&0<\sigma<1,\\[2pt]
   e^{-\pi n^2/(2R^2)},&\sigma=1,\\[2pt]
   1,&\sigma>1.
   \end{cases}
   \tag{0.4}
   $$
   Thus for $0<\sigma<1$ only the zero-flux sector survives; for $\sigma>1$ every flux sector has the same weight and the flux sum diverges; $\sigma=1$ is the unique order with finite nontrivial flux weights, giving the absolutely convergent $\theta$-vacuum
   $$
   Z_1(\theta)=Z^{\rm osc}_1\sum_{n\in\mathbb Z}
   \exp\!\left(-\frac{\pi n^2}{2R^2}+in\theta\right),
   \qquad Z_1^{\rm osc}=1 .
   \tag{0.5}
   $$

2. **A well-defined curved-space completion from the Branson–Graham–Zworski (BGW) operator (Theorems 4.1, 4.4).**
   For $0<\sigma<1$, the BGW conformal fractional Laplacian on functions has positive eigenvalues
   $$
   p_\ell(1-\sigma,R)
   =R^{-2(1-\sigma)}
     \frac{\Gamma(\ell+2-\sigma)}{\Gamma(\ell+\sigma)},
   \qquad \ell\ge0.
   \tag{0.6}
   $$
   Transporting it to $2$-forms by the Hodge star and defining
   $S^{\rm BGW}_\sigma[F]=\frac12\langle F,P_{1-\sigma}^{-1}F\rangle$
   gives a positive quadratic form on **every** closed $2$-form, including the harmonic flux mode. Its flux action is
   $$
   \boxed{\
   S^{\rm BGW}_\sigma(n)
   =\frac{\pi n^2}{2}\,R^{-2\sigma}
     \frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}
   \ }
   \tag{0.7}
   $$
   and the fixed-flux ratio is
   $Z_n^{\rm BGW}/Z_0^{\rm BGW}
    =\exp(-S^{\rm BGW}_\sigma(n))$.
   The $\theta$-vacuum
   $$
   Z^{\rm BGW}_\sigma(\theta)
   =Z^{\rm BGW,osc}_\sigma(R)\sum_{n\in\mathbb Z}
     \exp\!\left(-\frac{\pi n^2}{2}R^{-2\sigma}
       \frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}+in\theta\right)
   \tag{0.8}
   $$
   converges absolutely for every real $\theta$ and every $0<\sigma<1$. As $\sigma\uparrow1$, the flux action tends to the ordinary Maxwell value $\pi n^2/(2R^2)$. As $\sigma\downarrow0$, it diverges like $\pi n^2/(2R^2)\,\Gamma(\sigma)\to\infty$, so only $n=0$ survives.

3. **Exact determinant of the BGW completion at $\sigma=\frac12$ (Lemma 4.3, Theorem 4.4).**
   At $\sigma=\frac12$, $P_{1/2}$ is the archived operator with eigenvalues $\ell+\frac12$, and the nonzero-mode gauge-fixed partition function is
   $$
   \boxed{\
   Z^{\rm BGW,osc}_{1/2}(R)
   =R^{11/24}\bigl(\det{}'_\zeta P_{1/2}^{S^2}\bigr)^{1/2}
   =R^{11/24}\,\frac{2^{13/24}e^{1/24}}{A_G^{1/2}}
   \ }
   \tag{0.9}
   $$
   where $A_G$ is the Glaisher–Kinkelin constant, and $\det'_\zeta P_{1/2}=2\det_\zeta P_{1/2}=2\cdot2^{1/12}e^{1/12}/A_G$. In particular $Z^{\rm BGW,osc}_{1/2}(1)=1.340099883289\ldots$ and the flux weight at $R=1$ is $e^{-\pi n^2}$.

4. **Exact spectral determinant and constant-Weyl laws (Lemma 3.1, Theorem 5.1).**
   For the spectral-power completion,
   $$
   Z^{\rm spec,osc}_\sigma(R)
   =\bigl(\det{}'_\zeta L_{g_R}\bigr)^{(1-\sigma)/2}
   =R^{2(1-\sigma)/3}\bigl(\det{}'_\zeta L_{S^2}\bigr)^{(1-\sigma)/2},
   \tag{0.10}
   $$
   with the archived exact value $\det'_\zeta L_{S^2}=e^{-\zeta'_L(0)}$, $\zeta'_L(0)=-1.1616845748018\ldots$. Under a constant Weyl rescaling $g\mapsto cg$,
   $$
   Z^{\rm spec,osc}_\sigma(cg)=c^{(1-\sigma)/3}Z^{\rm spec,osc}_\sigma(g),
   \qquad
   Z^{\rm BGW,osc}_{1/2}(cg)=c^{11/48}Z^{\rm BGW,osc}_{1/2}(g).
   \tag{0.11}
   $$
   The first exponent differs from the archived flat-torus value $(1-\sigma)/2$ because $\zeta_L(0)=\chi/6-1=-\frac23$ on $S^2$ rather than $-1$ on $T^2$. At $\sigma=\frac12$ on the unit sphere,
   $$
   Z^{\rm spec,osc}_{1/2}(1)
   =e^{-\zeta'_L(0)/4}
   =\bigl(\det{}'_\zeta L_{S^2}\bigr)^{1/4}
   =1.3369904345755\ldots,
   \tag{0.12}
   $$
   and
   $$
   \frac{Z^{\rm BGW,osc}_{1/2}(1)}{Z^{\rm spec,osc}_{1/2}(1)}
   =\sqrt{\frac{2\det_\zeta P_{1/2}}{\det'_\zeta B}}
   =1.002325707524\ldots\neq1,
   \tag{0.13}
   $$
   where $B=(-\Delta_{S^2})^{1/2}$ has $\det'_\zeta B=e^{-\zeta'_L(0)/2}$. The two completions therefore also have inequivalent constant-Weyl anomalies.

5. **Flux stress-tensor trace (Corollary 5.2).**
   For any completion whose action scales as $S_\sigma(cg)=c^{-\sigma}S_\sigma(g)$, the integrated stress-tensor trace in the flux-$n$ sector obeys $\int T^\mu{}_\mu\,\mathrm{dvol}_g=2\sigma S_\sigma$. Hence the flux contribution is nonzero and local only for ordinary Maxwell ($\sigma=1$), vanishes for the spectral completion with $\sigma>1$, diverges in the cutoff sense for $0<\sigma<1$, and equals
   $$
   \int_{S^2_R}T^\mu{}_\mu\,\mathrm{dvol}_{g_R}\Big|_{\rm flux}
   =\sigma\pi n^2R^{-2\sigma}\frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}
   \tag{0.14}
   $$
   for the BGW completion.

---

## 1. Definitions, hypotheses, and imported facts

### 1.1 Geometry and spectrum

Let $S^2_R\subset\mathbb R^3$ be the round sphere of radius $R>0$ with metric $g_R$ and volume form $\mathrm{dvol}_{g_R}$ satisfying
$$
\operatorname{Area}(g_R)=4\pi R^2.
$$
We use the positive Hodge Laplacian $L_k=d d^*+d^*d$ on $k$-forms. The scalar ($0$-form) Laplacian has eigenvalues
$$
-\Delta_{g_R}Y_{\ell m}=\frac{\ell(\ell+1)}{R^2}Y_{\ell m},
\qquad \ell=0,1,2,\ldots,\quad m=-\ell,\ldots,\ell,
\tag{1.1}
$$
with multiplicity $2\ell+1$. On $2$-forms the Hodge star is an isometry onto functions, and the Hodge Laplacian on $2$-forms is isospectral to the scalar Laplacian. We denote its eigenvalues by the same symbol:
$$
L_2 f\,\mathrm{dvol}_{g_R}=\frac{\ell(\ell+1)}{R^2}\,f\,\mathrm{dvol}_{g_R},
\qquad \ell\ge1,
\tag{1.2}
$$
with the single zero eigenvalue at $\ell=0$, eigenvectors the constant multiples of $\mathrm{dvol}_{g_R}$.

### 1.2 Gauge field, Chern number, and harmonic decomposition

A compact $U(1)$ principal bundle $P\to S^2_R$ is classified by its first Chern class $n\in\mathbb Z$. For any connection $A$ with curvature $F=dA$,
$$
\frac{1}{2\pi}\int_{S^2_R}F=n,
\qquad\text{equivalently}\qquad
\int_{S^2_R}F=2\pi n.
\tag{1.3}
$$
The space of $2$-forms decomposes orthogonally in $L^2$ as
$$
\Omega^2(S^2_R)=\mathcal H^2(S^2_R)\oplus d\Omega^1(S^2_R),
\qquad \dim\mathcal H^2=1,
\tag{1.4}
$$
where $\mathcal H^2$ is spanned by $\mathrm{dvol}_{g_R}$. We write
$$
F=F_h+F_{\rm ex},\qquad
F_h=\frac{\int F}{\int\mathrm{dvol}}\,\mathrm{dvol}_{g_R}
   =\frac{n}{2R^2}\,\mathrm{dvol}_{g_R},
\qquad
F_{\rm ex}=F-F_h\in d\Omega^1.
\tag{1.5}
$$
The $L^2$ norm of the harmonic part is
$$
\|F_h\|^2
 =\int_{S^2_R}\left(\frac{n}{2R^2}\right)^2\mathrm{dvol}
 =\frac{n^2}{4R^4}\,4\pi R^2
 =\frac{\pi n^2}{R^2}.
\tag{1.6}
$$
For a form $F$ of arbitrary flux we denote by $F_{\rm ex}$ its projection onto $d\Omega^1$.

### 1.3 Imported classical facts

We use the following standard facts (references in `sources.md`):

- **(C1) Hodge theory on $S^2$.** Orthogonal decomposition of forms, $H^1(S^2)=0$, $H^2(S^2)\cong\mathbb R$, and the spectrum (1.1)–(1.2). On $1$-forms,
  $$
  \Omega^1(S^2_R)=dC^\infty(S^2_R)\oplus d^*C^\infty(S^2_R),
  \tag{1.7}
  $$
  orthogonally, where $d^*$ is the codifferential; the two summands are called exact and coexact. On the coexact summand, $d^*d=L_1$ is the Hodge Laplacian, and $d$ maps the coexact $\ell$-eigenspace isomorphically onto the mean-zero $2$-form $\ell$-eigenspace.
- **(C2) Dirac quantization on $S^2$.** Compact $U(1)$ bundles have $\int F=2\pi n$, Eq. (1.3).
- **(C3) Constant conformal scaling of the Hodge Laplacian.** Under $g\mapsto cg$ with $c>0$ on a surface, the Hodge Laplacian on $2$-forms satisfies $L_{2,cg}=c^{-1}L_{2,g}$, and $L^p(\Omega^2)$ inner products scale by $c^{-1}$.
- **(C4) Spectral functional calculus and zeta determinants.** For a positive self-adjoint operator $A$ with eigenbasis $\{\lambda_j\}$ and zeta function $\zeta_A(w)=\sum_j\lambda_j^{-w}$ continuing holomorphically to $w=0$,
  $$
  \det{}_\zeta A=\exp\bigl(-\zeta_A'(0)\bigr),
  \qquad
  \zeta_{A^\alpha}(w)=\zeta_A(\alpha w),
  \qquad
  \det{}_\zeta(A^\alpha)=\bigl(\det{}_\zeta A\bigr)^\alpha .
  \tag{1.8}
  $$
  If all eigenvalues of $A$ are multiplied by $a>0$, then
  $$
  \zeta_{aA}(w)=a^{-w}\zeta_A(w),\qquad
  \det{}_\zeta(aA)=a^{\zeta_A(0)}\det{}_\zeta A .
  \tag{1.9}
  $$
- **(C5) Abelian Faddeev–Popov/BRST gauge fixing.** Standard $L^2$ measures on $A$ and on the gauge parameter, Lorenz gauge $d^*A=0$, give the finite-dimensional determinant count reproduced in Lemma 2 below.
- **(C6) Metric variation of the action.** For a diffeomorphism-invariant $S[F;g]$ depending on the metric and on $F$ only,
  $$
  \delta S[F;g]\Big|_{\text{constant scale}}
   =\frac12\int T^{\mu\nu}\delta g_{\mu\nu}\,\mathrm{dvol}_g ,
  \qquad
  \int T^\mu{}_\mu\,\mathrm{dvol}_g=-2\left.\frac{d}{d\varepsilon}\right|_{0}
   S[F;e^{\varepsilon}g]
  \tag{1.10}
  $$
  for the symmetric Hilbert stress tensor; this is the standard Ward identity. If $S[F;cg]=c^{-\sigma}S[F;g]$, then $\int T^\mu{}_\mu=2\sigma S[F;g]$.

### 1.4 Archived inputs (imported, not reproved as new)

- **(A1) Fractional Maxwell action and flat-torus results.** From `results/fractional_qft_string_findings/swarm_smy45encj_m7/report.md` and `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m4/report.md`:
  $$
  S_\sigma[F]=\frac14\int F_{\mu\nu}(L)^{\sigma-1}F^{\mu\nu}\,\mathrm{dvol}
   =\frac12\langle F,L^{\sigma-1}F\rangle_{2\text{-forms}},
  \qquad 0<\sigma<\infty,
  \tag{1.11}
  $$
  on mean-zero (or nonzero-mode) $2$-forms, its equivalence with the La Nave–Phillips fractional $1$-form action on flat space, the BRST finite-dimensional determinant count, and the flat-torus partition function
  $$
  Z^{\rm torus,osc}_\sigma=(Ay|\eta(\tau)|^4)^{(1-\sigma)/2}.
  $$
  The present report does not re-prove the flat-space equivalence or positivity threshold; it imports the action (1.11) and the BRST measure convention.
- **(A2) Sphere spectral determinants.** From `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m2/report.md`, Lemma 5.1 and Theorems 1–2:
  $$
  \zeta_L(w):=\sum_{\ell=1}^\infty (2\ell+1)[\ell(\ell+1)]^{-w},
  \qquad
  \zeta_L(0)=-\frac23,
  \tag{1.12}
  $$
  $$
  \zeta_L'(0)
   =2\log A_G+\frac{\gamma}{2}-\frac76-\frac76\log2
     +\sum_{j=2}^\infty\frac{2}{j\,4^j}\,
       \zeta_H\!\left(2j-1,\frac32\right)
   =-1.1616845748018037\ldots,
  \tag{1.13}
  $$
  $$
  \det{}_\zeta' L_{S^2}=\exp\bigl(-\zeta_L'(0)\bigr)
   =3.195311486059186\ldots,
  \qquad
  \det{}_\zeta' B
   =\exp\!\left(-\frac12\zeta_L'(0)\right)
   =1.787543422146490\ldots,
  \tag{1.14}
  $$
  where $B=(-\Delta_{S^2})^{1/2}$.
- **(A3) BGW conformal fractional Laplacian on $S^2$.** From `results/fractional_qft_string_findings/swarm_smy45encj_m5/` and `swarm_smy50crzj_m2`, for $d=2$ and $s$ away from poles,
  $$
  P_s^{S^2}=\frac{\Gamma(\mathcal A+\frac12+s)}{\Gamma(\mathcal A+\frac12-s)},
  \qquad
  \mathcal A=\sqrt{-\Delta_{S^2}+\frac14},
  \qquad
  P_s^{S^2}Y_{\ell m}=\frac{\Gamma(\ell+1+s)}{\Gamma(\ell+1-s)}Y_{\ell m}.
  \tag{1.15}
  $$
  At $s=\frac12$, $P_{1/2}^{S^2}Y_{\ell m}=(\ell+\frac12)Y_{\ell m}$, and
  $$
  \det{}_\zeta P_{1/2}^{S^2}
   =\frac{2^{1/12}e^{1/12}}{A_G}
   =0.897933848596\ldots .
  \tag{1.16}
  $$
  On the unit sphere $\zeta_{P_{1/2}}(w)=2\zeta_H(w-1,\frac12)=2(2^{w-1}-1)\zeta(w-1)$ and $\zeta_{P_{1/2}}(0)=\frac{1}{12}$; the zero mode $\ell=0$ contributes $2^w$ to the sum, so the primed zeta function (omitting $\ell=0$) is
  $$
  \zeta_{P_{1/2},\mathrm{primed}}(w)
   =\zeta_{P_{1/2}}(w)-2^w,
  \qquad
  \zeta_{P_{1/2},\mathrm{primed}}(0)=-\frac{11}{12},
  \tag{1.17}
  $$
  and $\det'_\zeta P_{1/2}^{S^2}=2\det_\zeta P_{1/2}^{S^2}=1.795867697192\ldots$.

---

## 2. General spectral-multiplier reduction on $S^2$

We treat both completions of the fractional Maxwell action in one algebraic framework. Let a sequence of positive real numbers $\{m_\ell\}_{\ell\ge1}$ be given, together with a finite nonnegative number $m_0$ (when it exists). Define the diagonal positive operator $m(L_2)$ on $2$-forms by
$$
m(L_2)F=\sum_{\ell\ge0}m_\ell\,F_\ell,
\qquad F=\sum_{\ell\ge0}F_\ell
\quad (F_\ell\text{ in the degree-}\ell\text{ eigenspace}),
\tag{2.1}
$$
and, when $m_0$ is finite, the quadratic action
$$
S_m[F]:=\frac12\langle F,m(L_2)F\rangle_{L^2}
 =\frac12\sum_{\ell\ge0}m_\ell\|F_\ell\|^2 .
\tag{2.2}
$$
For the spectral-power completion one has $m_\ell=\lambda_\ell^{\sigma-1}$ for $\ell\ge1$ and no finite $m_0$ when $0<\sigma<1$; for the BGW completion $m_\ell$ is the inverse of (1.15) at $s=1-\sigma$.

### Lemma 1 (Hodge reduction and flux splitting)

Let $F\in\Omega^2(S^2_R)$ be a closed $2$-form with flux $\int_{S^2_R}F=2\pi n$, decomposed as $F=F_h+F_{\rm ex}$ in (1.4)–(1.5). Then:

1. $F_h\in\ker L_2$, $\|F_h\|^2=\pi n^2/R^2$, and $F_h\perp F_{\rm ex}$.
2. There is a unique coexact $1$-form $A_T$ (modulo constants) with $F_{\rm ex}=dA_T$; moreover
   $$
   \|F_{\rm ex}\|^2=\langle A_T,L_1 A_T\rangle,
   \qquad
   d^*dA_T=L_1A_T.
   \tag{2.3}
   $$
3. For every $\ell\ge1$ eigenspace of the Hodge Laplacian, the operator $d$ maps the coexact $1$-form $\ell$-eigenspace isomorphically onto the mean-zero $2$-form $\ell$-eigenspace with
   $$
   S_m[A_T\text{-mode at }\ell]
   =\frac12\,\lambda_\ell\,m_\ell\,\|A_{T,\ell}\|^2
   \quad\text{per real component},
   \tag{2.4}
   $$
   and the total action splits as
   $$
   \boxed{\
   S_m[F]
   =\frac12\,m_0\,\|F_h\|^2
    +\frac12\sum_{\ell=1}^\infty
      \lambda_\ell m_\ell\,
      \sum_{\alpha=1}^{2\ell+1}|a_{\ell\alpha}|^2
   \ }
   \tag{2.5}
   $$
   in an orthonormal real eigenbasis $\{A_{T,\ell,\alpha}\}$ of the coexact $1$-forms. In particular, the flux coupling is determined solely by $m_0$:
   $$
   S_m(F_h)=\frac{\pi n^2}{2R^2}\,m_0 .
   \tag{2.6}
   $$

**Proof.** Statement 1 follows from (1.4)–(1.6) and the harmonicity of $\mathrm{dvol}_{g_R}$. Statement 2 is the Hodge decomposition (1.7): since $F_{\rm ex}$ is exact and orthogonal to the harmonic line, $F_{\rm ex}=dA_T$ with $A_T=d^*\psi$ coexact; $d^*A_T=0$ and the identity $d^*d=L_1$ on coexact forms give (2.3). For statement 3, take a scalar eigenfunction $Y_{\ell\alpha}$ with $-\Delta Y_{\ell\alpha}=\lambda_\ell Y_{\ell\alpha}$. Then $A_{T,\ell,\alpha}=*dY_{\ell\alpha}$ is a basis of the coexact $\ell$-eigenspace (with the sign convention of the Hodge star), and
$dA_{T,\ell,\alpha}=\pm\lambda_\ell Y_{\ell\alpha}\mathrm{dvol}_{g_R}$; hence
$$
\|A_{T,\ell,\alpha}\|^2=\|dY_{\ell\alpha}\|^2
 =\lambda_\ell\|Y_{\ell\alpha}\|^2,
\qquad
\|dA_{T,\ell,\alpha}\|^2=\lambda_\ell^2\|Y_{\ell\alpha}\|^2
 =\lambda_\ell\|A_{T,\ell,\alpha}\|^2.
$$
Since $dA_{T,\ell,\alpha}$ is still in the degree-$\ell$ eigenspace of $L_2$, $m(L_2)dA_{T,\ell,\alpha}=m_\ell\,dA_{T,\ell,\alpha}$, so
$$
\langle dA_{T,\ell,\alpha},m(L_2)dA_{T,\ell,\alpha}\rangle
 =m_\ell\|dA_{T,\ell,\alpha}\|^2
 =\lambda_\ell m_\ell\|A_{T,\ell,\alpha}\|^2.
$$
Summing over $\alpha$ and using orthogonality of the eigenspaces yields (2.5). The harmonic term follows from $m(L_2)F_h=m_0F_h$ and (1.6). ∎

### Lemma 2 (Abelian BRST determinant count)

Fix a positive multiplier sequence $\{m_\ell\}_{\ell\ge1}$ as in (2.1), and work in fixed flux sector $n$. With the standard $L^2$ path-integral measure on connections and gauge parameters and Lorenz gauge fixing $d^*A=0$, the nonzero-mode gauge-fixed Gaussian factor of the action (2.5) is, in a finite truncation $\ell\le N$,
$$
Z_{m,N}^{\rm osc}
 =\prod_{\ell=1}^N m_\ell^{-(2\ell+1)/2}.
\tag{2.7}
$$
Consequently, whenever the zeta function
$$
\zeta_m(w):=\sum_{\ell=1}^\infty(2\ell+1)\,m_\ell^{-w}
\tag{2.8}
$$
continues holomorphically to $w=0$, the zeta-regularized nonzero-mode factor is
$$
\boxed{\
Z_m^{\rm osc}
 =\det{}'_\zeta m(L_2)^{-1/2}
 =\exp\!\left(\frac12\zeta_m'(0)\right).
\ }
\tag{2.9}
$$
In particular it is independent of the flux sector $n$ and of the choice of Lorenz-type gauge-fixing parameter; the flux dependence resides entirely in the classical factor $\exp(-S_m(F_h))$.

**Proof.** Truncate to degrees $\ell\le N$. On $S^2$, for each $\ell\ge1$ there are three equal-size $2\ell+1$-dimensional spaces:

- the coexact (physical) $1$-form modes, with Gaussian kernel $\lambda_\ell m_\ell$ by (2.4), giving a factor $(\lambda_\ell m_\ell)^{-(2\ell+1)/2}$;
- the exact (longitudinal) $1$-form modes $d\chi$, whose gauge-fixing delta function $\delta(d^*A)=\delta(L_1\chi)$ contributes (orthonormalizing $u=L_1^{1/2}\chi$ on each mode) the inverse Jacobian $\lambda_\ell^{-(2\ell+1)/2}$;
- the complex scalar ghost modes, with kernel $L_1$, giving a factor $\lambda_\ell^{2\ell+1}$.

Multiplying,
$$
(\lambda_\ell m_\ell)^{-(2\ell+1)/2}
\ \lambda_\ell^{-(2\ell+1)/2}\ \lambda_\ell^{2\ell+1}
 =m_\ell^{-(2\ell+1)/2},
$$
which proves (2.7). The constant gauge mode and the flux mode are not integrated: the constant gauge transformation is the global $U(1)$ stabilizer (factored out), and the harmonic curvature component is fixed by the sector $n$. Since (2.7) is the finite-dimensional pattern of the zeta-regularized infinite product, its continuation is (2.9); the common per-mode Gaussian normalization factors cancel from all sector and completion ratios. ∎

---

## 3. The spectral-power completion and the flux-sector obstruction

### 3.1 Definition and nonzero-mode determinant

For $0<\sigma<\infty$ let
$$
m_\ell^{\rm spec}=\lambda_\ell^{\sigma-1}
 =\left[\frac{\ell(\ell+1)}{R^2}\right]^{\sigma-1},
 \qquad \ell\ge1.
\tag{3.1}
$$
On the orthogonal complement of the harmonic $2$-form, $m^{\rm spec}(L_2)=L_2^{\sigma-1}$ is the positive spectral power agreeing with the archived flat-space fractional Maxwell action (1.11).

**Lemma 3.1.** For every $\sigma>0$ and every $R>0$,
$$
\zeta_{m^{\rm spec}}(w)
 =\sum_{\ell=1}^\infty(2\ell+1)\lambda_\ell^{-(\sigma-1)w}
 =\zeta_L\bigl((\sigma-1)w\bigr)
\tag{3.2}
$$
is holomorphic at $w=0$ (with the value $\zeta_L(0)=-\frac23$), and
$$
Z_{\sigma}^{\rm spec,osc}(R)
 =\exp\!\left(\frac{(\sigma-1)}2\,\zeta_L'(0)\right)
 =\bigl(\det{}_\zeta' L_{g_R}\bigr)^{(1-\sigma)/2}.
\tag{3.3}
$$
Using the scaling $L_{g_R}=R^{-2}L_{g_1}$ and (C4), this is
$$
Z_{\sigma}^{\rm spec,osc}(R)
 =R^{2(1-\sigma)/3}\bigl(\det{}'_\zeta L_{S^2}\bigr)^{(1-\sigma)/2}
 =R^{2(1-\sigma)/3}\exp\!\left(-\frac{1-\sigma}{2}\zeta_L'(0)\right).
\tag{3.4}
$$
At $\sigma=1$, $Z_1^{\rm spec,osc}=1$. At $\sigma=\frac12$ and $R=1$,
$$
Z_{1/2}^{\rm spec,osc}(1)
 =\exp\!\left(-\frac14\zeta_L'(0)\right)
 =1.336990434575539\ldots .
\tag{3.5}
$$

**Proof.** Equation (3.2) is immediate from $\lambda_\ell^{(\sigma-1)}$ and the definition of $\zeta_L$; the scalar zeta series converges initially for $\operatorname{Re}w>1/(\sigma-1)$ when $\sigma>1$ and continues meromorphically; in all cases $\zeta_L(s)$ is holomorphic at $s=0$ with value $-\frac23$ by (1.12). Equation (2.9) gives
$Z=\exp(\frac12 (\sigma-1)\zeta_L'(0))=(\det'L)^{(1-\sigma)/2}$. Under $g\mapsto R^2g$, $L_{g_R}=R^{-2}L_{g_1}$; (1.9) with $a=R^{-2}$ and $\zeta_L(0)=-\frac23$ gives
$\det'L_{g_R}=(R^{-2})^{-2/3}\det'L_{g_1}=R^{4/3}\det'L_{g_1}$; raising to $(1-\sigma)/2$ yields $R^{2(1-\sigma)/3}$. ∎

### 3.2 The harmonic-mode obstruction

The harmonic eigenvalue of $L_2$ is $\lambda_0=0$. The spectral multiplier $\lambda\mapsto\lambda^{\sigma-1}$ has the following behavior at $\lambda=0$:
$$
\lim_{\lambda\downarrow0}\lambda^{\sigma-1}
 =\begin{cases}
 +\infty,&0<\sigma<1,\\
 1,&\sigma=1,\\
 0,&\sigma>1.
 \end{cases}
\tag{3.6}
$$
For $0<\sigma<1$ this is not a bounded spectral function at $0$; the quadratic form of $L_2^{\sigma-1}$ on any $F$ with $F_h\neq0$ diverges. To make this quantitative and regulator-independent, define for $\varepsilon>0$ the shifted Laplacian $L_{\varepsilon}=L_2+\varepsilon$ and the regulated action
$$
S_\sigma^{(\varepsilon)}[F]
 =\frac12\langle F,(L_2+\varepsilon)^{\sigma-1}F\rangle .
\tag{3.7}
$$
On the harmonic component, $(L_2+\varepsilon)^{\sigma-1}F_h=\varepsilon^{\sigma-1}F_h$, while on every nonzero eigenspace $(L_2+\varepsilon)^{\sigma-1}\to L_2^{\sigma-1}$ as $\varepsilon\downarrow0$ by the spectral functional calculus on the smooth exact part. Hence
$$
S_\sigma^{(\varepsilon)}[F]
 =S_\sigma[F_{\rm ex}]
  +\frac{\pi n^2}{2R^2}\,\varepsilon^{\sigma-1}
\tag{3.8}
$$
for every smooth closed $F$ with flux $2\pi n$.

### Theorem 3.2 (sharp flux trichotomy for the spectral completion)

Let $0<\sigma<\infty$, let $n\in\mathbb Z$ be the Chern number of a compact $U(1)$ bundle over $S^2_R$, and let $Z_n^{\rm spec}$ denote the zeta-regularized gauge-fixed partition function in sector $n$ with the harmonic flux action regularized by $L_\varepsilon$. Then:

1. **$0<\sigma<1$ (flux forbidden).** For every $n\neq0$,
   $$
   \frac{Z_n^{\rm spec}}{Z_0^{\rm spec}}
   =\exp\!\left(-\frac{\pi n^2}{2R^2}\,\varepsilon^{\sigma-1}\right)
   \xrightarrow[\varepsilon\downarrow0]{}0 .
   \tag{3.9}
   $$
   The ordered sum over sectors reduces to the zero-flux sector: $\lim_{\varepsilon\downarrow0}Z^{\rm spec}(\theta)=Z_0^{\rm spec}$, independent of the $\theta$-angle (the total $n\neq0$ tail is bounded by $2e^{-A}/(1-e^{-A})$ with $A=\pi\varepsilon^{\sigma-1}/(2R^2)\to\infty$).
2. **$\sigma=1$ (ordinary Maxwell; finite nontrivial flux).** Here $m_0=1$ and
   $$
   \frac{Z_n^{\rm spec}}{Z_0^{\rm spec}}
   =e^{-\pi n^2/(2R^2)},
   \qquad
   Z_1(\theta)
   =\sum_{n\in\mathbb Z}e^{-\pi n^2/(2R^2)+in\theta}
   =\vartheta_3\!\left(\frac{\theta}{2},e^{-\pi/(2R^2)}\right),
   \tag{3.10}
   $$
   where the sum converges absolutely for every $\theta\in\mathbb R$ (and $Z_1^{\rm osc}=1$).
3. **$\sigma>1$ (flux degeneracy).** Here $m_0=0$, the harmonic mode contributes zero action, and
   $$
   \frac{Z_n^{\rm spec}}{Z_0^{\rm spec}}=1
   \quad\text{for every }n\in\mathbb Z.
   \tag{3.11}
   $$
   Consequently the unweighted sum over flux sectors $\sum_{n\in\mathbb Z}Z_n^{\rm spec}$ diverges, and the $\theta$-weighted sum $\sum_n e^{in\theta}$ does not converge as an ordinary function of $\theta$ (it is $2\pi$ times the periodic delta distribution).

Thus $\sigma=1$ is the unique order in $(0,\infty)$ for which the spectral-power fractional Maxwell theory on $S^2_R$ has finite, nontrivial, absolutely summable magnetic flux weights.

**Proof.** In a fixed flux sector $n$, the path integral splits as $Z_n^{\rm spec}=Z_0^{\rm spec}\exp(-S_\sigma^{(\varepsilon)}(F_h))$ by Lemma 1 and Lemma 2, because the nonzero-mode determinant is independent of $n$ and $F_{\rm ex}$ is the same fluctuation variable in every sector. Equation (3.8) gives the ratio in (3.9). For $0<\sigma<1$, $\varepsilon^{\sigma-1}\to\infty$, so the ratio tends to $0$ for every $n\neq0$, and the $n=0$ term remains. At $\sigma=1$, $(L_2+\varepsilon)^0=\mathrm{id}$ for all $\varepsilon$, and (3.8) gives $S_1(F_h)=\pi n^2/(2R^2)$ by (2.6); the series in (3.10) is bounded by $\sum_n e^{-\pi n^2/(2R^2)}<\infty$. For $\sigma>1$, $\varepsilon^{\sigma-1}\to0$, so the harmonic action tends to $0$ and every sector has the same weight; the divergence statement is immediate. ∎

**Remark 3.3 (noncommuting limits).** The limits $\varepsilon\downarrow0$ and $\sigma\to1$ do not commute on the nonzero flux sectors: for fixed $\varepsilon$, the ratio $e^{-\pi n^2\varepsilon^{\sigma-1}/(2R^2)}$ tends to $1$ as $\sigma\to1$ from either side, while at fixed $\sigma\neq1$ it tends to $0$ or $1$ as $\varepsilon\downarrow0$. This isolates the obstruction at the zero eigenvalue of $L_2$; it is not a statement about the exact-mode spectrum, which varies smoothly in $\sigma$.

---

## 4. The BGW curved-space completion

### 4.1 Definition and positivity

For $0<\sigma<1$, set $s=1-\sigma\in(0,1)$. On the unit sphere the BGW operator (1.15) has positive eigenvalues $\Gamma(\ell+1+s)/\Gamma(\ell+1-s)$; under $g\mapsto R^2g_1$ it scales by $R^{-2s}=R^{-2(1-\sigma)}$ because it is a conformal operator of order $2s$. Hence on $S^2_R$,
$$
p_\ell(1-\sigma,R)
 =R^{-2(1-\sigma)}\,
   \frac{\Gamma(\ell+2-\sigma)}{\Gamma(\ell+\sigma)}>0,
 \qquad \ell\ge0,\quad 0<\sigma<1.
\tag{4.1}
$$
Indeed both gamma arguments are positive, so $p_\ell>0$. Define the positive operator on $2$-forms
$$
P_{1-\sigma}^{(2)}:=\text{Hodge transport of }P_{1-\sigma}^{S^2_R},
\qquad
P_{1-\sigma}^{(2)}\text{ has eigenvalue }p_\ell(1-\sigma,R)
\text{ on the degree-}\ell\text{ 2-form eigenspace},
\tag{4.2}
$$
and the action
$$
\boxed{\
S_\sigma^{\rm BGW}[F]
 :=\frac12\bigl\langle F,\bigl(P_{1-\sigma}^{(2)}\bigr)^{-1}F\bigr\rangle_{L^2}.
\ }
\tag{4.3}
$$
By (4.1), $P_{1-\sigma}$ is invertible for $0<\sigma<1$. Thus the multiplier
$$
m_\ell^{\rm BGW}
 :=R^{2(1-\sigma)}
   \frac{\Gamma(\ell+\sigma)}{\Gamma(\ell+2-\sigma)},
 \qquad \ell\ge0,
\tag{4.4}
$$
is finite and positive at **all** $\ell$, including $\ell=0$. For large $\ell$, Stirling's formula gives
$\Gamma(\ell+\sigma)/\Gamma(\ell+2-\sigma)\sim\ell^{2\sigma-2}$, so
$m_\ell^{\rm BGW}$ and the spectral multiplier $\lambda_\ell^{\sigma-1}$ have the same leading large-$\ell$ behavior $\ell^{2\sigma-2}R^{2(1-\sigma)}$; the BGW completion is therefore a lower-order modification of the spectral multiplier, fixed by conformal spectral data, that regularizes the zero mode.

The action (4.3) is well defined for every smooth closed $2$-form $F$, every flux sector $n$, and every $0<\sigma<1$.

### Theorem 4.1 (flux action, $\theta$-vacuum, and renewal at $\sigma=1$)

Let $0<\sigma<1$. For $F$ with flux $2\pi n$,

1. The flux action is
   $$
   \boxed{\
   S_\sigma^{\rm BGW}(n)
   =\frac12\,m_0^{\rm BGW}\,\|F_h\|^2
   =\frac{\pi n^2}{2}\,R^{-2\sigma}
     \frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}
   \ } .
   \tag{4.5}
   $$
2. The gauge-fixed fixed-flux ratio is
   $$
   \frac{Z_n^{\rm BGW}}{Z_0^{\rm BGW}}
   =\exp\!\left[
     -\frac{\pi n^2}{2}\,R^{-2\sigma}
       \frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}
   \right].
   \tag{4.6}
   $$
3. The $\theta$-vacuum
   $$
   Z_\sigma^{\rm BGW}(\theta)
   =Z_0^{\rm BGW}\sum_{n\in\mathbb Z}
     \exp\!\left[
       -\frac{\pi n^2}{2}\,R^{-2\sigma}
         \frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}
       +in\theta
     \right]
   \tag{4.7}
   $$
   converges absolutely for all $\theta\in\mathbb R$.
4. As $\sigma\uparrow1$,
   $\frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}\to1$, so $S_\sigma^{\rm BGW}(n)\to\pi n^2/(2R^2)$ and the flux weights tend continuously to the ordinary Maxwell weights (3.10). As $\sigma\downarrow0$, $\Gamma(\sigma)\sim1/\sigma\to+\infty$, so $S_\sigma^{\rm BGW}(n)\to+\infty$ for every $n\neq0$ and only $n=0$ survives.

**Proof.** By Lemma 1 with $m_0=m_0^{\rm BGW}$ and (4.4),
$S_\sigma^{\rm BGW}(F_h)=\frac12 m_0^{\rm BGW}\|F_h\|^2$; inserting (1.6) and
$m_0^{\rm BGW}=R^{2(1-\sigma)}\Gamma(\sigma)/\Gamma(2-\sigma)$ gives (4.5). Lemma 2 gives (4.6). The summand in (4.7) decays as
$\exp(-c_{\sigma,R}n^2)$ with $c_{\sigma,R}=\frac{\pi}{2}R^{-2\sigma}\Gamma(\sigma)/\Gamma(2-\sigma)>0$ because $0<\sigma<1$ makes $\Gamma(\sigma)>0$ and $\Gamma(2-\sigma)>0$; hence absolute convergence. The limits follow from the gamma values $\Gamma(1)=1$, $\Gamma(1)=1$ at $\sigma\to1$, and $\Gamma(\sigma)\sim1/\sigma$ as $\sigma\downarrow0$. ∎

**Remark 4.2 (why BGW is a natural completion).** The operator $P_s^{S^2}$ is the canonical conformally covariant fractional Laplacian on the round sphere in the archived sense; unlike the pure spectral power $L^{\sigma-1}$, its eigenvalue at $\ell=0$ is finite for every $0<\sigma<1$. Its inverse has the same order $2\sigma-2$ and the same leading symbol as $L^{\sigma-1}$ on nonzero modes, but replaces the singular value $0^{\sigma-1}$ at $\ell=0$ by the finite positive number
$R^{2(1-\sigma)}\Gamma(\sigma)/\Gamma(2-\sigma)$. The price is that the flux coupling is no longer the value $1$ of ordinary Maxwell except at $\sigma=1$; it is the exact function (4.5).

### 4.2 Exact determinant at $\sigma=\frac12$

At $\sigma=\frac12$, the BGW multiplier (4.4) on the unit sphere is
$$
m_\ell^{\rm BGW}\big|_{\sigma=1/2}
 =\frac{\Gamma(\ell+\frac12)}{\Gamma(\ell+\frac32)}
 =\frac{1}{\ell+\frac12},
\qquad \ell\ge0.
\tag{4.8}
$$
Thus $m^{\rm BGW}(L_2)=P_{1/2}^{-1}$ on $2$-forms, and, importantly, its zero-mode value is $m_0^{\rm BGW}=2$.

**Lemma 4.3.** On the unit sphere, the zeta function (2.8) of the multiplier $m_\ell^{\rm BGW}=(\ell+\frac12)^{-1}$, $\ell\ge1$, is
$$
\zeta_{m^{\rm BGW}}(w)
 =\sum_{\ell=1}^\infty(2\ell+1)\left(\ell+\frac12\right)^{w}
 =\zeta_{P_{1/2},\mathrm{primed}}(-w).
\tag{4.9}
$$
It is holomorphic at $w=0$, with
$$
\zeta_{m^{\rm BGW}}'(0)
 =-\zeta_{P_{1/2},\mathrm{primed}}'(0),
\qquad
\det{}'_\zeta m^{\rm BGW}(L_2)
 =\bigl(\det{}'_\zeta P_{1/2}^{S^2}\bigr)^{-1}.
\tag{4.10}
$$
Consequently
$$
Z^{\rm BGW,osc}_{1/2}(1)
 =\bigl(\det{}'_\zeta P_{1/2}^{S^2}\bigr)^{1/2}
 =\left(2\det_\zeta P_{1/2}^{S^2}\right)^{1/2}
 =\frac{2^{13/24}e^{1/24}}{A_G^{1/2}}
 =1.340099883289\ldots .
\tag{4.11}
$$

**Proof.** Since $m_\ell^{-w}=(\ell+\frac12)^w$, the sum in (4.9) is precisely
$\sum_{\ell\ge1}(2\ell+1)(\ell+\frac12)^{-(-w)}
 =\zeta_{P_{1/2},\mathrm{primed}}(-w)$ by the archived spectrum (1.15) and (1.17). The zeta function $\zeta_P(w)=2(2^{w-1}-1)\zeta(w-1)$ has its only pole at $w=2$ in the relevant strip and is holomorphic at $w=0$; the same is true of $\zeta_{P,\mathrm{primed}}$ after subtracting the entire function $2^w$. Therefore $\zeta_m$ is holomorphic at $w=0$ and (4.10) follows from differentiating $\zeta_{P,\mathrm{primed}}(-w)$ and using $\det'=\exp(-\zeta')$. Inserting (1.17) and (1.16) gives the value; $2\det P=2^{13/12}e^{1/12}/A_G$, whose square root is (4.11). ∎

**Theorem 4.4 (general radius).** For every $R>0$,
$$
Z^{\rm BGW,osc}_{1/2}(R)
 =R^{11/24}\,Z^{\rm BGW,osc}_{1/2}(1)
 =R^{11/24}\,\frac{2^{13/24}e^{1/24}}{A_G^{1/2}},
\qquad
S^{\rm BGW}_{1/2}(n)=\frac{\pi n^2}{R}.
\tag{4.12}
$$
The full fixed-flux $\theta$-vacuum at $\sigma=\frac12$ is, up to an overall metric- and $n$-independent constant,
$$
Z_{1/2}^{\rm BGW}(R,\theta)
 =C\,R^{11/24}\sum_{n\in\mathbb Z}
   e^{-\pi n^2/R+in\theta}.
\tag{4.13}
$$

**Proof.** Under $g\mapsto R^2g_1$, the unit-sphere operator $P_{1/2}$ has eigenvalues multiplied by $R^{-1}$, so $P_{1/2,R}=R^{-1}P_{1/2,1}$ on every mode, including the primed (\ell\ge1) sector. By (C4) with $a=R^{-1}$ and $\zeta_{P,\mathrm{primed}}(0)=-\frac{11}{12}$ from (1.17),
$$
\det{}'_\zeta P_{1/2,R}
 =R^{11/12}\det{}'_\zeta P_{1/2,1}.
$$
Taking the square root gives (4.12); the flux action at $\sigma=\frac12$ is
$\frac{\pi n^2}{2}R^{-1}\frac{\Gamma(1/2)}{\Gamma(3/2)}
 =\frac{\pi n^2}{2}R^{-1}\cdot2=\pi n^2/R$, giving (4.13). ∎

---

## 5. Constant-Weyl laws, comparison, and stress-tensor traces

### Theorem 5.1 (constant-Weyl scaling on $S^2$)

Let $g\mapsto cg$ with $c>0$ (equivalently $R\mapsto\sqrt c R$).

1. **Flux action.** For every completion with spectral multiplier satisfying $m_\ell(cg)=c^{-(\sigma-1)}m_\ell(g)$ (both the spectral exact-mode multiplier and the BGW inverse multiplier), the fixed-flux action scales as
   $$
   S_\sigma[F;cg]=c^{-\sigma}S_\sigma[F;g]
   \quad(F\text{ fixed as a differential form}),
   \tag{5.1}
   $$
   because $\|F\|^2_{L^2(cg)}=c^{-1}\|F\|^2_g$ and the multiplier scales by $c^{1-\sigma}$.
2. **Spectral completion.** The nonzero-mode partition satisfies
   $$
   Z^{\rm spec,osc}_\sigma(cg)
     =c^{(1-\sigma)/3}Z^{\rm spec,osc}_\sigma(g)
     =\left(\frac{\operatorname{Area}(cg)}{\operatorname{Area}(g)}\right)^{(1-\sigma)/3}
      Z^{\rm spec,osc}_\sigma(g),
   \tag{5.2}
   $$
   equivalently $Z^{\rm spec,osc}_\sigma(R)\propto R^{2(1-\sigma)/3}$.
3. **BGW completion at $\sigma=\frac12$.** The nonzero-mode partition satisfies
   $$
   Z^{\rm BGW,osc}_{1/2}(cg)
     =c^{11/48}Z^{\rm BGW,osc}_{1/2}(g),
   \qquad
   Z^{\rm BGW,osc}_{1/2}(R)\propto R^{11/24}.
   \tag{5.3}
   $$
4. **Comparison with the archived flat torus.** The spectral exponent on $S^2$ is $(1-\sigma)/3=-\frac{1-\sigma}{2}\zeta_L(0)$; explicitly
   $$
   Z^{\rm spec,osc}_\sigma(cg)
     =c^{-\frac{1-\sigma}{2}\zeta_L(0)}Z,
   \qquad \zeta_L(0)=-\frac23,
   \tag{5.4}
   $$
   whereas on a flat torus $\zeta_L(0)=-1$ gives the archived exponent $(1-\sigma)/2$. The difference is the Euler-characteristic heat-kernel constant $\zeta_L(0)=\chi(S^2)/6-1=-\frac23$ versus $\zeta_L(0)=\chi(T^2)/6-1=-1$.

**Proof.** For (5.1), $L_{2,cg}=c^{-1}L_{2,g}$ implies $\lambda_\ell(cg)=c^{-1}\lambda_\ell(g)$, hence $\lambda_\ell(cg)^{\sigma-1}=c^{-( \sigma-1)}\lambda_\ell(g)^{\sigma-1}$ and
$P_{1-\sigma}(cg)^{-1}$ scales by $c^{1-\sigma}$; the inner product scales by $c^{-1}$, yielding $c^{-\sigma}$. For (5.2), use
$Z=(\det'L_{g})^{(1-\sigma)/2}$ and $\det'L_{cg}=c^{-\zeta_L(0)}\det'L_g=c^{2/3}\det'L_g$ by (1.9) and $\zeta_L(0)=-\frac23$; raising to $(1-\sigma)/2$ gives $c^{(1-\sigma)/3}$. For (5.3), use $Z_{1/2}^{\rm BGW}=(\det'P_{1/2})^{\frac12}$ and
eigenvalues of $P_{1/2}$ are multiplied by $c^{-1/2}$ under $g\mapsto cg$, so by (1.9) with $a=c^{-1/2}$,
$\det'P_{1/2,cg}=c^{-\frac12\zeta_{P,\mathrm{primed}}(0)}\det'P_{1/2,g}
 =c^{11/24}\det'P_{1/2,g}$, since $\zeta_{P,\mathrm{primed}}(0)=-\frac{11}{12}$; taking the square root gives $c^{11/48}$. Equation (5.4) follows by combining (5.2) with $c^{-\zeta_L(0)}$ scaling of the determinant; the torus comparison is the archived flat-torus theorem. ∎

### Corollary 5.2 (flux stress-tensor trace and sharpness)

Let $F$ have flux $2\pi n$ and let $S_\sigma$ be a completion obeying (5.1). By (1.10),
$$
\int_{S^2_R}T^\mu{}_\mu\,\mathrm{dvol}_{g_R}
 =2\sigma\,S_\sigma[F;g_R].
\tag{5.5}
$$
In particular, on the pure flux configuration $F=F_h$:

- for ordinary Maxwell ($\sigma=1$),
  $$
  \int_{S^2_R}T^\mu{}_\mu\,\mathrm{dvol}_{g_R}
   =2\cdot\frac{\pi n^2}{2R^2}=\frac{\pi n^2}{R^2},
  \tag{5.6}
  $$
  which is the standard nonzero trace of the Maxwell stress tensor on a flux background and equals $2S_1$;
- for the spectral-power completion with $\sigma>1$, $S_\sigma(F_h)=0$, so the flux contribution to the integrated trace vanishes;
- for $0<\sigma<1$, the spectral-power flux action is not finite (Theorem 3.2), so its flux trace is not defined without a regulator;
- for the BGW completion,
  $$
  \int_{S^2_R}T^\mu{}_\mu\,\mathrm{dvol}_{g_R}\Big|_{\rm flux}
   =\sigma\pi n^2R^{-2\sigma}\frac{\Gamma(\sigma)}{\Gamma(2-\sigma)}.
  \tag{5.7}
  $$
  At $\sigma=\frac12$, this is $\pi n^2/R$, which equals $2S_{1/2}^{\rm BGW}$ as required; at $R=1$ it is $\pi n^2$, exactly one half of the ordinary Maxwell value $\pi n^2$, while for general $R$ the two traces scale differently ($R^{-1}$ versus $R^{-2}$).

Thus a nonzero and finite flux-dependent integrated stress-tensor trace exists for the pure spectral-power completion only at $\sigma=1$; the BGW completion extends it to all $0<\sigma<1$ with the explicit coefficient (5.7).

**Proof.** Use (1.10) with $g\mapsto e^\varepsilon g$ and (5.1): the derivative is $-\sigma S_\sigma$, so
$-\frac12\int T^\mu{}_\mu=-\sigma S_\sigma$; hence (5.5). Insert $S_\sigma(F_h)$ from (4.5) for BGW and $\pi n^2/(2R^2)$ at $\sigma=1$. ∎

### 5.3 Sharp comparison invariant at $\sigma=\frac12$

At $R=1$ the two completions give
$$
Z^{\rm spec,osc}_{1/2}(1)
 =\exp\!\left(-\frac14\zeta_L'(0)\right)
 =1.336990434575539\ldots,
\tag{5.8}
$$
$$
Z^{\rm BGW,osc}_{1/2}(1)
 =\left(2\det_\zeta P_{1/2}^{S^2}\right)^{1/2}
 =1.340099883289399\ldots,
\tag{5.9}
$$
with ratio
$$
\boxed{\
\frac{Z^{\rm BGW,osc}_{1/2}(1)}{Z^{\rm spec,osc}_{1/2}(1)}
 =\sqrt{\frac{2\det_\zeta P_{1/2}^{S^2}}{\det'_\zeta B}}
 =1.002325707524487\ldots>1,
\ }
\tag{5.10}
$$
where $\det'_\zeta B=\exp(-\frac12\zeta_L'(0))=1.787543422146490\ldots$. Their constant-Weyl exponents also differ: $(1-\sigma)/3=\frac16$ at $\sigma=\frac12$ for the spectral completion versus $\frac{11}{48}$ for BGW. Hence no constant rescaling can identify the two completions, and the difference is a genuine finite, explicitly computable invariant.

---

## 6. What is proved here, what is imported, and what is not claimed

**New results proved in this report.**

1. General spectral-multiplier Hodge reduction on $S^2$ (Lemma 1), including the exact splitting of the flux mode from the exact fluctuations and the factor $\lambda_\ell m_\ell$ on coexact modes.
2. Zeta-regularized Abelian BRST determinant count $Z_m^{\rm osc}=\det'_\zeta m(L_2)^{-1/2}$ on $S^2$ (Lemma 2), with zero topological $1$-form sector and fixed harmonic flux mode.
3. Spectral-power completion: exact nonzero-mode determinant $Z^{\rm spec,osc}_\sigma=( \det' L_{g_R})^{(1-\sigma)/2}$ (Lemma 3.1), exact cutoff action (3.8), and the sharp flux trichotomy (Theorem 3.2): no finite nonzero flux for $0<\sigma<1$, finite Maxwell weights at $\sigma=1$, complete flux degeneracy and diverging sector sum at $\sigma>1$.
4. BGW curved-space completion: positivity on all flux sectors for $0<\sigma<1$, exact flux action (4.5), absolutely convergent $\theta$-vacuum (4.7), continuity to ordinary Maxwell at $\sigma=1$, suppression at $\sigma=0$, and exact value $Z^{\rm BGW,osc}_{1/2}(1)=2^{13/24}e^{1/24}/A_G^{1/2}$ with $R^{11/24}$ law.
5. Exact constant-Weyl laws on $S^2$ for both completions, the Euler-characteristic origin of the different torus exponent, the determinant ratio (5.10), and the flux stress-tensor trace formulas (5.5)–(5.7).
6. Exact comparison invariant (5.10).

**Imported / archived (not new).**

- Fractional Maxwell action and flat-torus BRST reduction (`swarm_smy45encj_m7`, `swarm_smy50crzj_m4`).
- Scalar and $P_{1/2}$ spectral zeta functions and determinants on $S^2$ (`swarm_smy50crzj_m2`, Lemma 5.1 and Theorems 1–2), including the exact values of $\zeta_L(0)$, $\zeta_L'(0)$, $\det'_\zeta L_{S^2}$, $\det'_\zeta B$, $\det_\zeta P_{1/2}^{S^2}$.
- BGW conformal fractional Laplacian $P_s^{S^2}$ spectrum and its $s=\frac12$ determinant (`swarm_smy45encj_m5`, `swarm_smy50crzj_m2`).
- The heat-kernel constant $\zeta_L(0)=\chi/6-1$ on closed surfaces, used as a cross-check for $S^2$ and for the torus comparison (`swarm_smy45encj_m4`; standard spectral geometry).
- Standard Hodge theory, Dirac quantization, zeta determinant calculus, Abelian BRST gauge fixing, and Hilbert stress-tensor variation (references in `sources.md`).

**Not claimed.**

- No claim of literature priority; all exact constants are stated as consequences of the listed classical/archived inputs and the proofs here.
- No claim about nonconstant conformal factors (only constant Weyl scaling / round spheres $S^2_R$ is treated).
- No claim about interacting fractional gauge theory, non-Abelian fractional gauge fields, charged matter, or any Lorentzian/unitarity statement beyond the Euclidean fixed-flux partition functions defined here.
- No claim that the BGW completion is unique: it is one explicit, canonically defined completion that removes the zero-mode obstruction; the spectral-power completion and the BGW completion have genuinely different finite invariants (5.10), so the choice is physical input, not a convention.
- No claim about noninteger or integer orders beyond the spectral trichotomy; in particular the local stress-tensor no-go of the archived flat-torus report for noninteger $\sigma$ is not re-proved or extended here.

---

## 7. Deterministic verification

`verify.py` uses only `mpmath` (fixed precision) and `sympy` with fixed finite loops and subdivisions. It performs checks of:

1. flux quantization, harmonic component, norm, and Maxwell flux action for several $n,R$;
2. Hodge eigenvalues/multiplicities and the harmonic zero mode;
3. the algebraic per-mode BRST cancellation $\lambda\cdot\lambda^{-1/2}(\lambda m)^{-1/2}=m^{-1/2}$;
4. the spectral zeta formula $\zeta_L(0)=-\frac23$, the convergent series for $\zeta_L'(0)$, $\det'_\zeta L_{S^2}$, $\det'_\zeta B$, and all quoted numerical constants;
5. the spectral cutoff action and the limits of $\exp(-\Delta S)$ for $0<\sigma<1$, $\sigma=1$, $\sigma>1$;
6. the BGW multiplier positivity, its asymptotic ratio to $\lambda_\ell^{\sigma-1}$, the flux action formula and $\theta$-sum convergence;
7. the identity $\zeta_{m^{\rm BGW}}(w)=\zeta_{P,\mathrm{primed}}(-w)$ at $\sigma=\frac12$, the exact values of $Z^{\rm spec,osc}_{1/2}(1)$, $Z^{\rm BGW,osc}_{1/2}(1)$, their ratio (5.10), and the $R$-scaling laws;
8. the constant-Weyl exponents and the flux stress-tensor traces.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
