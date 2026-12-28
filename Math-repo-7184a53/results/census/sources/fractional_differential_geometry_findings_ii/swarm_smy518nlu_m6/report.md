# Second heat-trace coefficient of the spectral fractional Laplacian on closed surfaces

**Member:** m6 (swarm `smy518nlu`)  
**Direction:** d8 (Part VIII, snowflake geometry)  
**Repository archive:** `results/fractional_differential_geometry_findings.tex`, Part VIII

## 1. Result

Let $(M,g)$ be a closed, connected, oriented Riemannian surface (dimension $n=2$), let
$\Delta_g=-\operatorname{div}_g\nabla_g\ge 0$ be its nonnegative Laplace--Beltrami operator, and for $0<s<1$ let $\Delta_g^s$ be the spectral fractional power:
if $\Delta_g\varphi_j=\lambda_j\varphi_j$, $\lambda_0=0<\lambda_1\le\dots$, then
$\Delta_g^s\varphi_j=\lambda_j^s\varphi_j$ with $\lambda_0^s:=0$. Write
$|M|=\operatorname{Vol}_g(M)$ and let $R_g$ be the scalar curvature.

### Theorem 1 (two-term fractional heat trace on a closed surface)

For every $0<s<1$, as $t\downarrow0$,

$$
\operatorname{Tr}\!\left(e^{-t\Delta_g^s}\right)
=
\frac{|M|}{4\pi}\,\Gamma\!\left(1+\frac1s\right)t^{-1/s}
+\frac{1}{24\pi}\int_M R_g\,d\operatorname{Vol}_g
+O_{M,s}\!\left(t^{1/2}\right).
\tag{1.1}
$$

In particular, on the unit round sphere $(\mathbb S^2,g_{\mathrm{round}})$,
where $|M|=4\pi$ and $R_g=2$,

$$
\operatorname{Tr}\!\left(e^{-t\Delta_{\mathbb S^2}^s}\right)
=
\Gamma\!\left(1+\frac1s\right)t^{-1/s}
+\frac13
+O_{s}\!\left(t^{1/2}\right).
\tag{1.2}
$$

The leading coefficient in (1.1)--(1.2) is the one already obtained in the archive (Part VIII, Theorem~4.2 and equation~(5.5)); it is recalled here only for completeness and is not claimed as new. The new content is the exact second coefficient
$\frac{1}{24\pi}\int_M R_g$, in particular the value $\frac13$ on $\mathbb S^2$, together with the two-term expansion and its remainder estimate.

**Remarks.**

1. The second coefficient is independent of $s$. The fractional order enters the leading singular term through $\Gamma(1+1/s)$ and the time scale only.
2. On a flat torus $R_g\equiv0$, so (1.1) gives a vanishing constant term. This is consistent with the exact Poisson-summation expansion on flat tori, where the next term for $0<s<1$ is of order $t$ rather than $t^0$; see the discussion in Section~4.
3. The theorem computes the second heat-trace coefficient of the **spectral** fractional Laplacian. It does not compute the lower-order pseudodifferential symbol of the curved Slobodeckij operator $L_{g,s}-\Delta_g^s$ and does not treat $s\ge1$.

---

## 2. Classical inputs used

The proof uses only the following explicitly listed classical facts; they are separated again in `sources.md`.

- **(C1) Classical heat-trace expansion on a closed surface.** For a closed oriented Riemannian surface $(M,g)$ with $\Delta_g=-\operatorname{div}_g\nabla_g\ge0$,
  $$
  H_M(u):=\operatorname{Tr}(e^{-u\Delta_g})
  =\frac{|M|}{4\pi}\,u^{-1}
  +\frac{1}{24\pi}\int_M R_g\,d\operatorname{Vol}_g
  +O(u)\qquad(u\downarrow0).
  \tag{2.1}
  $$
  This is the Minakshisundaram--Pleijel / Seeley--DeWitt expansion: in dimension $2$ the local heat kernel has
  $p_u(x,x)=(4\pi u)^{-1}(1+\frac16 R_g(x)u+O(u^2))$ uniformly on compact $M$.
- **(C2) Spectral trace and Tonelli.** For a nonnegative self-adjoint operator with discrete spectrum $\lambda_j\to\infty$, $\operatorname{Tr}(e^{-uA})=\sum_je^{-u\lambda_j}$, and traces of nonnegative functions commute with integration over a positive measure.
- **(C3) Subordination of $\lambda^s$, $0<s<1$.** The function $\lambda\mapsto\lambda^s$ is a Bernstein function, and for each $t>0$ there is a Borel probability measure $\mu_{s,t}$ on $(0,\infty)$ such that
  $$
  e^{-t\lambda^s}=\int_0^\infty e^{-u\lambda}\,d\mu_{s,t}(u)\qquad(\lambda\ge0).
  \tag{2.2}
  $$
  (This is also the subordination fact recorded in the archive, Part VIII, Proposition~4.4.)
- **(C4) Elementary identities for positive random variables.** If $S>0$ has law $\mu_{s,1}$, then $t^{1/s}S$ has law $\mu_{s,t}$ and
  $$
  \mathbb E[S^{-1}]=\int_0^\infty \mathbb E[e^{-\lambda S}]\,d\lambda,
  \qquad
  \mathbb E[S^\alpha]=\frac{\alpha}{\Gamma(1-\alpha)}\int_0^\infty(1-e^{-\lambda S})\,\lambda^{-1-\alpha}\,d\lambda
  \quad(0<\alpha<1).
  $$
  Both follow from Fubini/Tonelli and the elementary identities $x^{-1}=\int_0^\infty e^{-\lambda x}d\lambda$ and $x^\alpha=\frac{\alpha}{\Gamma(1-\alpha)}\int_0^\infty(1-e^{-\lambda x})\lambda^{-1-\alpha}d\lambda$.

---

## 3. Proof of Theorem 1

### Step 1: Laplace-transform identities for the subordinator

Let $S$ have law $\mu_{s,1}$. By (2.2) at $t=1$,
$\mathbb E[e^{-\lambda S}]=e^{-\lambda^s}$ for $\lambda\ge0$. Uniqueness of the Laplace transform and scaling give
$$
\mathbb E[e^{-\lambda(t^{1/s}S)}]
=e^{-t\lambda^s},
\qquad\text{so}\qquad
\mu_{s,t}=\operatorname{Law}(t^{1/s}S).
\tag{3.1}
$$

First,
$$
\mathbb E[S^{-1}]
=\int_0^\infty\mathbb E[e^{-\lambda S}]\,d\lambda
=\int_0^\infty e^{-\lambda^s}\,d\lambda
=\frac1s\int_0^\infty v^{1/s-1}e^{-v}\,dv
=\frac1s\Gamma\!\left(\frac1s\right)
=\Gamma\!\left(1+\frac1s\right),
\tag{3.2}
$$
where we substituted $v=\lambda^s$. Consequently,
$$
\mathbb E[(t^{1/s}S)^{-1}]
=t^{-1/s}\Gamma\!\left(1+\frac1s\right).
\tag{3.3}
$$

Next fix $\alpha\in(0,s)$ (we will take $\alpha=s/2$). Using (C4) and
$\mathbb E[e^{-\lambda S}]=e^{-\lambda^s}$,
$$
\mathbb E[S^\alpha]
=\frac{\alpha}{\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-\lambda^s})\,\lambda^{-1-\alpha}\,d\lambda
=\frac{\alpha}{s\,\Gamma(1-\alpha)}
\int_0^\infty(1-e^{-v})\,v^{-\alpha/s-1}\,dv
<\infty,
\tag{3.4}
$$
because $0<\alpha/s<1$ makes the integral converge both at $0$ and at $\infty$. By Markov's inequality,
$$
\mathbb P(S>v)\le \mathbb E[S^\alpha]\,v^{-\alpha}\qquad(v>0).
\tag{3.5}
$$
In particular, for $\alpha=s/2$,
$$
\mathbb P(S>v)\le C_s\,v^{-s/2}\qquad(v>0).
\tag{3.6}
$$

### Step 2: Subordination of the fractional heat trace

Since $e^{-t\Delta_g^s}=\int_0^\infty e^{-u\Delta_g}\,d\mu_{s,t}(u)$ by the spectral theorem and (2.2), taking the trace and using Tonelli gives
$$
F_s(t):=\operatorname{Tr}\!\left(e^{-t\Delta_g^s}\right)
=\sum_{j\ge0}e^{-t\lambda_j^s}
=\int_0^\infty H_M(u)\,d\mu_{s,t}(u)
=\mathbb E\!\left[H_M(t^{1/s}S)\right].
\tag{3.7}
$$
Write
$$
a_0:=\frac{|M|}{4\pi},\qquad
a_1:=\frac{1}{24\pi}\int_M R_g\,d\operatorname{Vol}_g,
\qquad
R(u):=H_M(u)-\frac{a_0}{u}-a_1.
\tag{3.8}
$$
By (2.1), there is $C=C(M)<\infty$ such that
$$
|R(u)|\le C u\quad(0<u\le1),
\qquad
|R(u)|\le C\quad(u\ge1).
\tag{3.9}
$$
Indeed, the first bound is (2.1) for small $u$ and boundedness of $R$ on a compact interval $[u_0,1]$; the second follows from
$H_M(u)=1+\sum_{j\ge1}e^{-u\lambda_j}\le H_M(1)$ for $u\ge1$ (the zero eigenvalue contributes $1$), $a_0/u\le a_0$, and $a_1$ constant.

By (3.3), (3.7), and (3.8),
$$
F_s(t)
=a_0\,\mathbb E\!\left[(t^{1/s}S)^{-1}\right]+a_1
+\mathbb E\!\left[R(t^{1/s}S)\right]
=a_0\,\Gamma\!\left(1+\frac1s\right)t^{-1/s}+a_1+I_t,
\tag{3.10}
$$
where
$$
I_t:=\mathbb E\!\left[R(t^{1/s}S)\right].
\tag{3.11}
$$
It remains to show $I_t=O(t^{1/2})$ as $t\downarrow0$.

### Step 3: Remainder estimate

Set $V:=t^{-1/s}$ and split according to $S\le V$ and $S>V$. On $\{S\le V\}$, we have $t^{1/s}S\le1$, hence by (3.9) and (3.6),
$$
\begin{aligned}
\mathbb E\!\left[|R(t^{1/s}S)|\,;\,S\le V\right]
&\le C\,t^{1/s}\,\mathbb E[S\,;\,S\le V]\\
&\le C\,t^{1/s}\int_0^V\mathbb P(S>v)\,dv
\le C'\,t^{1/s}\left(1+V^{1-s/2}\right).
\end{aligned}
\tag{3.12}
$$
Here we used the identity
$\mathbb E[S\,;\,S\le V]=\int_0^V\mathbb P(S>v)\,dv-V\mathbb P(S>V)\le\int_0^V\mathbb P(S>v)\,dv$
and $\mathbb P(S>v)\le\min(1,C_s v^{-s/2})$ for $v>0$. Since $V=t^{-1/s}$,
$$
t^{1/s}\left(1+V^{1-s/2}\right)
=t^{1/s}+t^{1/s-(1-s/2)/s}
=t^{1/s}+t^{1/2}
=O(t^{1/2}).
\tag{3.13}
$$
On $\{S>V\}$, we have $t^{1/s}S>1$, so by (3.9) and (3.6),
$$
\mathbb E\!\left[|R(t^{1/s}S)|\,;\,S>V\right]
\le C\,\mathbb P(S>V)
\le C\,C_s V^{-s/2}
=C\,C_s\,t^{1/2}.
\tag{3.14}
$$
Combining (3.12)--(3.14) gives $I_t=O_{M,s}(t^{1/2})$. Substituting into (3.10) proves (1.1).

### Step 4: The round sphere

For the unit round $\mathbb S^2$, $|M|=4\pi$ and the scalar curvature is $R_g=2$, while $\int_{\mathbb S^2}d\operatorname{Vol}_g=4\pi$. Hence
$$
a_0=\frac{4\pi}{4\pi}=1,\qquad
a_1=\frac{1}{24\pi}\cdot 2\cdot 4\pi=\frac13,
\tag{3.15}
$$
which gives (1.2). $\square$

---

## 4. Relation to the archived volume and scope

- **Archived input.** Part VIII, Theorem~4.2 proves the leading term
  $\operatorname{Tr}(e^{-t\Delta_g^s})\sim C_H(M,s)t^{-n/(2s)}$ by the Weyl law and Karamata's Tauberian theorem. The special formula (5.5) on $\mathbb S^1$ and the flat-torus leading Riemann sum (5.3) are also archived. Setting $n=2$ and $M=\mathbb S^2$ in the archived coefficient gives
  $C_H=\Gamma(1+1/s)$, which agrees with the first term of (1.2).
- **What is new.** Part VIII's open point~1 explicitly states that heat-trace coefficients beyond the leading term were not computed. Theorem~1 computes the next coefficient on every closed surface, with its exact curvature dependence, and gives a remainder of explicit order $O(t^{1/2})$.
- **What is not claimed.** We do not compute the full lower-order pseudodifferential symbol of the curved Slobodeckij operator, nor the renormalized heat coefficients of $L_{g,s}$, nor the third coefficient in general; we do not discuss $s\ge1$, manifolds with boundary, or noncompact spaces. No literature priority is claimed.

Numerically (see `verify.py` and `verify_output.txt`), the remainder in (1.2) in fact appears to be of order $t$ for the tested values of $s$; only the proved bound $O(t^{1/2})$ is asserted in Theorem~1.

---

## 5. Verification

The deterministic script `verify.py` performs the following corroborating checks (none is used as a proof):

1. Numerical quadrature confirms $\int_0^\infty e^{-\lambda^s}d\lambda=\Gamma(1+1/s)$ for several $s\in(0,1)$, and the explicit $s=1/2$ stable density gives $\mathbb E[S^{-1}]=2=\Gamma(3)$.
2. Direct summation of the exact $\mathbb S^2$ spectrum gives
   $H_{\mathbb S^2}(u)=\sum_{l\ge0}(2l+1)e^{-u l(l+1)}$ and confirms
   $H_{\mathbb S^2}(u)-u^{-1}\to\frac13$.
3. Direct summation of $F_s(t)=\sum_{l\ge0}(2l+1)e^{-t[l(l+1)]^s}$ confirms the two-term formula (1.2) and the bound $|F_s(t)-\Gamma(1+1/s)t^{-1/s}-\frac13|=O(t^{1/2})$ for several $s$ and $t$; it also records the stronger empirical $O(t)$ behavior.
4. Symbolic/numerical evaluation confirms the curvature coefficient
   $\frac1{24\pi}\int_{\mathbb S^2}2\,d\operatorname{Vol}=\frac13$ and the archived leading coefficient identity on $\mathbb S^2$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
