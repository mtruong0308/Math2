# Endpoint theory of the two-dimensional Riesz fractional Laplacian of \(\log|\xi|\): the critical weak-\(L^p\) boundary and the \(\beta=1\) finite part

**Status.** The Riemann Hypothesis is neither assumed nor proved. Every statement below is unconditional. This report is a follow-up to the accepted report `smy578f5e/m1` (the two-dimensional Riesz fractional Laplacian of \(\log|\xi|\) in the complex \(s\)-plane) and settles the two endpoint questions left open in its scope section: the exact \(L^p\) behaviour at the critical line \(\beta p=2\), and a renormalized pointwise finite-part representation at \(\beta=1\).

## 0. Classical input, archived input, and new results

**Classical input.** The completed zeta function
\[
 \xi(s)=\frac12 s(s-1)\pi^{-s/2}\Gamma\!\left(\frac{s}{2}\right)\zeta(s)
\]
is entire of order one, satisfies \(\xi(1-s)=\xi(s)\), \(\xi(0)=\xi(1)=\frac12\), and its zeros are the nontrivial zeros of \(\zeta\), none real, all in \(0<\Re s<1\). We use Jensen's formula for entire functions, the classical Riemann--von Mangoldt formula
\[
 N(T):=\#\{\rho\in\mathcal Z:0<\Im\rho\le T\}
 =\frac{T}{2\pi}\left(\log\frac{T}{2\pi}-1\right)+O(\log T),
 \qquad T\ge2,
 \tag{0.1}
\]
with zeros counted with multiplicity, and the standard definition of the Lorentz spaces \(L^{p,q}(\mathbb R^2)\). No sharper form of (0.1) than the \(O(\log T)\) error is needed.

**Archived input (not re-proved here).** From `smy578f5e/m1` we use:
- the normalizations and constants
 \[
  D_R^\beta=(-\Delta)^{\beta/2},\qquad
  C_{2,\beta}=\frac{\beta\,2^{\beta-1}\Gamma(1+\beta/2)}
  {\pi\,\Gamma(1-\beta/2)},\qquad
  A_\beta=\frac{2^{\beta-1}\Gamma(\beta/2)}
  {\Gamma(1-\beta/2)},
 \]
 with \(A_\beta=(2\pi/\beta^2)C_{2,\beta}\); in particular \(A_1=1\) and \(C_{2,1}=1/(2\pi)\);
- Lemma 2.1 there: \(D_R^\beta\log|s-a|=-A_\beta|s-a|^{-\beta}\) for \(0<\beta<2\), both pointwise off \(a\) and in \(\mathcal D'(\mathbb R^2)\);
- Lemma 2.2 there: the local factorization at a zero of multiplicity \(m\),
 \(\log|\xi(s)|=m\log|s-\rho|+G_\rho(s)\) with \(G_\rho\) smooth near \(\rho\), and the paired Hadamard product;
- Theorem 1.1 there: the distributional zero-sum identity for \(0<\beta<2\);
- Theorem 1.3 there: divergence of the ball-cutoff Marchaud integral at \(\beta=1\), which we refine to an exact two-term asymptotic and finite part;
- Theorem 1.4 there: the local expansion \(D_R^\beta(\chi\log|\xi|)=-mA_\beta|s-\rho|^{-\beta}+C^\infty\) near a zero when \(\chi\equiv1\) near \(\rho\), and the local \(L^p\) threshold \(D_R^\beta(\chi\log|\xi|)\in L^p_{\rm loc}\iff\beta p<2\).

**New results proved here.**
1. **Theorem 1.1 (critical endpoint and global \(L^p\) trichotomy).** For every \(0<\beta<2\), \(1<p<\infty\), and \(C_c^\infty\) cutoff \(\chi\) equal to \(1\) near all zeros in its support, the representing function \(g_\chi\) of \(D_R^\beta(\chi\log|\xi|)\) satisfies:
   - \(\beta p<2\Rightarrow g_\chi\in L^p(\mathbb R^2)\);
   - \(\beta p>2\) and \(S_\chi\neq\varnothing\Rightarrow g_\chi\notin L^{p,\infty}(\mathbb R^2)\);
   - at \(\beta p=2\): \(g_\chi\in L^{p,\infty}(\mathbb R^2)\setminus\bigcup_{0<q<\infty}L^{p,q}(\mathbb R^2)\) whenever the support contains a zero, with the **exact weak-\(L^p\) tail**
     \[
     \lim_{\lambda\to\infty}\lambda^p
     \bigl|\{s\in\mathbb R^2:|g_\chi(s)|>\lambda\}\bigr|
     =\pi A_\beta^p\sum_{\rho\in\mathcal Z\cap\operatorname{supp}\chi}m_\rho^p,
     \tag{1.1}
     \]
     and the **exact truncated \(L^p\) divergence**
     \[
     \int_{\mathbb R^2\setminus\bigcup_\rho B(\rho,\varepsilon)}
     |g_\chi(s)|^p\,d^2s
     =2\pi A_\beta^p\left(\sum_\rho m_\rho^p\right)\log\frac1\varepsilon
      +C_\chi+O(\varepsilon^\beta).
     \tag{1.2}
     \]
2. **Theorem 1.2 (\(\beta=1\) Hadamard finite part).** For every \(s_0\notin\mathcal Z\), the symmetrically truncated Marchaud integral
 \(I_R(s_0)=\frac1{2\pi}\operatorname{p.v.}\int_{|y-s_0|<R}\frac{F(s_0)-F(y)}{|s_0-y|^3}\,d^2y\)
 satisfies the exact zero-sum identity and the asymptotic expansion
 \[
  I_R(s_0)=-\frac{(\log R)^2}{2\pi}
  +\frac{\log(2\pi)+2}{\pi}\log R+C_{\rm FP}(s_0)
  +O\!\left(\frac{(\log R)^2}{R}\right),
 \tag{1.3}
 \]
 with an explicit absolutely convergent finite-part constant (1.16), and equivalently a renormalized zero sum with exact finite part (1.18)--(1.19).

Both theorems concern the two endpoints of the same operator \(D_R^\beta\) on \(\log|\xi|\) that were not resolved in `smy578f5e/m1`: the critical Lorentz boundary \(\beta p=2\) and the divergent boundary \(\beta=1\).

---

## 1. Main results

Let \(s=\sigma+it\in\mathbb C\) be identified with \((\sigma,t)\in\mathbb R^2\), let
\(\mathcal Z=\{\rho\in\mathbb C:\xi(\rho)=0\}\) be the multiset of zeros with multiplicity,
\(F(s)=\log|\xi(s)|\), and let \(B(a,r)\) denote the Euclidean disc.

### 1.1 The critical endpoint theorem

Let \(0<\beta<2\), \(1<p<\infty\). Let \(\chi\in C_c^\infty(\mathbb R^2)\) and assume
\[
 \chi\equiv1\quad\text{on a neighbourhood of every }\rho\in\mathcal Z\cap\operatorname{supp}\chi .
 \tag{1.4}
\]
Put \(S_\chi:=\mathcal Z\cap\operatorname{supp}\chi\) (a finite set), and let \(m_\rho\ge1\) be the multiplicity of \(\rho\).

**Theorem 1.1 (global \(L^p\) endpoint classification).**
There is a unique (up to equality almost everywhere) \(g_\chi\in L^1(\mathbb R^2)\) representing \(D_R^\beta(\chi F)\) in the sense that
\[
 \int_{\mathbb R^2}(\chi F)\,D_R^\beta\varphi\,d^2s
 =\int_{\mathbb R^2}g_\chi\,\varphi\,d^2s
 \qquad\text{for all }\varphi\in C_c^\infty(\mathbb R^2),
 \tag{1.5}
\]
and \(g_\chi\) is locally \(C^\infty\) off \(S_\chi\). Moreover:

1. If \(\beta p<2\), then \(g_\chi\in L^p(\mathbb R^2)\).
2. If \(\beta p>2\) and \(S_\chi\neq\varnothing\), then \(g_\chi\notin L^{p,\infty}(\mathbb R^2)\), hence \(g_\chi\notin L^p(\mathbb R^2)\). If \(S_\chi=\varnothing\), then \(g_\chi\in C^\infty\) is bounded with decay, so \(g_\chi\in L^{p,\infty}(\mathbb R^2)\cap L^p(\mathbb R^2)\).
3. Let \(\beta p=2\) (equivalently \(p=2/\beta\)). Then \(g_\chi\in L^{p,\infty}(\mathbb R^2)\), and
   \[
   \lim_{\lambda\to\infty}\lambda^p
   \bigl|\{s\in\mathbb R^2:|g_\chi(s)|>\lambda\}\bigr|
   =\pi A_\beta^p\sum_{\rho\in S_\chi}m_\rho^p.
   \tag{1.6}
   \]
   In particular the weak-\(L^p\) quasinorm is
   \[
   \|g_\chi\|_{L^{p,\infty}}
   :=\sup_{\lambda>0}\lambda\,|\{|g_\chi|>\lambda\}|^{1/p}
   <\infty,
   \quad
   \lim_{\lambda\to\infty}\lambda\,|\{|g_\chi|>\lambda\}|^{1/p}
   =\pi^{1/p}A_\beta\Big(\sum_{\rho\in S_\chi}m_\rho^p\Big)^{1/p}.
   \tag{1.7}
   \]
   If \(S_\chi\neq\varnothing\), then for every \(0<q<\infty\),
   \[
   g_\chi\notin L^{p,q}(\mathbb R^2);
   \tag{1.8}
   \]
   in particular \(g_\chi\notin L^p(\mathbb R^2)\).
4. At \(\beta p=2\), choose \(\delta>0\) so small that the closed discs \(\overline{B(\rho,\delta)}\) for \(\rho\in S_\chi\) are pairwise disjoint and contained in the set where \(\chi\equiv1\). Then for every \(0<\varepsilon<\delta\),
   \[
   \int_{\mathbb R^2\setminus\bigcup_{\rho\in S_\chi}B(\rho,\varepsilon)}
   |g_\chi(s)|^p\,d^2s
   =2\pi A_\beta^p\left(\sum_{\rho\in S_\chi}m_\rho^p\right)
     \log\frac1\varepsilon
    +C_\chi+O(\varepsilon^\beta),
   \tag{1.9}
   \]
   with the explicit finite constant
   \[
   C_\chi=
   \int_{\mathbb R^2\setminus\bigcup_{\rho\in S_\chi}B(\rho,\delta)}
    |g_\chi|^p\,d^2s
   +\sum_{\rho\in S_\chi}\int_{B(\rho,\delta)}
    \Bigl(|g_\chi(s)|^p-(m_\rho A_\beta)^p|s-\rho|^{-\beta p}\Bigr)d^2s
   +2\pi A_\beta^p\Bigl(\sum_{\rho\in S_\chi}m_\rho^p\Bigr)\log\delta .
   \tag{1.10}
   \]
   (The value of \(C_\chi\) is independent of \(\delta\): comparing (1.9) for two admissible radii \(\delta,\delta'\) and letting \(\varepsilon\downarrow0\) forces their constants to coincide.)
   Consequently
   \[
   \left(\int_{\mathbb R^2\setminus\bigcup_\rho B(\rho,\varepsilon)}
   |g_\chi|^p\right)^{1/p}
   =\bigl(2\pi A_\beta^p\textstyle\sum_\rho m_\rho^p\bigr)^{1/p}
    \bigl(\log(1/\varepsilon)\bigr)^{1/p}(1+o(1))
   \quad(\varepsilon\downarrow0).
   \tag{1.11}
   \]

If \(S_\chi=\varnothing\), then \(\chi F\in C_c^\infty(\mathbb R^2)\), \(g_\chi\in C^\infty\), and the right sides of (1.6) and (1.9) (with empty sums) are \(0\) and \(\int|g_\chi|^p\), respectively; in that case \(g_\chi\in L^{p,q}\) for every \(q>0\).

### 1.2 The finite-part theorem at \(\beta=1\)

Let \(s_0\in\mathbb C\setminus\mathcal Z\). Put
\[
 n_{s_0}(r):=\#\{\rho\in\mathcal Z:|\rho-s_0|<r\},\qquad
 A_{s_0}(r):=\sum_{|\rho-s_0|<r}\log\frac r{|\rho-s_0|}
 =\int_0^r\frac{n_{s_0}(t)}{t}\,dt .
 \tag{1.12}
\]
The function \(A_{s_0}\) is continuous in \(r\), vanishes for \(0\le r<\operatorname{dist}(s_0,\mathcal Z)\), and equals the angular Jensen mean minus \(F(s_0)\).

For \(R>0\) define the ball-cutoff Marchaud integral at \(\beta=1\):
\[
 I_R(s_0):=C_{2,1}\lim_{\epsilon\downarrow0}
 \int_{\epsilon<|y-s_0|<R}
 \frac{F(s_0)-F(y)}{|s_0-y|^3}\,d^2y,
 \qquad C_{2,1}=\frac1{2\pi}.
 \tag{1.13}
\]
The limit in (1.13) exists for every \(R>0\) because \(s_0\) is not a zero.

**Theorem 1.2 (exact identity and Hadamard finite part at \(\beta=1\)).**
For every \(s_0\notin\mathcal Z\):

1. For every \(R>0\),
   \[
   I_R(s_0)=-\sum_{|\rho-s_0|<R}\frac{1}{|s_0-\rho|}
   +\frac{A_{s_0}(R)+n_{s_0}(R)}{R}.
   \tag{1.14}
   \]
2. As \(R\to\infty\),
   \[
   I_R(s_0)=-\frac{(\log R)^2}{2\pi}
   +\frac{\log(2\pi)+2}{\pi}\log R+C_{\rm FP}(s_0)
   +O_{s_0}\!\left(\frac{(\log R)^2}{R}\right),
   \tag{1.15}
   \]
   where the finite part is the absolutely convergent expression
   \[
   C_{\rm FP}(s_0):=
   -\int_0^1\frac{A_{s_0}(r)}{r^2}\,dr
   -\int_1^\infty\frac1{r^2}
    \left[A_{s_0}(r)-\frac r\pi\left(\log\frac r{2\pi}-2\right)\right]dr .
   \tag{1.16}
   \]
   The first integral is finite because \(A_{s_0}(r)=0\) for \(r<\operatorname{dist}(s_0,\mathcal Z)\); the second converges absolutely because
   \[
   A_{s_0}(r)=\frac r\pi\left(\log\frac r{2\pi}-2\right)
   +O_{s_0}\bigl((\log r)^2\bigr)\qquad(r\ge2).
   \tag{1.17}
   \]
3. Equivalently, the renormalized zero sum
   \[
   C_Z(s_0):=\lim_{R\to\infty}
   \left[
   \sum_{|\rho-s_0|<R}\frac1{|s_0-\rho|}
   -\frac{(\log R)^2}{2\pi}
   +\frac{\log(2\pi)}{\pi}\log R
   \right]
   \tag{1.18}
   \]
   exists with error \(O_{s_0}((\log R)^2/R)\), and
   \[
   C_{\rm FP}(s_0)=-C_Z(s_0)-\frac{2\log(2\pi)+3}{\pi}.
   \tag{1.19}
   \]

Formula (1.14) is an exact pointwise relation between the Marchaud integral and the zeros; (1.15)--(1.19) give a canonical renormalized value at the divergent boundary \(\beta=1\), fixing the constant that `smy578f5e/m1` explicitly left unfixed.

---

## 2. Preliminaries

### 2.1 The representing function for a cutoff

**Lemma 2.1 (global representation and local expansion).**
Let \(0<\beta<2\) and let \(\chi\in C_c^\infty(\mathbb R^2)\) satisfy (1.4). Then \(D_R^\beta(\chi F)\) is represented by a function \(g_\chi\in L^1(\mathbb R^2)\) as in (1.5). Near every \(\rho\in S_\chi\) of multiplicity \(m_\rho\),
\[
 g_\chi(s)=-m_\rho A_\beta\,|s-\rho|^{-\beta}+R_\rho(s),
 \qquad R_\rho\in C^\infty\quad\text{near }\rho .
 \tag{2.1}
\]
Moreover \(g_\chi\in C^\infty(\mathbb R^2\setminus S_\chi)\) and, outside a large disc containing \(\operatorname{supp}\chi\),
\[
 |g_\chi(s)|\le C_\chi'(1+|s|)^{-2-\beta}.
 \tag{2.2}
\]

**Proof.** Near \(\rho\in S_\chi\) we have \(\chi\equiv1\), and (2.1) is exactly the local expansion of `smy578f5e/m1`, Theorem 1.4 (formula (1.12) there). Away from the finite set \(S_\chi\), the product \(\chi F\) is \(C^\infty\), and \(D_R^\beta\) is pseudolocal (symbol \(|\eta|^\beta\) smooth away from \(\eta=0\)), so \(D_R^\beta(\chi F)\) is \(C^\infty\) there.

It remains to identify the distribution outside \(\operatorname{supp}\chi\). Let \(f:=\chi F\in L^1(\mathbb R^2)\), compactly supported. Fix an open neighbourhood \(V\) of \(\operatorname{supp}\chi\), and choose \(f_k\in C_c^\infty(V)\) with \(f_k\to f\) in \(L^1\). For \(x\) in any compact subset \(K\subset\mathbb R^2\setminus\overline V\), the Marchaud formula for the smooth functions \(f_k\) gives
\[
 D_R^\beta f_k(x)=-C_{2,\beta}\int_{\mathbb R^2}\frac{f_k(y)}{|x-y|^{2+\beta}}\,d^2y
 \longrightarrow -C_{2,\beta}\int_{\mathbb R^2}\frac{f(y)}{|x-y|^{2+\beta}}\,d^2y,
\]
the convergence being uniform on \(K\) (the kernel is bounded on \(K\times V\)). Since \(D_R^\beta f_k\to D_R^\beta f\) in \(\mathcal D'(\mathbb R^2)\), the distribution \(D_R^\beta f\) is represented on \(\mathbb R^2\setminus\overline V\) by the continuous function
\[
 g_{\rm out}(x):=-C_{2,\beta}\int_{\mathbb R^2}\frac{f(y)}{|x-y|^{2+\beta}}\,d^2y .
 \tag{2.3}
\]
This function is smooth off \(\operatorname{supp}\chi\) and satisfies \(|g_{\rm out}(x)|\le C\|f\|_1(1+|x|)^{-2-\beta}\) for large \(x\). Combining (2.1), the smoothness on \(\mathbb R^2\setminus S_\chi\), and (2.3) yields a global locally integrable function \(g_\chi\) representing \(D_R^\beta(\chi F)\). Integrability near \(\rho\) follows from \(\int_0^1 r^{-\beta}r\,dr<\infty\) for \(\beta<2\); away from \(S_\chi\) the function is locally bounded, and at infinity (2.2) holds. \(\square\)

### 2.2 Jensen's formula centered at \(s_0\)

**Lemma 2.2.** Let \(s_0\in\mathbb C\) with \(\xi(s_0)\neq0\). Then for every \(r>0\),
\[
 \frac1{2\pi}\int_0^{2\pi}
 \log\bigl|\xi(s_0+r e^{i\theta})\bigr|\,d\theta
 =F(s_0)+A_{s_0}(r),
 \tag{2.4}
\]
where \(A_{s_0}\) is defined in (1.12). Consequently, with
\[
 M_{s_0}(r):=\int_0^{2\pi}\log\bigl|\xi(s_0+r e^{i\theta})\bigr|\,d\theta
 =2\pi F(s_0)+2\pi A_{s_0}(r),
 \tag{2.5}
\]
one has, for every \(r>0\),
\[
 A_{s_0}(r)=\int_0^r\frac{n_{s_0}(t)}t\,dt .
 \tag{2.6}
\]

**Proof.** Apply Jensen's formula to the entire function \(z\mapsto\xi(s_0+z)/\xi(s_0)\), whose value at \(0\) is \(1\) and whose zeros are \(\rho-s_0\). This gives (2.4) (zeros on the circle contribute \(\log1=0\), so the formula holds for all \(r>0\) by continuity). Formula (2.6) follows from
\[
 \sum_{|\rho-s_0|<r}\log\frac r{|\rho-s_0|}
 =\sum_{|\rho-s_0|<r}\int_{|\rho-s_0|}^{r}\frac{dt}{t}
 =\int_0^r\frac{n_{s_0}(t)}{t}\,dt
\]
by Tonelli's theorem. \(\square\)

### 2.3 Zero count in discs

**Lemma 2.3.** For every fixed \(s_0\in\mathbb C\), as \(r\to\infty\),
\[
 n_{s_0}(r)=\frac r\pi\left(\log\frac r{2\pi}-1\right)
 +O_{s_0}(\log r).
 \tag{2.7}
\]

**Proof.** Let \(n_0(r)=\#\{|\rho|\le r\}\). All zeros satisfy \(0<\Re\rho<1\) (classical; also recalled in `smy578f5e/m1`, Lemma 2.2). Hence, for \(r\ge2\),
\[
 2N(r-1)\le n_0(r)\le 2N(r),
\]
because \(|\rho|\le r\) implies \(|\Im\rho|\le r\), while \(|\Im\rho|\le r-1\) and \(|\Re\rho|<1\) imply \(|\rho|<r\). By (0.1),
\[
 2N(r)=\frac r\pi\left(\log\frac r{2\pi}-1\right)+O(\log r),
\]
and
\[
 2N(r-1)=\frac{r-1}\pi\left(\log\frac{r-1}{2\pi}-1\right)+O(\log r).
\]
The function \(f(x)=\frac x\pi(\log(x/(2\pi))-1)\) has derivative \(\frac1\pi\log(x/(2\pi))=O(\log r)\) on \([r-1,r]\), so \(f(r)-f(r-1)=O(\log r)\). Thus
\[
 n_0(r)=\frac r\pi\left(\log\frac r{2\pi}-1\right)+O(\log r).
\]
For the center \(s_0\), if \(r>|s_0|\) then
\[
 n_0(r-|s_0|)\le n_{s_0}(r)\le n_0(r+|s_0|),
\]
and \(f(r\pm|s_0|)-f(r)=O_{s_0}(\log r)\). This proves (2.7). \(\square\)

---

## 3. Proof of Theorem 1.1: the critical Lorentz endpoint

Let \(0<\beta<2\), \(\chi\) as in (1.4), and \(g_\chi\) the representing function of Lemma 2.1. Write \(S=S_\chi\), and set
\[
 a_\rho:=m_\rho A_\beta>0\qquad(\rho\in S).
\]

### 3.1 Local comparison and weak-\(L^p\) tail

Choose \(\delta>0\) such that the closed discs \(\overline{B(\rho,\delta)}\) (\(\rho\in S\)) are pairwise disjoint and contained in \(\{\chi=1\}\). By (2.1), on each \(B(\rho,\delta)\),
\[
 g_\chi(s)=-a_\rho |s-\rho|^{-\beta}+R_\rho(s),
 \qquad |R_\rho(s)|\le M
 \tag{3.1}
\]
for some finite \(M\) (depending on \(\delta\) and \(\chi\)). Outside \(U:=\bigcup_{\rho\in S}B(\rho,\delta)\), the function \(g_\chi\) is bounded, with
\[
 |g_\chi(s)|\le M_0\qquad(s\in\mathbb R^2\setminus U),
 \tag{3.2}
\]
after enlarging \(M\) (using smoothness on the compact complement and decay (2.2) at infinity).

Assume first \(S\neq\varnothing\), and let \(\lambda>2M+M_0\). Then
\[
 \{|g_\chi|>\lambda\}\subset
 \bigcup_{\rho\in S}\Bigl\{s\in B(\rho,\delta):
 |a_\rho|s-\rho|^{-\beta}|>\lambda-M\Bigr\},
 \tag{3.3}
\]
and
\[
 \{|g_\chi|>\lambda\}\supset
 \bigcup_{\rho\in S}\Bigl\{s\in B(\rho,\delta):
 |a_\rho|s-\rho|^{-\beta}|>\lambda+M\Bigr\}.
 \tag{3.4}
\]
For a single singular term, with \(p=2/\beta\),
\[
 \bigl|\{s\in B(\rho,\delta):a_\rho|s-\rho|^{-\beta}>\mu\}\bigr|
 =\begin{cases}
 \pi\left(\dfrac{a_\rho}{\mu}\right)^{2/\beta}
   =\pi a_\rho^p\mu^{-p},&\mu\ge a_\rho\delta^{-\beta},\\[2ex]
 \pi\delta^2,&\mu<a_\rho\delta^{-\beta}.
 \end{cases}
 \tag{3.5}
\]
For all sufficiently large \(\lambda\), both \(\lambda\pm M\ge a_\rho\delta^{-\beta}\) for every \(\rho\in S\), so (3.3)--(3.5) yield
\[
 \lambda^p\sum_{\rho\in S}\pi a_\rho^p(\lambda+M)^{-p}
 \le \lambda^p|\{|g_\chi|>\lambda\}|
 \le \lambda^p\sum_{\rho\in S}\pi a_\rho^p(\lambda-M)^{-p}.
\]
Letting \(\lambda\to\infty\) gives (1.6). If \(S=\varnothing\), then \(g_\chi\) is smooth, bounded, and decays at infinity by (2.2) (indeed \(\chi F\in C_c^\infty\) in that case), so \(|\{|g_\chi|>\lambda\}|=0\) for large \(\lambda\) and (1.6) reduces to \(0=0\).

### 3.2 Behaviour at small \(\lambda\) and \(L^{p,\infty}\) membership

From Lemma 2.1, \(g_\chi\in L^1(\mathbb R^2)\). Hence for every \(\lambda>0\),
\[
 |\{|g_\chi|>\lambda\}|\le\frac1\lambda\int_{\mathbb R^2}|g_\chi|\,d^2s,
\]
so \(\lambda^p|\{|g_\chi|>\lambda\}|\le \lambda^{p-1}\|g_\chi\|_1\to0\) as \(\lambda\downarrow0\), because \(p>1\) when \(\beta p=2\) and \(\beta<2\). Together with the finite limit (1.6), this shows that \(\sup_{\lambda>0}\lambda|\{|g_\chi|>\lambda\}|^{1/p}<\infty\), i.e. \(g_\chi\in L^{p,\infty}(\mathbb R^2)\), and gives (1.7).

### 3.3 Non-membership in \(L^{p,q}\) for \(q<\infty\), and the supercritical case

Assume now \(\beta p=2\) and \(S\neq\varnothing\). Put
\[
 C_0:=\pi\sum_{\rho\in S}a_\rho^p>0.
\]
By (1.6), for sufficiently large \(\lambda\),
\[
 \lambda\bigl|\{|g_\chi|>\lambda\}\bigr|^{1/p}\ge (C_0/2)^{1/p}.
\]
For \(0<q<\infty\), using the distribution-function characterization of Lorentz norms
\[
 \|h\|_{L^{p,q}}\asymp
 \left(\int_0^\infty
 \bigl[\lambda\,|\{|h|>\lambda\}|^{1/p}\bigr]^q\,\frac{d\lambda}{\lambda}
 \right)^{1/q},
\]
the integrand is bounded below by \(c^q>0\) on \([\lambda_0,\infty)\), so the integral diverges logarithmically. Thus \(g_\chi\notin L^{p,q}(\mathbb R^2)\) for every \(0<q<\infty\); taking \(q=p\) gives \(g_\chi\notin L^p(\mathbb R^2)\), proving (1.8).

If \(\beta p>2\) and \(S\neq\varnothing\), choose \(\delta,M\) as above. For large \(\lambda\), (3.4)--(3.5) holds with exponent \(2/\beta\) in place of \(p\), hence
\[
 \lambda^p|\{|g_\chi|>\lambda\}|
 \ge \lambda^p\sum_{\rho\in S}\pi a_\rho^{2/\beta}(\lambda+M)^{-2/\beta}
 \longrightarrow+\infty,
\]
because \(p-2/\beta>0\). Thus \(g_\chi\notin L^{p,\infty}(\mathbb R^2)\) whenever \(S\neq\varnothing\). If \(S=\varnothing\), then \(g_\chi\in C^\infty\) is bounded and decays at infinity, so it belongs to every \(L^p\) and every weak \(L^p\); the supercritical non-membership is relevant only when a zero is present, which is the only case in which the fractional Laplacian can fail to belong to a given Lebesgue/Lorentz space.

### 3.4 Exact truncated \(L^p\) energy

Assume \(\beta p=2\). For \(0<\varepsilon<\delta\), split
\[
 \int_{\mathbb R^2\setminus\bigcup_{\rho\in S}B(\rho,\varepsilon)}
 |g_\chi|^p\,d^2s
 =
 \int_{\mathbb R^2\setminus U}|g_\chi|^p\,d^2s
 +\sum_{\rho\in S}\int_{B(\rho,\delta)\setminus B(\rho,\varepsilon)}
 |g_\chi|^p\,d^2s .
 \tag{3.6}
\]
Fix \(\rho\in S\). On \(B(\rho,\delta)\), by (3.1),
\[
 |g_\chi(s)|^p=\bigl|-a_\rho r^{-\beta}+R_\rho(s)\bigr|^p,
 \qquad r=|s-\rho|.
\]
For \(p\ge1\) and \(|R_\rho|\le M\), the mean-value bound (or the inequality \(\bigl||u+v|^p-|u|^p\bigr|\le p(|u|+|v|)^{p-1}|v|\)) gives
\[
 \Bigl|\bigl|-a_\rho r^{-\beta}+R_\rho(s)\bigr|^p-a_\rho^p r^{-\beta p}\Bigr|
 \le C \bigl(a_\rho^{p-1}r^{-\beta(p-1)}+1\bigr)
 \tag{3.7}
\]
with \(C=C(p,M)<\infty\). Since \(\beta p=2\), we have \(\beta(p-1)=2-\beta\in(0,2)\) and the right side of (3.7) is integrable over \(B(0,\delta)\subset\mathbb R^2\):
\[
 \int_{B(\rho,\delta)}r^{-\beta(p-1)}\,d^2s
 =2\pi\int_0^\delta r^{1-\beta(p-1)}\,dr
 =2\pi\int_0^\delta r^{\beta-1}\,dr<\infty.
\]
Therefore the integral
\[
 L_\rho:=\int_{B(\rho,\delta)}
 \Bigl(|g_\chi(s)|^p-a_\rho^p|s-\rho|^{-\beta p}\Bigr)d^2s
 \tag{3.8}
\]
is absolutely convergent. Moreover,
\[
 \int_{B(\rho,\delta)\setminus B(\rho,\varepsilon)}
 a_\rho^p|s-\rho|^{-\beta p}\,d^2s
 =2\pi a_\rho^p\int_\varepsilon^\delta r^{1-\beta p}\,dr
 =2\pi a_\rho^p\int_\varepsilon^\delta\frac{dr}{r}
 =2\pi a_\rho^p\log\frac\delta\varepsilon .
 \tag{3.9}
\]
For the remainder, using (3.7),
\[
 \left|
 \int_{B(\rho,\varepsilon)}
 \Bigl(|g_\chi|^p-a_\rho^p r^{-\beta p}\Bigr)d^2s
 \right|
 \le C\int_0^\varepsilon\left(r^{\beta-1}+r\right)dr
 =O(\varepsilon^\beta).
 \tag{3.10}
\]
Combining (3.8)--(3.10),
\[
 \int_{B(\rho,\delta)\setminus B(\rho,\varepsilon)}|g_\chi|^p\,d^2s
 =L_\rho+2\pi a_\rho^p\log\frac\delta\varepsilon
  +O(\varepsilon^\beta).
\]
Insert this into (3.6), using \(\log(\delta/\varepsilon)=\log(1/\varepsilon)+\log\delta\), and note that \(|g_\chi|\) is integrable enough outside \(U\) so the first term on the right of (3.6) is finite. This yields (1.9) with the constant (1.10). Formula (1.11) follows immediately.

Finally, when \(\beta p<2\), (3.1) near each zero and \(r^{-\beta p}\in L^1(B(0,\delta))\) because \(1-\beta p>-1\), together with smoothness on the complement of \(U\) and decay at infinity, gives \(g_\chi\in L^p(\mathbb R^2)\). This completes the proof of Theorem 1.1. \(\square\)

---

## 4. Proof of Theorem 1.2: the finite part at \(\beta=1\)

Fix \(s_0\notin\mathcal Z\), and write \(n(r)=n_{s_0}(r)\), \(A(r)=A_{s_0}(r)\). There is \(d_0>0\) such that \(F\) is real analytic in \(B(s_0,d_0)\); in particular \(n(r)=A(r)=0\) for \(0\le r<d_0\).

### 4.1 Polar-Jensen representation of the truncated Marchaud integral

For \(R>0\), use polar coordinates \(y=s_0+r e^{i\theta}\) and (2.5):
\[
 \int_0^{2\pi}\bigl(F(s_0)-F(s_0+r e^{i\theta})\bigr)\,d\theta
 =2\pi F(s_0)-M_{s_0}(r)
 =-2\pi A(r).
 \tag{4.1}
\]
For \(0<r<d_0\), both sides vanish. For \(R>0\), the symmetrically truncated integral (first integrate over circles around \(s_0\) and let the inner radius tend to \(0\)) therefore equals
\[
 I_R(s_0)
 =C_{2,1}\int_0^R r^{-3}\left(\int_0^{2\pi}
 (F(s_0)-F(s_0+r e^{i\theta}))\,d\theta\right)r\,dr
 =-2\pi C_{2,1}\int_0^R\frac{A(r)}{r^2}\,dr .
\]
Since \(C_{2,1}=1/(2\pi)\),
\[
 \boxed{\displaystyle
 I_R(s_0)=-\int_0^R\frac{A(r)}{r^2}\,dr .}
 \tag{4.2}
\]
The integral on the right is absolutely convergent at \(r=0\) because \(A(r)=0\) for \(r<d_0\).

### 4.2 Exact zero-sum identity

Since \(A(r)=\int_0^r n(t)/t\,dt\), we have \(A'(r)=n(r)/r\) for almost every \(r\) (and as a Stieltjes derivative). Integration by parts on \([\eta,R]\) with \(\eta<d_0\) (so \(A(\eta)=0\) and \(A(r)=0\) on \([0,d_0]\)) gives
\[
 \int_0^R\frac{A(r)}{r^2}\,dr
 =\left[-\frac{A(r)}r\right]_0^R
 +\int_0^R\frac{A'(r)}r\,dr
 =-\frac{A(R)}R+\int_0^R\frac{n(r)}{r^2}\,dr.
 \tag{4.3}
\]
On the other hand, by Stieltjes integration by parts for the step function \(n\),
\[
 \sum_{|\rho-s_0|<R}\frac1{|s_0-\rho|}
 =\int_0^R\frac{dn(t)}t
 =\frac{n(R)}R+\int_0^R\frac{n(t)}{t^2}\,dt
 \tag{4.4}
\]
(the boundary term at \(0\) vanishes since \(n=0\) near \(0\)). Combining (4.2)--(4.4) yields
\[
 I_R(s_0)=-\left[-\frac{A(R)}R+\sum_{|\rho-s_0|<R}\frac1{|s_0-\rho|}-\frac{n(R)}R\right]
 =-\sum_{|\rho-s_0|<R}\frac1{|s_0-\rho|}
 +\frac{A(R)+n(R)}R ,
\]
which is (1.14). This holds for every \(R>0\); at \(R\) equal to a distance \(|s_0-\rho|\), the convention \(|\rho-s_0|<R\) and the term \(\log(R/|\rho-s_0|)=0\) make the identity hold as well (equivalently, both sides are continuous in \(R\)).

### 4.3 Asymptotics of \(n\), \(A\), and the finite part

By Lemma 2.3,
\[
 n(r)=\frac r\pi\left(\log\frac r{2\pi}-1\right)+E(r),
 \qquad E(r)=O_{s_0}(\log r)\quad(r\ge2).
 \tag{4.5}
\]
Hence, for \(r\ge2\),
\[
 A(r)=\int_0^r\frac{n(t)}t\,dt
 =\frac r\pi\left(\log\frac r{2\pi}-2\right)+O_{s_0}\bigl((\log r)^2\bigr).
 \tag{4.6}
\]
Indeed, an antiderivative of \(\frac1\pi(\log(t/(2\pi))-1)\) is \(\frac t\pi(\log(t/(2\pi))-2)\), and \(\int_2^r E(t)/t\,dt=O((\log r)^2)\).

Put
\[
 A_{\rm main}(r):=\frac r\pi\left(\log\frac r{2\pi}-2\right).
\]
Since \(A(r)=0\) for \(r<d_0\),
\[
 \int_0^1\frac{A(r)}{r^2}\,dr\quad\text{is finite}.
\]
Moreover, by (4.6), \(|A(r)-A_{\rm main}(r)|\le C_{s_0}(\log r)^2\) for \(r\ge2\), and
\[
 \int_1^\infty\frac{(\log r)^2}{r^2}\,dr<\infty.
\]
Thus the second integral in (1.16) converges absolutely, and (4.2) can be rewritten as
\[
 I_R(s_0)
 =-\int_0^1\frac{A(r)}{r^2}\,dr
  -\int_1^R\frac{A_{\rm main}(r)}{r^2}\,dr
  -\int_1^R\frac{A(r)-A_{\rm main}(r)}{r^2}\,dr .
 \tag{4.7}
\]
The middle integral is explicit:
\[
 \int_1^R\frac{A_{\rm main}(r)}{r^2}\,dr
 =\frac1\pi\int_1^R\frac{\log(r/(2\pi))-2}{r}\,dr
 =\frac{(\log R)^2}{2\pi}
 -\frac{\log(2\pi)+2}{\pi}\log R .
 \tag{4.8}
\]
Collecting (4.7)--(4.8) gives
\[
 I_R(s_0)
 =-\frac{(\log R)^2}{2\pi}
  +\frac{\log(2\pi)+2}{\pi}\log R
  -\int_0^1\frac{A(r)}{r^2}\,dr
  -\int_1^R\frac{A(r)-A_{\rm main}(r)}{r^2}\,dr .
\]
Letting \(R\to\infty\) proves (1.15) with (1.16). The error is
\[
 \int_R^\infty\frac{A(r)-A_{\rm main}(r)}{r^2}\,dr
 =O_{s_0}\!\left(\int_R^\infty\frac{(\log r)^2}{r^2}\,dr\right)
 =O_{s_0}\!\left(\frac{(\log R)^2}{R}\right).
 \tag{4.9}
\]

### 4.4 Renormalized zero sum

Using (1.14) and (4.6),
\[
 \frac{A(R)+n(R)}R
 =\frac1\pi\left(2\log\frac R{2\pi}-3\right)
 +O_{s_0}\!\left(\frac{(\log R)^2}{R}\right)
 =\frac2\pi\log R-\frac{2\log(2\pi)+3}{\pi}
 +O_{s_0}\!\left(\frac{(\log R)^2}{R}\right).
 \tag{4.10}
\]
Combining (1.14), (1.15), and (4.10):
\[
 \sum_{|\rho-s_0|<R}\frac1{|s_0-\rho|}
 =\frac{(\log R)^2}{2\pi}
 -\frac{\log(2\pi)}{\pi}\log R
 -C_{\rm FP}(s_0)-\frac{2\log(2\pi)+3}{\pi}
 +O_{s_0}\!\left(\frac{(\log R)^2}{R}\right).
 \tag{4.11}
\]
This proves existence of the limit (1.18) and the relation (1.19). \(\square\)

---

## 5. Numerical verification

The deterministic script `verify.py` in this directory verifies the algebraic constants and several independent numerical consequences of Theorems 1.1--1.2:

1. the constants \(A_\beta,C_{2,\beta}\), the identity \(A_\beta=(2\pi/\beta^2)C_{2,\beta}\), \(A_1=1\), \(C_{2,1}=1/(2\pi)\), and \(p=2/\beta>1\);
2. the exact weak-\(L^p\) tail and truncated \(L^p\) integral for the homogeneous model \(a|s|^{-\beta}\): measure \(\pi(a/\lambda)^{2/\beta}\), integral \(2\pi a^p\log(\delta/\varepsilon)\), and the Lorentz divergence for every finite \(q\);
3. the \(O(\varepsilon^\beta)\) remainder law for a singular term plus a bounded remainder;
4. Jensen's formula (2.4) checked directly against `mpmath`'s \(\xi\) on circles centered at \(s_0=0.6+0.3i\), and against the first tabulated zeros;
5. the exact identity (1.14), the asymptotic constants in (1.15), and the renormalized zero sum (1.18)--(1.19), evaluated on the first 80 tabulated positive ordinates of the nontrivial zeros (the same standard table used in the archived verification).

The numerical checks are corroboration only; the proofs above are analytic. The script's output ends in `ALL CHECKS PASSED`.

---

## 6. Scope, limitations, and what is not claimed

- **No proof or use of RH.** The Riemann Hypothesis is neither assumed nor proved. The zero count (0.1) is the classical unconditional Riemann--von Mangoldt formula.
- **Endpoint \(\beta=2\).** We restrict to \(0<\beta<2\). At \(\beta=2\) the kernel \(|s-\rho|^{-2}\) is no longer locally integrable in \(\mathbb R^2\); the classical Poincaré--Lelong identity \(D_R^2\log|\xi|=-2\pi\sum_\rho m_\rho\delta_\rho\) is distinct and is not used here.
- **Cutoffs and zeros.** Theorem 1.1 is stated for \(C_c^\infty\) cutoffs that equal \(1\) near every zero in their support. This is the natural hypothesis making the local expansion (2.1) valid with coefficient \(m_\rho A_\beta\); zeros outside the support are harmless. The constants \(C_\chi\) and \(C_{\rm FP}(s_0)\) are explicit but not optimized.
- **Renormalization scheme at \(\beta=1\).** The finite part (1.16) is tied to symmetric ball cutoffs in the Marchaud integral and to the strict zero cutoff \(|s_0-\rho|<R\). Other cutoff schemes differ by explicit lower-order terms; we do not claim universality across all schemes, but (1.14) and (1.19) give the exact translation between the ball cutoff and the zero-sum cutoff.
- **No canonical constant in the distributional range \(\beta\le1\) without renormalization.** On mean-zero tests the additive constant is immaterial (as in `smy578f5e/m1`, Theorem 1.1). At \(\beta=1\) we fix the ball-cutoff finite part (1.16) and the zero-sum finite part (1.18); no analogous pointwise finite part is claimed for \(0<\beta<1\), where the divergence is power-like \(R^{1-\beta}\log R\) rather than logarithmic.
- **Lorentz \(q=\infty\).** At \(\beta p=2\) we prove membership in weak \(L^p=L^{p,\infty}\) and non-membership in every \(L^{p,q}\) with \(q<\infty\); no finer logarithmic Orlicz refinement is claimed.
- **No literature priority claim.** Classical ingredients (Jensen, Riemann--von Mangoldt, Lorentz spaces) are standard; the new content is the endpoint analysis stated in Theorems 1.1--1.2.

---

## References to prior project material

See `sources.md` in this directory for the separation between classical, archived, and new material.
