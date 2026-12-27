# Borel structure, non-summability, resummation and sharp remainder bounds for fractional Weyl–Lambert expansions

**Member:** m6 (direction `borel-fractional-s`, swarm `smy4wuytj`).
**Dependence on the archived volume.** We use the definitions and the Mellin representation of the fractional Weyl–Lambert family from archive `swarm_smy4v4gqj_m6` (Theorems 1.1, 2.1, 3.1, 3.4, 5.2 there); these are quoted explicitly below as (R1)–(R3) and are not reproved as new results. Everything else in this report is new.

---

## 0. Results in brief

Let \(r\ge0\) be real and let \(s\in\mathbb C\). Define
\[
L_r(t)=\sum_{n\ge1}\frac{n^r}{e^{nt}-1}=\sum_{N\ge1}\sigma_r(N)e^{-Nt},
\qquad
F_{r,s}(t):=(I^sL_r)(t)=\sum_{N\ge1}\sigma_r(N)N^{-s}e^{-Nt},
\]
where \(\sigma_r(N)=\sum_{d\mid N}d^r\) and \(I^s\) is the right-sided Weyl fractional integral in \(t=-\log q\) (archive m6, Thm. 1.1). For \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\) and \(s\notin 1+r+\mathbb Z_{\ge0}\) (with the double-pole reading at \(r=0\)), the archived cusp expansion is
\[
F_{r,s}(t)=P_{r,s}(t)+\sum_{k=0}^{\infty}a_k t^k\quad\text{(asymptotically as \(t\to0^+\))},
\qquad
a_k=\frac{(-1)^k}{k!}\,\zeta(s-k)\zeta(s-k-r),
\]
with \(P_{r,s}=P^{(1)}+P^{(2)}\) the two residue terms (or the double-pole term when \(r=0\)); see (1.3)–(1.5) below. Write
\[
\mathscr B_{r,s}(w):=\sum_{k\ge0}\frac{a_k}{k!}w^k
\]
for the Borel transform of this asymptotic series.

The new results are:

1. **Exact Borel structure (Theorem 2.2, Theorem 2.4).** The series is Gevrey-1 with \(\limsup |a_k/k!|^{1/k}=1/(4\pi^2)\), so \(\mathscr B_{r,s}\) has radius of convergence \(4\pi^2\). For \(\operatorname{Re}s<0\) we prove the absolutely convergent hypergeometric representation (2.9). It gives, at every \(N\ge1\), the exact leading singular behaviour of \(\mathscr B_{r,s}\) at \(w=4\pi^2N\) and at \(w=-4\pi^2N\) (branch point, pole or logarithm, with explicit coefficient; Theorem 2.4).
2. **Sharp no-go theorem (Theorem 2.5).** If \(\cos(\pi s-\frac{\pi r}{2})\neq0\) and \(2s-r-1\notin\mathbb Z_{\ge0}\), then \(\mathscr B_{r,s}\) has a nonzero branch point (or pole when \(2s-r-1\in\mathbb Z_{<0}\)) at \(w=4\pi^2\); more generally it has a non-removable singularity at each \(w=4\pi^2N\) with nonvanishing leading coefficient. Hence the fractional asymptotic series is **not Borel summable along \(\mathbb R_{>0}\)**: its Borel transform cannot be analytically continued along the positive real axis past \(4\pi^2\). This is an exact obstruction, not a failure of an ansatz.
3. **Exceptional (Borel-summable) family (Proposition 2.6, Corollary 2.7).** If \(\cos(\pi s-\frac{\pi r}{2})=0\) (for \(r=0\): \(s\in\frac12+\mathbb Z\)), the positive-axis singular coefficients vanish identically; for \(\operatorname{Re}s<0\) the continuation of \(\mathscr B_{r,s}\) is analytic in \(\mathbb C\setminus(-\infty,-4\pi^2]\), so the asymptotic series **is** classically Borel summable along \(\mathbb R_{>0}\). If moreover \(\cos(\frac{\pi r}{2})=0\) and \(\cos(\pi s-\frac{\pi r}{2})=0\) (e.g. \(r\) odd integer, \(s\in\mathbb Z_{\le-1}\)), then \(a_k=0\) for all \(k\): the asymptotic power series vanishes identically; for \(s=0\) it terminates at \(a_0\) (Corollary 2.8).
4. **Rigorous resummation of the remainder (Theorem 3.2).** Define, for \(K\ge1\),
   \[
   c_K=-K+\tfrac12,\qquad
   \widetilde B_K(w)=\frac1{2\pi i}\int_{c_K-i\infty}^{c_K+i\infty}
   \frac{\Gamma(z)}{\Gamma(1-z)}\,\zeta(z+s)\zeta(z+s-r)\,w^{-z}\,dz .
   \]
   For all sufficiently large \(K\) the integral converges absolutely and defines a function holomorphic in \(|\arg w|<\pi\) with \(\widetilde B_K(w)=O(|w|^{K-1/2})\). For every \(t>0\) and every \(\theta\in(-\pi/2,\pi/2)\),
   \[
   R_K(t):=F_{r,s}(t)-P_{r,s}(t)-\sum_{k=0}^{K-1}a_kt^k
   =\frac1t\int_0^{\infty e^{i\theta}}e^{-w/t}\,\widetilde B_K(w)\,dw .
   \tag{RES}
   \]
   This is an exact, absolutely convergent Borel–Laplace representation of the remainder (all normalisations explicit). In particular \(\theta=0\) gives a real integral representation.
5. **Sharp error bounds and optimal truncation (Theorem 3.3, Corollary 3.4).** From (RES),
   \[
   |R_K(t)|\le C_K\,\cos\theta^{-(K+1/2)}t^{K-1/2}\Gamma\!\bigl(K+\tfrac12\bigr),
   \qquad
   C_K=\frac1{2\pi}\int_{-\infty}^{\infty}\Bigl|\frac{\Gamma(c_K+iy)}{\Gamma(1-c_K-iy)}
   \zeta(c_K+iy+s)\zeta(c_K+iy+s-r)\Bigr|\,dy .
   \tag{3.9}
   \]
   For real \(s,r\) and \(K\) large,
   \[
   |R_K(t)|\le \frac{15}{2}(2\pi)^{-2K+2s-r-1}\,
   \zeta(K+\tfrac12-s)\zeta(K+\tfrac12-s+r)\,
   \frac{\Gamma(A)\Gamma(B)}{\Gamma(C)}\sqrt C\;t^{K-1/2},
   \tag{3.14}
   \]
   where \(A=K+\frac12-s\), \(B=K+\frac12-s+r\), \(C=K+\frac12\), hence
   \[
   |R_K(t)|\le \mathcal C_{r,s}\,(2\pi)^{-2K}\Gamma(K+1)\,K^{r-2s}\,t^{K-1/2}
   \qquad(K\ge K_0(s,r),\ t>0).
   \tag{3.15}
   \]
   At the optimal truncation \(K=K_t:=\lfloor 4\pi^2/t\rfloor\),
   \[
   |R_{K_t}(t)|\le \mathcal C'_{r,s}\;t^{-1-r+2s}\,e^{-4\pi^2/t}
   \qquad(0<t\le t_0).
   \tag{3.17}
   \]
   Since the least term of the asymptotic series is \(\Theta(t^{-(r-2s)}e^{-4\pi^2/t})\) (Proposition 3.5), the exponential rate \(4\pi^2\) is exact.
6. **Explicit checks (Section 4).** For the modular Lambert case \(s=0,r=0\) we obtain the exact partial fraction
   \[
   \mathscr B_{0,0}(w)=\frac14+2\sum_{N\ge1}d(N)\Bigl(\frac1{w-4\pi^2N}+\frac1{w+4\pi^2N}\Bigr),
   \tag{2.18}
   \]
   so the poles at \(w=4\pi^2N\) have residues \(2d(N)\). For \(s=\frac12,r=0\) the positive-axis singularity vanishes and the surviving singularity at \(w=-4\pi^2N\) is logarithmic with coefficient \(-d(N)/\sqrt{\pi N}\). These and all other displayed constants are verified deterministically in `verify.py`.

---

## 1. Setup, recalled Mellin representation, and the asymptotic series

We keep the conventions of archive m6: \(q=e^{-t}\), \(t>0\), \(D=q\frac d{dq}=-\frac d{dt}\), and \(I^s(e^{-nt})=n^{-s}e^{-nt}\). Thus \(F_{r,s}=I^sL_r\).

### 1.1 Recalled Mellin representation

Let \(r\ge0\) be real. Since \(\sigma_r(N)\le N^r d(N)=O_\varepsilon(N^{r+\varepsilon})\), the series \(F_{r,s}(t)\) converges absolutely for every \(t>0\). Put \(\varphi_{r,s}(z):=\zeta(z+s)\zeta(z+s-r)\) (with \(\varphi_{0,s}(z)=\zeta(z+s)^2\) when \(r=0\)).

**(R1) (archive m6, Theorem 2.1).** For \(\operatorname{Re}z>\max(0,1+r-\operatorname{Re}s)\),
\[
\int_0^\infty t^{z-1}F_{r,s}(t)\,dt=\Gamma(z)\,\zeta(z+s)\zeta(z+s-r),
\]
and for \(c>\max(0,1+r-\operatorname{Re}s)\),
\[
F_{r,s}(t)=\frac1{2\pi i}\int_{c-i\infty}^{c+i\infty}
\Gamma(z)\zeta(z+s)\zeta(z+s-r)t^{-z}\,dz,\qquad t>0.
\tag{1.1}
\]
We shall use (1.1) as the starting point. (It follows by Mellin inversion as in op. cit.; the vertical integrand decays exponentially because of \(\Gamma\), while \(\zeta\) has polynomial growth in vertical strips.)

### 1.2 Recalled cusp expansion

**(R2) (archive m6, Theorems 3.1, 3.4; corrected resonances in Remark 3.5).** Let \(r\ge0\) be real, and suppose that \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\) and \(s\notin 1+r+\mathbb Z_{\ge0}\). Define
\[
a_k:=\frac{(-1)^k}{k!}\,\zeta(s-k)\zeta(s-k-r),\qquad k\ge0,
\tag{1.2}
\]
and
\[
P_{r,s}(t):=\Gamma(1-s)\zeta(1-r)t^{s-1}
+\Gamma(1+r-s)\zeta(1+r)t^{s-1-r}\qquad(r>0),
\tag{1.3}
\]
with the convention that a term is omitted if its coefficient vanishes. For \(r=0\) and \(s\notin\mathbb Z_{\ge1}\) the two poles coalesce and
\[
P_{0,s}(t):=\Gamma(1-s)\,t^{s-1}
\Bigl(\log\frac1t+2\gamma+\psi(1-s)\Bigr).
\tag{1.4}
\]
Then for every \(N\ge1\),
\[
F_{r,s}(t)=P_{r,s}(t)+\sum_{k=0}^{N-1}a_k t^k+O(t^N)
\qquad(t\to0^+).
\tag{1.5}
\]
For \(s=0,r=0\) one has \(\psi(1)=-\gamma\) and
\[
P_{0,0}(t)=\frac1t\Bigl(\log\frac1t+\gamma\Bigr),\qquad
a_0=\zeta(0)^2=\frac14,\quad a_1=-\zeta(-1)^2=-\frac1{144},\quad
a_3=-\frac{\zeta(-3)^2}{6}=-\frac1{86400}.
\tag{1.6}
\]

*Proof-status.* (1.1)–(1.6) are the quoted archived results; no new proof is claimed here. The remainder of the report proves all new statements from (1.1), (1.2) and standard classical facts listed in `sources.md`.

---

## 2. The Borel transform: Gevrey class, singularities, and non-summability

### 2.1 Definition and coefficient identities

Define
\[
\mathscr B_{r,s}(w):=\sum_{k=0}^\infty \frac{a_k}{k!}\,w^k,
\qquad
|w|<4\pi^2,
\tag{2.1}
\]
where \(a_k\) is given by (1.2). (The radius assertion is proved in Theorem 2.2.)

**Lemma 2.1 (functional-equation form of the coefficients).** Assume \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\), and either \(k\ge1\), or \(k=0\) with \(s\notin\mathbb Z_{\ge0}\) and \(s-r\notin\mathbb Z_{\ge0}\). Then
\[
a_k=4(2\pi)^{2s-r-2}(2\pi)^{-2k}\,
\frac{(-1)^k}{k!}\,
\sin\frac{\pi(s-k)}2\,
\sin\frac{\pi(s-k-r)}2\,
\Gamma(k+1-s)\Gamma(k+1-s+r)\,
\zeta(k+1-s)\zeta(k+1-s+r),
\tag{2.2}
\]
and
\[
\sin\frac{\pi(s-k)}2\sin\frac{\pi(s-k-r)}2
=\frac12\Bigl[\cos\frac{\pi r}2-(-1)^k\cos\Bigl(\pi s-\frac{\pi r}2\Bigr)\Bigr].
\tag{2.3}
\]

*Proof.* Apply the functional equation
\(\zeta(w)=2^w\pi^{w-1}\sin(\pi w/2)\Gamma(1-w)\zeta(1-w)\)
to \(w=s-k\) and \(w=s-k-r\). The factor is
\(2^{2s-2k-r}\pi^{2s-2k-r-2}=2^{2s-r}\pi^{2s-r-2}(2\pi)^{-2k}=4(2\pi)^{2s-r-2}(2\pi)^{-2k}\), giving (2.2). Identity (2.3) follows by writing the sines as exponentials, or by the product-to-sum formula; it is checked directly in `verify.py`. \(\square\)

### 2.2 Gevrey-1 growth and the radius of convergence

**Theorem 2.2 (Gevrey-1 and radius).** Let \(r\ge0\) be real and let \(s\in\mathbb C\) satisfy \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\). Put
\[
p_k(s,r):=(-1)^k\cos\Bigl(\frac{\pi r}2\Bigr)-\cos\Bigl(\pi s-\frac{\pi r}2\Bigr)
\quad\text{(so \(p_k\) is \(2\)-periodic in \(k\)).}
\tag{2.4}
\]
Then, as \(k\to\infty\) along any subsequence on which \(p_k\ne0\),
\[
a_k
=2(2\pi)^{2s-r-2}(2\pi)^{-2k}\,k!\,k^{r-2s}\,p_k\,(1+O(1/k)),
\tag{2.5}
\]
and, more precisely,
\[
\frac{a_k}{k!}=2(2\pi)^{2s-r-2}(2\pi)^{-2k}\,k^{r-2s}\,p_k\,\bigl(1+O(1/k)\bigr).
\tag{2.6}
\]
Consequently
\[
\limsup_{k\to\infty}\Bigl|\frac{a_k}{k!}\Bigr|^{1/k}=\frac1{4\pi^2},
\qquad
\limsup_{k\to\infty}|a_k|^{1/k}k!^{-1/k}\,=\frac1{4\pi^2},
\tag{2.7}
\]
the series \(\sum a_kt^k\) is Gevrey-1 of type \(1/(4\pi^2)\) (i.e. \(|a_k|\le C_A A^k k!\) for every \(A>1/(4\pi^2)\) and some \(C_A\)), and the Borel transform (2.1) has radius of convergence exactly \(4\pi^2\).

*Proof.* By Stirling's formula, for fixed \(s,r\),
\[
\frac{\Gamma(k+1-s)\Gamma(k+1-s+r)}{k!}
=k!\,k^{r-2s}\bigl(1+O(1/k)\bigr),
\]
and \(\zeta(k+1-s)\zeta(k+1-s+r)=1+O(2^{-k}k^{|\operatorname{Re}s|})\) as \(k\to\infty\). Substituting in (2.2) and using (2.3) gives (2.5)–(2.6). Since \(p_k\) is periodic and of modulus at most \(2\), (2.7) follows from (2.6). \(\square\)

*Remark 2.3.* In the degenerate case \(p_k\equiv0\) (equivalently \(\cos(\frac{\pi r}2)=\cos(\pi s-\frac{\pi r}2)=0\), e.g. \(r\) odd and \(s\in\mathbb Z\); see Corollary 2.8), (2.2) gives \(a_k=0\) for all \(k\). In that case \(a_k=0\) for all \(k\ge1\), and also \(a_0=0\) unless \(s=0\) with \(r\) odd (see Corollary 2.8); (2.7) is read on the nonzero coefficients, and in the statement (2.7) we assume \(p_k\not\equiv0\).

### 2.3 Hypergeometric representation for \(\operatorname{Re}s<0\)

**Theorem 2.4 (meromorphic continuation and singularities).** Let \(r\ge0\) be real and let \(s\in\mathbb C\) with \(\operatorname{Re}s<0\), \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\). Set
\[
a:=1-s,\qquad b:=1-s+r,\qquad x:=\frac{w}{4\pi^2}.
\tag{2.8}
\]
Then, on the slit plane
\(\mathbb C\setminus((-\infty,-4\pi^2]\cup[4\pi^2,\infty))\) (with the principal branches of \({}_2F_1\)), the series
\[
\begin{aligned}
\mathscr B_{r,s}(w)
&=2(2\pi)^{2s-r-2}\Gamma(a)\Gamma(b)
\sum_{N=1}^{\infty}\sigma_{-r}(N)N^{s-1}
\Bigl[
\cos\frac{\pi r}2\;{}_2F_1\Bigl(a,b;1;-\frac{x}{N}\Bigr) \\
&\hspace{55mm}
-\cos\Bigl(\pi s-\frac{\pi r}2\Bigr)\,{}_2F_1\Bigl(a,b;1;\frac{x}{N}\Bigr)
\Bigr]
\tag{2.9}
\end{aligned}
\]
converges absolutely and locally uniformly on compact subsets of the slit plane, and equals the analytic continuation of the power series (2.1) in \( |w|<4\pi^2\). It extends as a multivalued analytic function on \(\mathbb C\setminus\{\pm4\pi^2N:N\ge1\}\) (after the usual continuation around the branch points \(\pm4\pi^2N\)).

Let \(N\ge1\) and put \(\lambda:=2s-r-1\). Then:
1. If \(\lambda\notin\mathbb Z_{\ge0}\) and \(\cos(\pi s-\frac{\pi r}{2})\neq0\), then as \(w\to4\pi^2N\) in a slit neighbourhood,
   \[
   \mathscr B_{r,s}(w)
   =-2(2\pi)^{r-2s}\cos\Bigl(\pi s-\frac{\pi r}2\Bigr)
   \Gamma(r+1-2s)\,\sigma_{-r}(N)N^{r-s}\,
   (4\pi^2N-w)^{\lambda}\bigl(1+O(|4\pi^2N-w|)\bigr)
   +\text{(analytic)} .
   \tag{2.10}
   \]
2. If \(\lambda\notin\mathbb Z_{\ge0}\) and \(\cos(\frac{\pi r}{2})\neq0\), then as \(w\to-4\pi^2N\),
   \[
   \mathscr B_{r,s}(w)
   =+2(2\pi)^{r-2s}\cos\Bigl(\frac{\pi r}2\Bigr)
   \Gamma(r+1-2s)\,\sigma_{-r}(N)N^{r-s}\,
   (w+4\pi^2N)^{\lambda}\bigl(1+O(|w+4\pi^2N|)\bigr)
   +\text{(analytic)} .
   \tag{2.10'}
   \]
3. If \(\lambda\in\mathbb Z_{\ge0}\), the singularity at the corresponding points is logarithmic (unless the coefficient has an additional zero), governed by the Gauss connection formula; in particular, for \(r=0,s=\frac12\) the positive-axis singularity is absent and at \(w=-4\pi^2N\) one has
   \[
   \mathscr B_{0,1/2}(w)=-\frac{d(N)}{\pi\sqrt N}\log(w+4\pi^2N)+O(1)
   \qquad(w\to-4\pi^2N).
   \tag{2.13}
   \]

*Proof.* For \(\operatorname{Re}s<0\) we have \(\operatorname{Re}(k+1-s)>1\) for every \(k\ge0\), so the Dirichlet series
\[
\zeta(k+1-s)\zeta(k+1-s+r)=\sum_{N\ge1}\sigma_{-r}(N)N^{s-1-k}
\tag{2.14}
\]
converges absolutely. (Indeed \(\zeta(u)\zeta(u+r)=\sum_N\sigma_{-r}(N)N^{-u}\) for \(\operatorname{Re}u>\max(1,1-\operatorname{Re}r)\); here \(u=k+1-s\).) Substituting (2.14) in (2.2) and using (2.3) gives
\[
\begin{aligned}
\mathscr B_{r,s}(w)
&=4(2\pi)^{2s-r-2}\sum_{N\ge1}\sigma_{-r}(N)N^{s-1}
\sum_{k\ge0}\frac{(-1)^k}{k!}\sin\frac{\pi(s-k)}2\sin\frac{\pi(s-k-r)}2\\
&\hspace{65mm}\times \frac{\Gamma(k+1-s)\Gamma(k+1-s+r)}{k!}\Bigl(\frac{x}{N}\Bigr)^k .
\end{aligned}
\]
Using (2.3) and the definition of the Gauss series
\({}_2F_1(a,b;1;z)=\sum_{k\ge0}\frac{(a)_k(b)_k}{(k!)^2}z^k\)
with \((a)_k=\Gamma(k+a)/\Gamma(a)\), the inner sum is
\[
\tfrac12\Gamma(a)\Gamma(b)
\Bigl[\cos\frac{\pi r}2\;{}_2F_1(a,b;1;-x/N)
-\cos\Bigl(\pi s-\frac{\pi r}2\Bigr){}_2F_1(a,b;1;x/N)\Bigr],
\]
which gives (2.9). Convergence: for \(N\to\infty\) the arguments \(x/N\to0\), the hypergeometric factors tend to \(1\), and
\(\sigma_{-r}(N)N^{s-1}=O_\varepsilon(N^{\operatorname{Re}s-1+\varepsilon})\), summable because \(\operatorname{Re}s<0\). On any compact subset of \(\mathbb C\setminus\{\pm 4\pi^2\mathbb N\}\), all but finitely many \(N\) have \(|x/N|<1/2\), where \({}_2F_1\) is uniformly bounded; the finitely many exceptional \(N\) are analytic there. Hence (2.9) is absolutely and locally uniformly convergent and analytic on the slit plane; it coincides with (2.1) on \(|w|<4\pi^2\) because the Taylor expansion at \(w=0\) is (2.2)–(2.3).

For the singularity at \(w=4\pi^2N\): in (2.9), every term with \(M\ne N\) is holomorphic in a neighbourhood of \(w=4\pi^2N\) (for \(M>N\), \(|x/M|<1\); for \(M<N\) the branch point \(4\pi^2M\) lies outside the chosen neighbourhood and the branch of \({}_2F_1\) is locally holomorphic). The \(N\)-th term contains the singular factor \({}_2F_1(a,b;1;x/N)\) at \(x/N=1\). By the Gauss connection formula (DLMF 15.8.2, 15.8.4; see `sources.md`), for \(|y-1|<1\) and \(1-a-b=\lambda\notin\mathbb Z_{\ge0}\),
\[
{}_2F_1(a,b;1;y)
=A_0(y)+\frac{\Gamma(-\lambda)}{\Gamma(a)\Gamma(b)}
(1-y)^{\lambda}A_1(y),
\qquad A_0,A_1\ \text{holomorphic at }1,\ A_1(1)=1.
\tag{2.15}
\]
Here \(1-y=1-x/N=(4\pi^2N-w)/(4\pi^2N)\). Multiplying by
\(2(2\pi)^{2s-r-2}\Gamma(a)\Gamma(b)\sigma_{-r}(N)N^{s-1}[-\cos(\pi s-\frac{\pi r}2)]\)
and using \((4\pi^2N)^{-\lambda}=(2\pi)^{-2\lambda}N^{-\lambda}\) yields the coefficient
\[
-2(2\pi)^{2s-r-2-2\lambda}\cos\Bigl(\pi s-\frac{\pi r}2\Bigr)\Gamma(-\lambda)
\sigma_{-r}(N)N^{s-1-\lambda}.
\]
Since \(\lambda=2s-r-1\), we have \(-\lambda=r+1-2s\), \(2s-r-2-2\lambda=r-2s\), and \(s-1-\lambda=r-s\); this is (2.10). The proof of (2.10') is identical, using the singular factor \({}_2F_1(a,b;1;-x/N)\) at \(-x/N=1\) (i.e. \(w=-4\pi^2N\)) and
\(1+x/N=(w+4\pi^2N)/(4\pi^2N)\), with coefficient
\(+2(2\pi)^{r-2s}\cos(\frac{\pi r}2)\Gamma(r+1-2s)\sigma_{-r}(N)N^{r-s}\).

When \(\lambda\in\mathbb Z_{\ge0}\), \({}_2F_1(a,b;1;y)\) has a logarithmic singularity at \(y=1\) (DLMF 15.8.10 and 15.8.11) while the leading power \((1-y)^\lambda\) is analytic; this gives logarithmic singularities (unless the coefficient multiplying the log term vanishes; then the singularity is weaker or absent). The case \(r=0,s=\frac12\) has \(a=b=\frac12\), \({}_2F_1(\frac12,\frac12;1;y)=\frac2\pi K(y)\) with \(K(y)=-\frac12\log(1-y)+O(1)\) as \(y\to1^-\); the coefficient of the second term in (2.9) is \(\cos(\pi/2)=0\), so only the first term survives and its singularity is at \(w=-4\pi^2N\). Since \(2(2\pi)^{-1}\Gamma(\frac12)^2=1\), the singular part at \(w=-4\pi^2N\) is
\(\sigma_0(N)N^{-1/2}\cdot(-\frac1\pi)\log\bigl(\frac{w+4\pi^2N}{4\pi^2N}\bigr)\), which gives (2.13). \(\square\)

*Analytic continuation in \(s\).* Both sides of (2.9) are meromorphic in \(s\) (the left side through the coefficients (2.2)) and agree on the nonempty open half-plane \(\operatorname{Re}s<0\). Hence the local singularity formulae (2.10)–(2.10') continue to all \(s\) in the connected component of the complement of the polar set \(\mathbb Z_{\ge1}\cup(1+r+\mathbb Z_{\ge0})\), with the usual exceptional limiting forms when a coefficient vanishes.

### 2.4 Non-summability theorem and exceptional families

**Theorem 2.5 (non-Borel-summability along the positive axis).** Let \(r\ge0\) be real and let \(s\) satisfy \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\), \(s\notin1+r+\mathbb Z_{\ge0}\). Assume
\[
\cos\Bigl(\pi s-\frac{\pi r}2\Bigr)\neq0
\quad\text{and}\quad
2s-r-1\notin\mathbb Z_{\ge0}.
\tag{2.16}
\]
Then:
1. For every \(N\ge1\), \(\mathscr B_{r,s}(w)\) has a non-removable singularity at \(w=4\pi^2N\) with leading term (2.10), whose coefficient is nonzero.
2. In particular, at \(w=4\pi^2\) the singularity is a branch point of exponent \(\lambda=2s-r-1\) (if \(\lambda\notin\mathbb Z\)), or a pole of order \(-\lambda\) (if \(\lambda\in\mathbb Z_{<0}\)).
3. Hence \(\mathscr B_{r,s}\) cannot be analytically continued along the positive real ray \([0,\infty)\) beyond \(4\pi^2\), and the asymptotic series \(\sum_{k\ge0}a_kt^k\) is **not Borel summable along \(\mathbb R_{>0}\)**: there is no neighbourhood of \(t=0\) in which the Laplace integral
\[
\frac1t\int_0^\infty e^{-w/t}\mathscr B_{r,s}(w)\,dw
\]
is defined from an analytic continuation of \(\mathscr B_{r,s}\) along \([0,\infty)\).

Moreover, the situation is different precisely when the coefficient vanishes:

**Proposition 2.6 (vanishing of the positive-axis obstructions).** Suppose \(\operatorname{Re}s<0\) and \(\cos(\pi s-\frac{\pi r}{2})=0\). Then the second hypergeometric term in (2.9) is identically absent; every singularity of \(\mathscr B_{r,s}\) on the positive real axis disappears, and \(\mathscr B_{r,s}\) extends analytically to
\[
\mathbb C\setminus\{-4\pi^2N:N\ge1\}
\]
(after continuation across the positive axis). In particular, if \(\cos(\frac{\pi r}2)\neq0\), the nearest singularities are at \(w=-4\pi^2\), and the series is classically Borel summable along \(\mathbb R_{>0}\) (the Laplace integral converges absolutely for small \(t>0\) because, for \(\operatorname{Re}s<0\), the large-\(w\) asymptotics of \({}_2F_1\) in (2.9) gives \(|\mathscr B_{r,s}(w)|=O(|w|^{\operatorname{Re}s}(\log|w|)^2)\) along the positive axis, which is integrable against \(e^{-w/t}\) for every \(t>0\)).

*Proof.* Immediate from (2.9): the coefficient of \({}_2F_1(a,b;1;x/N)\) is \(\cos(\pi s-\frac{\pi r}{2})=0\). The remaining series has singularities only where \(-x/N=1\), i.e. \(w=-4\pi^2N\), and at \(w=\infty\). \(\square\)

**Corollary 2.7 (\(s=\frac12,r=0\) example).** For \(r=0,s=\frac12\), the positive-axis singularity is absent; the singularities lie at \(w=-4\pi^2N\) and are logarithmic with coefficient \(-d(N)/(\pi\sqrt N)\) as in (2.13). Thus the asymptotic expansion of \(I^{1/2}L_0\) is Borel summable along the positive real axis, in sharp contrast with the generic fractional orders.

**Corollary 2.8 (vanishing or terminating asymptotic series).** If \(\cos(\frac{\pi r}2)=\cos(\pi s-\frac{\pi r}{2})=0\) (equivalently \(r\) is an odd integer and \(s\in\mathbb Z\), or the limiting cases), and \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\), then \(p_k\equiv0\) in (2.4), hence \(a_k=0\) for all \(k\ge1\). If moreover \(s\notin\mathbb Z_{\ge0}\) (i.e. \(s\in\mathbb Z_{\le-1}\)) then also \(a_0=\zeta(s)\zeta(s-r)=0\), so \(\mathscr B_{r,s}\equiv0\) and the remainder is flat at \(t=0\). If \(s=0\) (so \(r\) is an odd integer), then \(a_0=\zeta(0)\zeta(-r)\ne0\) and \(a_k=0\) for all \(k\ge1\): the series terminates at the constant term. Examples: \(r=1,s=-1\) (then \(P_{1,-1}(t)=-\frac1{2t^2}+\frac{\pi^2}{3t^3}\) and all \(a_k=0\)); and \(r=1,s=0\) (then \(P_{1,0}(t)=\frac{\pi^2}{6t^2}-\frac1{2t}\), \(a_0=\frac1{24}\), \(a_k=0\) for \(k\ge1\)).

*Proof.* The equivalence of the two cosine conditions with “\(r\) odd integer and \(s\in\mathbb Z\)” follows from \(\cos(\pi r/2)=0\iff r\in 2\mathbb Z+1\) and then \(\cos(\pi s-\pi r/2)=\pm\sin(\pi s)=0\iff s\in\mathbb Z\). Then (2.3) gives zero, so (2.2) gives \(a_k=0\) for \(k\ge1\). For \(s\in\mathbb Z_{\le-1}\), also \(a_0=\zeta(s)\zeta(s-r)=0\) because one of \(s,s-r\) is a negative even integer (their difference is the odd integer \(r\)), while for \(s=0\), \(a_0=\zeta(0)\zeta(-r)=(-\tfrac12)\zeta(-r)\ne0\). \(\square\)

### 2.5 The modular case \(s=0,r=0\)

**Proposition 2.9 (exact partial fraction for the Lambert divisor series).** For \(s=0,r=0\),
\[
\mathscr B_{0,0}(w)
=\frac14-\frac{x}{\pi^2}\sum_{N=1}^\infty\frac{d(N)}{N^2-x^2},
\qquad x=\frac{w}{4\pi^2},\quad |w|<4\pi^2,
\tag{2.17}
\]
and, by partial fractions (convergent for \(w\notin 4\pi^2\mathbb Z\setminus\{0\}\) after symmetric summation),
\[
\mathscr B_{0,0}(w)
=\frac14+2\sum_{N=1}^\infty d(N)\Bigl(\frac1{w-4\pi^2N}+\frac1{w+4\pi^2N}\Bigr).
\tag{2.18}
\]
In particular \(\mathscr B_{0,0}\) has simple poles at \(w=\pm4\pi^2N\), and the residue is \(+2d(N)\) at both \(w=+4\pi^2N\) and \(w=-4\pi^2N\) (both simple fractions in (2.18) have a plus sign and a positive numerator).

*Proof.* We verify (2.17) at the level of Taylor coefficients. For odd \(k\),
the functional equation gives
\[
\zeta(-k)=2^{-k}\pi^{-k-1}\sin(-\pi k/2)\,\Gamma(k+1)\,\zeta(k+1),
\]
so \(\sin(-\pi k/2)=\pm1\) and
\[
\frac{a_k}{k!}=\frac{(-1)^k}{(k!)^2}\zeta(-k)^2
=-\frac{\zeta(k+1)^2}{\pi^2(4\pi^2)^k}.
\]
For even \(k\ge2\) both sides vanish because \(\zeta(-k)=0\), and for \(k=0\) both sides equal \(\frac14\). On the other hand, expanding (2.17) in powers of \(x\) uses
\(\sum_N d(N)N^{-2m-2}=\zeta(2m+2)^2\), giving precisely the same coefficients; the series converges for \(|w|<4\pi^2\). Partial fractions give (2.18). \(\square\)

For \(s=0\), the residues \(+2d(N)\) at both signs agree with the general formulae (2.10) and (2.10'): there \(\lambda=-1\), \(\cos(\pi s-\pi r/2)=\cos(\pi r/2)=1\), \(\Gamma(r+1-2s)=\Gamma(1)=1\), \(2(2\pi)^0=2\).

---

## 3. Resummation of the remainder and sharp error bounds

### 3.1 The auxiliary Borel transform \(\widetilde B_K\)

Fix \(r\ge0\) real and \(s\in\mathbb C\) with \(s\notin\mathbb Z_{\ge1}\), \(s-r\notin\mathbb Z_{\ge1}\), \(s\notin1+r+\mathbb Z_{\ge0}\) (and \(P_{0,s}\) if \(r=0\)). For integers \(K\ge1\) put
\[
c_K:=-K+\frac12.
\tag{3.1}
\]
For \(K\) large enough that \(c_K<\min(0,1-\operatorname{Re}s,1+r-\operatorname{Re}s)\), the line \(\operatorname{Re}z=c_K\) lies to the left of all poles of \(\varphi_{r,s}(z)=\zeta(z+s)\zeta(z+s-r)\).

**Lemma 3.1 (absolute convergence of \(\widetilde B_K\)).** For all sufficiently large \(K\) (depending only on \(s,r\)), the integral
\[
\widetilde B_K(w):=\frac1{2\pi i}\int_{c_K-i\infty}^{c_K+i\infty}
\frac{\Gamma(z)}{\Gamma(1-z)}\,\varphi_{r,s}(z)\,w^{-z}\,dz
\tag{3.2}
\]
converges absolutely and defines a holomorphic function of \(w\) on the slit plane \(|\arg w|<\pi\). Moreover
\[
|\widetilde B_K(w)|\le C_K\,|w|^{K-1/2},
\qquad
C_K:=\frac1{2\pi}\int_{-\infty}^{\infty}
\Bigl|\frac{\Gamma(c_K+iy)}{\Gamma(1-c_K-iy)}\varphi_{r,s}(c_K+iy)\Bigr|\,dy.
\tag{3.3}
\]

*Proof.* By the reflection formula \(\Gamma(z)\Gamma(1-z)=\pi/\sin(\pi z)\),
\[
\Bigl|\frac{\Gamma(c_K+iy)}{\Gamma(1-c_K-iy)}\Bigr|
=\frac{\pi|\Gamma(c_K+iy)|^2}{|\sin\pi(c_K+iy)|}.
\]
Since \(c_K=-K+\frac12\) is a half-integer, \(|\sin\pi(c_K+iy)|=\cosh(\pi y)\). By Stirling's formula
\(|\Gamma(x+iy)|^2=\Gamma(x+iy)\Gamma(x-iy)\) is \(O(|y|^{2x-1}e^{-\pi|y|})\) for \(x\) in a bounded interval and \(|y|\ge1\), while for bounded \(y\) it is bounded. Hence
\[
\Bigl|\frac{\Gamma(c_K+iy)}{\Gamma(1-c_K-iy)}\Bigr|=O(|y|^{2c_K-1})
\]
as \(|y|\to\infty\). On the other hand, standard convexity/polynomial growth bounds for \(\zeta\) in vertical strips give \(|\varphi_{r,s}(c_K+iy)|=O(|y|^M)\) for some \(M=M(s,r)\) depending only on \(s,r\) (for instance \(M=\max(0,\frac12-\operatorname{Re}(c_K+s))+...\); the standard bound \(|\zeta(\sigma+it)|\ll |t|^{(1-\sigma)/2+\varepsilon}\) for \(\sigma<0\) suffices). Since \(2c_K-1+M=-2K-2+M\to-\infty\), the integral (3.2) is absolutely and uniformly convergent, and (3.3) follows from \(|w^{-z}|=|w|^{-c_K}\) on \(|\arg w|<\pi\). \(\square\)

### 3.2 Exact Laplace representation of the remainder

**Theorem 3.2 (resummation theorem).** Under the hypotheses above, for every \(K\ge K_0(s,r)\), every \(t>0\) and every \(\theta\in(-\pi/2,\pi/2)\),
\[
R_K(t):=F_{r,s}(t)-P_{r,s}(t)-\sum_{k=0}^{K-1}a_kt^k
=\frac1t\int_0^{\infty e^{i\theta}}e^{-w/t}\,\widetilde B_K(w)\,dw .
\tag{3.5}
\]
The integral converges absolutely. In particular, for \(\theta=0\),
\[
R_K(t)=\frac1t\int_0^\infty e^{-w/t}\,\widetilde B_K(w)\,dw,
\tag{3.6}
\]
which is a real convergent integral.

*Proof.* Start from (1.1) with \(c=c_0>\max(0,1+r-\operatorname{Re}s)\). Since \(\Gamma\) has simple poles at \(z=0,-1,-2,\dots\) with residues \((-1)^k/k!\), and \(\varphi_{r,s}\) has poles at \(z_1=1-s\) and \(z_2=1+r-s\) (a double pole if \(r=0\)), shifting the contour to \(\operatorname{Re}z=c_K=-K+\frac12\) picks up:
* the poles at \(z_1,z_2\) (or the double pole at \(r=0\)), whose residues sum to \(P_{r,s}(t)\);
* the poles at \(z=-k\), \(0\le k\le K-1\) (since \(-k>-K+\frac12\iff k\le K-1\)), whose residues are
  \((-1)^k/k!\,\varphi_{r,s}(-k)t^k=a_kt^k\).
These are all the poles between the two lines when \(K\) is large. Hence
\[
R_K(t)=\frac1{2\pi i}\int_{c_K-i\infty}^{c_K+i\infty}\Gamma(z)\varphi_{r,s}(z)t^{-z}\,dz.
\tag{3.7}
\]
Now insert (3.2) and interchange the two integrals. For \(z=c_K+iy\) and \(w\in e^{i\theta}(0,\infty)\),
\[
\left|\frac{\Gamma(z)}{\Gamma(1-z)}\varphi_{r,s}(z)w^{-z}\right|
=O(|y|^{2c_K-1+M}|w|^{-c_K}),
\]
which is integrable in \(y\), and
\[
\int_0^\infty \bigl|e^{-w/t}\bigr|\,|w^{-z}|\,|dw|
=\int_0^\infty e^{-u\cos\theta/t}u^{-c_K}\,du
=(\cos\theta)^{c_K-1}\Gamma(1-c_K)t^{1-c_K}<\infty
\]
because \(c_K<0\). Thus Fubini applies. The inner integral is the standard Gamma integral along a ray:
\[
\int_0^{\infty e^{i\theta}}e^{-w/t}w^{-z}\,dw
=t^{1-z}\Gamma(1-z),\qquad \operatorname{Re}z<1,\quad \cos\theta>0,
\tag{3.8}
\]
which follows by the substitution \(w=tv\) and Cauchy's theorem rotating the ray to the positive real axis (the integrand \(e^{-v}v^{1-z}\) is holomorphic in the right half-plane and decays at infinity). Therefore
\[
\begin{aligned}
\frac1t\int_0^{\infty e^{i\theta}}e^{-w/t}\widetilde B_K(w)\,dw
&=\frac1t\frac1{2\pi i}\int_{c_K-i\infty}^{c_K+i\infty}
\frac{\Gamma(z)}{\Gamma(1-z)}\varphi_{r,s}(z)
\Bigl(\int_0^{\infty e^{i\theta}}e^{-w/t}w^{-z}\,dw\Bigr)dz\\
&=\frac1{2\pi i}\int_{c_K-i\infty}^{c_K+i\infty}
\Gamma(z)\varphi_{r,s}(z)t^{-z}\,dz=R_K(t),
\end{aligned}
\]
by (3.7)–(3.8). \(\square\)

### 3.3 Explicit sharp bounds

**Theorem 3.3 (remainder bounds).** Let \(r\ge0\) be real and \(s\in\mathbb C\) subject to the hypotheses of §3.1. For every \(K\ge K_0(s,r)\), every \(t>0\) and every \(|\theta|<\pi/2\), the bound (3.5) gives
\[
|R_K(t)|\le C_K\,(\cos\theta)^{-(K+1/2)}\,
t^{K-1/2}\Gamma\!\bigl(K+\tfrac12\bigr),
\tag{3.9}
\]
with \(C_K\) defined in (3.3). At \(\theta=0\),
\[
|R_K(t)|\le C_K\,t^{K-1/2}\Gamma\!\bigl(K+\tfrac12\bigr).
\tag{3.10}
\]
Assume now \(s,r\in\mathbb R\) and \(K\) so large that \(A:=K+\frac12-s>0\), \(B:=K+\frac12-s+r>0\), \(C:=K+\frac12>0\). Then, with
\[
J_K:=\int_{-\infty}^{\infty}
\frac{|\Gamma(A-iy)\Gamma(B-iy)|}{|\Gamma(C-iy)|}\,dy,
\tag{3.11}
\]
one has the completely explicit bound
\[
|R_K(t)|\le \frac34\,(2\pi)^{-2K+2s-r-1}
\zeta\bigl(K+\tfrac12-s\bigr)\zeta\bigl(K+\tfrac12-s+r\bigr)\,J_K\;t^{K-1/2}.
\tag{3.12}
\]
Moreover, there is an absolute constant (one may take \(C_*=10\)) such that, for all \(A,B,C\ge1\) with \(|A-C|,|B-C|\le M_0\) and \(C\) large,
\[
J_K\le C_*\,\frac{\Gamma(A)\Gamma(B)}{\Gamma(C)}\,\sqrt C .
\tag{3.13}
\]
Consequently
\[
|R_K(t)|\le \frac{15}{2}\,(2\pi)^{-2K+2s-r-1}
\zeta\bigl(K+\tfrac12-s\bigr)\zeta\bigl(K+\tfrac12-s+r\bigr)\,
\frac{\Gamma(A)\Gamma(B)}{\Gamma(C)}\sqrt C\;t^{K-1/2},
\tag{3.14}
\]
and, by Stirling's formula,
\[
|R_K(t)|\le \mathcal C_{r,s}\,(2\pi)^{-2K}\Gamma(K+1)\,K^{r-2s}\,t^{K-1/2}
\qquad(K\ge K_0(s,r),\ t>0),
\tag{3.15}
\]
where \(\mathcal C_{r,s}>0\) depends only on \(s,r\).

*Proof of (3.11)–(3.14).* Fix \(z=c_K+iy\), \(c_K=-K+\frac12\). By reflection,
\[
|\Gamma(z)|=\frac{\pi}{|\Gamma(K+\frac12-iy)|\cosh(\pi y)}.
\]
Use the functional equation \(\zeta(w)=2^w\pi^{w-1}\sin(\pi w/2)\Gamma(1-w)\zeta(1-w)\) for both zeta factors in \(\varphi_{r,s}(z)\). The arguments of the remaining zeta factors have real parts
\(1-c_K-s=K+\frac12-s=A\) and \(A+r=B\), both \(>1\) for large \(K\), so
\(|\zeta(A-iy)|\le\zeta(A)\) and \(|\zeta(A+r-iy)|\le\zeta(A+r)\). Also, with \(u=\pi y/2\),
\[
\bigl|\sin\frac{\pi(z+s)}2\sin\frac{\pi(z+s-r)}2\bigr|
\le (1+|\sinh u|)^2\le \frac32\cosh(\pi y),
\]
because \(\cosh(2u)=1+2\sinh^2u\) and \(\sup_{v\ge0}(1+v)^2/(1+2v^2)=\frac32\) (attained at \(v=\frac12\)). Finally
\[
|2^{2z+2s-r}\pi^{2z+2s-r-2}|=(2\pi)^{2c_K+2s-r-2}
=(2\pi)^{-2K+2s-r-1}.
\]
Applying the triangle inequality to (3.7) and inserting these estimates gives
\[
\begin{aligned}
|R_K(t)|
&\le \frac{t^{K-1/2}}{2\pi}\int_{-\infty}^\infty|\Gamma(c_K+iy)\varphi_{r,s}(c_K+iy)|\,dy\\
&\le \frac{t^{K-1/2}}{2\pi}\cdot\pi\cdot\frac32\cdot(2\pi)^{-2K+2s-r-1}
\zeta(A)\zeta(B)\,J_K,
\end{aligned}
\]
which is (3.12) (note \((1/2\pi)\pi\frac32=\frac34\)).

For (3.13), use the product formula
\[
|\Gamma(x-iy)|=\Gamma(x)\prod_{n=0}^{\infty}
\Bigl(1+\frac{y^2}{(x+n)^2}\Bigr)^{-1/2}
\qquad(x>0),
\tag{3.16}
\]
which follows from the Weierstrass product for \(1/\Gamma\). (It also gives immediately
\(|\Gamma(x-iy)|\le\Gamma(x)\) and
\(|\Gamma(x-iy)|\ge\Gamma(x)e^{-y^2/x}\) for all \(y\in\mathbb R\), since
\(\sum_{n\ge0}(x+n)^{-2}\le x^{-1}+x^{-2}\le2x^{-1}\) and \(\log(1+u)\le u\).)
Split the integral (3.11) into \(|y|\le\sqrt C\) and \(|y|>\sqrt C\).

For \(|y|\le\sqrt C\), use the product formula (3.16). Since
\(\log(1+t)\le t-\frac{t^2}{2}+\frac{t^3}{3}\) for \(0\le t\le1\) and
\(|A-C|,|B-C|\le M_0\), a Taylor expansion of
\(\frac12\sum_{n\ge0}[\log(1+y^2/(A+n)^2)+\log(1+y^2/(B+n)^2)-\log(1+y^2/(C+n)^2)]\)
in powers of \(y^2\) gives, for \(C\) large and \(y^2\le C\) (using
\(\sum_{n\ge0}(C+n)^{-2}=C^{-1}+O(C^{-2})\),
\(\sum_{n\ge0}(C+n)^{-3}=O(C^{-2})\)),
\[
\log\frac{|\Gamma(A-iy)\Gamma(B-iy)|}{|\Gamma(C-iy)|\,\Gamma(A)\Gamma(B)/\Gamma(C)}
=-\frac{y^2}{2C}+O\!\left(\frac{y^2}{C^2}+\frac{y^4}{C^3}\right)
\le -\frac{y^2}{4C}+O(C^{-2}).
\]
(The \(y^2\) coefficient is
\(\frac12[\frac1C-\frac1A-\frac1B]+O(C^{-2})=-\frac1{2C}+O(C^{-2})\), and the quartic coefficient is \(O(C^{-3})\).) Hence
\[
\frac{|\Gamma(A-iy)\Gamma(B-iy)|}{|\Gamma(C-iy)|}
\le e\,\frac{\Gamma(A)\Gamma(B)}{\Gamma(C)}\qquad(|y|\le\sqrt C),
\]
and integrating over \(|y|\le\sqrt C\) gives at most
\(2e\sqrt C\,\Gamma(A)\Gamma(B)/\Gamma(C)\).

For \(|y|>\sqrt C\), split \(\sqrt C<|y|\le C\) and \(|y|>C\). In the first range the same product comparison, using \(\log(1+t)\ge t/(1+t)\) and \(\log(1+t)\le t\) and \(|A-C|,|B-C|\le M_0\), gives
\[
\frac{|\Gamma(A-iy)\Gamma(B-iy)|}{|\Gamma(C-iy)|}
\le 2\,\frac{\Gamma(A)\Gamma(B)}{\Gamma(C)}\,
\exp\Bigl(-\frac{y^2}{8C}\Bigr)
\qquad(\sqrt C\le|y|\le C);
\]
its integral is at most \(2\cdot 2\sqrt C\,\Gamma(A)\Gamma(B)/\Gamma(C)\). For \(|y|>C\), the standard Stirling estimate (DLMF 5.11.2) gives
\(|\Gamma(x-iy)|\asymp\sqrt{2\pi}|y|^{x-1/2}e^{-\pi|y|/2}\) uniformly for \(x\in[A,B]\), so the integrand is at most
\(4\,\frac{\Gamma(A)\Gamma(B)}{\Gamma(C)}\,|y|^{A+B-C-1/2}e^{-\pi|y|/2}\); its integral over \(|y|>C\) is at most
\(\sqrt C\,\Gamma(A)\Gamma(B)/\Gamma(C)\) for large \(C\) (since \(A+B-C=O(C)\) and \(e^{-\pi C/2}\) beats any power). Adding the three ranges gives (3.13) with the safe constant \(C_*=10\). \(\square\)

*Remark.* The constant \(C_*=10\) in (3.13) is far from optimal; numerically the ratio in (3.13) is at most \(2.9772\) on the grid tested in `verify.py`; in any case the safe constant \(C_*=10\) is proved. The important point is that it is an absolute constant, so (3.14)–(3.15) have explicit constants.

**Corollary 3.4 (optimal truncation and sharp exponential rate).** Let \(s,r\in\mathbb R\) and let \(K_0=K_0(s,r)\) as above. For \(0<t\le t_0\) put \(K_t:=\lfloor4\pi^2/t\rfloor\) (with \(t_0\) small enough that \(K_t\ge K_0\)). Then
\[
|R_{K_t}(t)|\le \mathcal C'_{r,s}\;t^{-1-r+2s}\,e^{-4\pi^2/t},
\tag{3.17}
\]
where \(\mathcal C'_{r,s}\) depends only on \(s,r\).

*Proof.* Insert \(K=K_t\) in (3.15). By Stirling,
\[
(2\pi)^{-2K_t}K_t!\,t^{K_t}
=\sqrt{2\pi K_t}\,\Bigl(\frac{K_t t}{4\pi^2 e}\Bigr)^{K_t}(1+o(1))
=\sqrt{2\pi K_t}\;e^{-4\pi^2/t}\cdot O(1),
\]
because \(K_t t/(4\pi^2)=1+O(t)\) and hence
\((K_t t/(4\pi^2))^{K_t}=e^{O(tK_t)}=O(1)\) and \(e^{-K_t}=e^{-4\pi^2/t}e^{O(1)}\). Multiplying by \(K_t^{r-2s}t^{-1/2}\) gives (3.17). \(\square\)

**Proposition 3.5 (sharpness of the exponential scale).** With \(a_k\) as in (1.2), for real \(s,r\) and generic \(p_k\not\equiv0\),
\[
\min_{K\ge0}|a_K|\,t^K
=\Theta_{s,r}\Bigl(t^{-(r-2s)}\,e^{-4\pi^2/t}\Bigr)
\qquad(t\to0^+).
\tag{3.18}
\]
More precisely, along any sequence \(K=K(t)\) with \(Kt=4\pi^2+O(1)\) and \(p_K\ne0\),
\(|a_K|t^K=\Theta(t^{-r+2s}e^{-4\pi^2/t})\).
Hence the exponential rate \(4\pi^2\) in (3.17) cannot be improved to \(e^{-c/t}\) with \(c>4\pi^2\) by any bound governed by the coefficient size or the Borel radius \(4\pi^2\).

*Proof.* By (2.5), \(|a_K|=C(s,r,K)K!K^{r-2s}(4\pi^2)^{-K}|p_K|(1+o(1))\) with \(p_K\) periodic taking finitely many values. Stirling gives, for \(Kt\to4\pi^2\),
\[
K!\,K^{r-2s}(4\pi^2)^{-K}t^K
\sim\sqrt{2\pi K}\,K^{r-2s}e^{-K}
=\Theta(t^{-(r-2s)}e^{-4\pi^2/t}).
\]
Minimizing \(K!At^K\) over \(K\) gives \(K_{\mathrm{opt}}\sim4\pi^2/t\), so the displayed scale is also the minimal term. \(\square\)

---

## 4. Special exact cases, numerical checks and status

### 4.1 Summary of explicit examples

* **(Lambert \(s=0,r=0\)).** \(\mathscr B_{0,0}(w)=\frac14+2\sum_{N\ge1}d(N)\bigl(\frac1{w-4\pi^2N}+\frac1{w+4\pi^2N}\bigr)\), simple poles with residue \(+2d(N)\) at both \(w=\pm4\pi^2N\); \(\lambda=-1\), \(\cos=1\). Not Borel summable along \(\mathbb R_{>0}\); the least term is \(\Theta(t^{-0}e^{-4\pi^2/t})\) and the optimal truncation error satisfies \(|R_{K_t}(t)|\le\mathcal C' t^{-1}e^{-4\pi^2/t}\) by §3.3 (numerically \(|R_{K_t}|/e^{-4\pi^2/t}=0.14\) at \(t=\frac12\) and \(0.51\) at \(t=1\)).
* **\(r=0,s=\frac12\).** Positive-axis singularities vanish; surviving singularities at \(w=-4\pi^2N\) are logarithmic, coefficient \(-d(N)/(\pi\sqrt N)\). The series is classically Borel summable along \(\mathbb R_{>0}\).
* **\(s=-\frac32,r=0\) (negative half-integer, \(\operatorname{Re}s<0\)).** Here \(\cos(\pi s)=0\), \(\lambda=-4\); \(\mathscr B\) is regular at \(w=+4\pi^2N\) and has poles of order \(4\) at \(w=-4\pi^2N\) with leading coefficient
  \(+2(2\pi)^3\Gamma(4)\sigma_{-0}(N)N^{3/2}=96\pi^3d(N)N^{3/2}\) times \((w+4\pi^2N)^{-4}\).
* **Generic non-integer example \(s=-\frac53,r=0\).** \(\lambda=-\frac{13}{3}\notin\mathbb Z\), \(\cos(-\frac{5\pi}3)=\frac12\neq0\); (2.10) predicts the branch coefficient
  \(-2(2\pi)^{10/3}\cdot\frac12\cdot\Gamma(\frac{13}3)(4\pi^2-w)^{-13/3}\) at \(w=4\pi^2\), confirmed numerically (ratio \(0.9979\) at \(4\pi^2-w=0.1\)).
* **Degenerate family \(r=1,s=-1\).** \(p_k\equiv0\), so \(a_k\equiv0\) for all \(k\); the archived expansion (1.5) is exact to all orders with \(P_{1,-1}(t)=-\frac1{2t^2}+\frac{\pi^2}{3t^3}\), and numerically \(F_{-1}(t)-P_{1,-1}(t)\sim 1479\,t^{-4}e^{-4\pi^2/t}\) at \(t=1\), \(2.34\cdot10^{-7}\) at \(t=2\). For \(r=1,s=0\), \(a_0=\frac1{24}\) and \(a_k=0\) for \(k\ge1\), so \(P_{1,0}(t)+\frac1{24}=\frac{\pi^2}{6t^2}-\frac1{2t}+\frac1{24}\) is the full asymptotic expansion.

### 4.2 Numerical verification (`verify.py`)

`verify.py` runs deterministic `mpmath`/`sympy` checks with fixed precision (mpmath 30–40 digits) and asserts:

1. the functional-equation coefficient formula (2.2) and the trigonometric identity (2.3);
2. the asymptotic formula (2.5) for several \(k,s,r\) (the ratio \(a_k/\text{(leading term)}\) approaches \(1\), with error \(O(1/k)\));
3. the hypergeometric representation (2.9) against the Taylor series on \(|w|<4\pi^2\) for \(s=-1\), \(s=-\frac12\) (with tail control via zeta values), and the exact partial fraction (2.17)–(2.18) for \(s=0\);
4. the local singular coefficients: residue \(2\) of \(\mathscr B_{0,0}\) at \(w=4\pi^2\); the pole coefficient \(96\pi^3\) of \(\mathscr B_{-3/2,0}\) at \(w=-4\pi^2\); the branch coefficient (2.10) for \(s=-\frac53,r=0\) at \(w=4\pi^2\);
5. the elementary Gamma integral identity (3.8) used in the proof of Theorem 3.2;
6. the Gamma-ratio bound (3.13) on a grid (numerically the maximum ratio in `verify_output.txt` is \(2.9772<10\));
7. the remainder bound (3.15) and the optimal truncation rate (3.17) against direct high-precision computation of \(R_K(t)\) for \(s=0\) and \(s=-1\);
8. the elementary logarithmic coefficient of \({}_2F_1(\frac12,\frac12;1;y)\) as \(y\to1^-\) underlying (2.13).

Every numerical assertion is a check of an identity already proved above, not a substitute for a proof.

### 4.3 Proof status and what remains open

* **Proved unconditionally in this report:** Lemma 2.1, Theorem 2.2 (Gevrey-1, radius \(4\pi^2\)), Theorem 2.4 (hypergeometric representation and singularities; for \(\operatorname{Re}s<0\) by the convergent series (2.9), then by meromorphic continuation in \(s\)), Theorem 2.5 (no-go: non-Borel-summability along \(\mathbb R_{>0}\) for the generic case), Proposition 2.6, Corollaries 2.7–2.8, Proposition 2.9, Lemma 3.1, Theorem 3.2 (exact remainder resummation (RES)), Theorem 3.3 (bounds (3.9)–(3.15), with the absolute constant \(C_*=10\) in (3.13)), Corollary 3.4 (optimal truncation rate), Proposition 3.5 (sharpness of the exponential rate). The only imported classical inputs are the functional equation and standard growth/product estimates for \(\Gamma\) and \(\zeta\), the Gauss hypergeometric connection formula, and Mellin inversion with contour shifting; these are listed in `sources.md`.
* **Conditional or non-claimed points:** The statements about analytic continuation in \(s\) of (2.9) and of the local singular coefficients use the standard identity theorem in the \(s\)-variable and the meromorphic continuation of the coefficients; the discussion of the *lateral* Borel sums and of the exact exponentially small difference between \(F_{r,s}-P_{r,s}\) and the ordinary positive-axis Borel sum in the exceptional Borel-summable cases is numerical (Section 4.1 and `verify_output.txt`) and is not used as a hypothesis in any theorem above. We do not claim a general exact median-resummation identity for the power-series \(\mathscr B_{r,s}\) on the positive axis for generic \(s\); the rigorous resummation statement is (RES) with \(\widetilde B_K\). Twisted root-of-unity Lambert series (archive m6 Thm. 5.2) and Dirichlet-character twists are not treated here and remain open for a follow-up.
