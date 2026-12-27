# Parity-twisted fractional Lambert series: exact dilation identity, Borel singularities, and the resonant Stokes jump

**Member:** `m8` (swarm `smy5a3jpa`, direction `d4`).
**Status:** unconditional under the archived results quoted in §1. No literature-priority claim is made. All numerical statements in `verify_output.txt` are corroborative checks of identities proved below.

---

## 0. Summary of the result

Let \(r\ge 0\) be real and \(s\in\mathbb C\). Put
\[
L_r(t):=\sum_{N\ge1}\sigma_r(N)e^{-Nt},\qquad
F_{r,s}(t):=(I^sL_r)(t)=\sum_{N\ge1}\sigma_r(N)N^{-s}e^{-Nt},
\]
and introduce their parity-twisted (\(\omega=-1\)) counterparts
\[
L_r^-(t):=\sum_{N\ge1}(-1)^N\sigma_r(N)e^{-Nt},\qquad
F_{r,s}^-(t):=(I^sL_r^-)(t)=\sum_{N\ge1}(-1)^N\sigma_r(N)N^{-s}e^{-Nt}.
\]
Here \(I^s\) is the right-sided Weyl fractional integral of archived Volume I `m6` (Theorem 1.1 there), so \(I^s(e^{-Nt})=N^{-s}e^{-Nt}\) and \(F_{r,s}^-\) is entire in \(s\) for fixed \(t>0\). This report settles the \(\omega=-1\) root-of-unity case of the Borel/Stokes programme that archive `swarm_smy4wuytj_m6` §4.3 and `swarm_smy591bsg_m6` §8 explicitly left open.

**Theorem A (exact dilation identity).** For every real \(r\ge0\), every \(s\in\mathbb C\), and every \(t>0\),
\[
\boxed{\;
F_{r,s}^-(t)
= -F_{r,s}(t)+2(1+2^r)2^{-s}F_{r,s}(2t)
  -2^{r+1}2^{-2s}F_{r,s}(4t).
\;}
\tag{A}
\]
In particular, for \(r=s=0\),
\[
L_0^-(t)=-L_0(t)+4L_0(2t)-2L_0(4t).
\tag{A$_{0}$}
\]

**Theorem B (Borel transform and singularities at arbitrary fractional order).** Let \(r\ge0\) be real and \(s\in\mathbb C\) satisfy the non-resonance hypotheses
\[
s\notin\mathbb Z_{\ge1},\qquad s-r\notin\mathbb Z_{\ge1},\qquad
s\notin 1+r+\mathbb Z_{\ge0},
\tag{B0}
\]
and assume \(p_k:=(-1)^k\cos(\pi r/2)-\cos(\pi s-\pi r/2)\) is not identically zero. Let \(a_k\) be the archived coefficients of the asymptotic power series of \(F_{r,s}\) (quoted in (1.3)), and put
\[
a_k^-:=\frac{(-1)^k}{k!}\,D_r^-(s-k),\qquad
D_r^-(w):=\sum_{N\ge1}(-1)^N\sigma_r(N)N^{-w},
\]
where the Dirichlet series converges absolutely for \(\operatorname{Re}w>1+r\) and extends meromorphically by (2.1). Define the Borel transforms
\[
\mathscr B_{r,s}(w):=\sum_{k\ge0}\frac{a_k}{k!}w^k,\qquad
\mathscr B_{r,s}^-(w):=\sum_{k\ge0}\frac{a_k^-}{k!}w^k.
\]
Then
\[
\boxed{\;
\mathscr B_{r,s}^-(w)
=-\mathscr B_{r,s}(w)
+C_2\,\mathscr B_{r,s}(2w)+C_4\,\mathscr B_{r,s}(4w),
\;}
\tag{B1}
\]
where
\[
C_2:=2(1+2^r)2^{-s},\qquad C_4:=-2^{r+1}2^{-2s}.
\]
Moreover:
1. (**Radius and Gevrey class.**)
   \[
   \limsup_{k\to\infty}\left|\frac{a_k^-}{k!}\right|^{1/k}=\frac1{\pi^2},
   \tag{B2}
   \]
   so \(\mathscr B_{r,s}^-\) has radius of convergence exactly \(\pi^2\), and \(\sum a_k^-t^k\) is Gevrey-1 of type \(1/\pi^2\).
2. (**Local singularities.**) Put \(\lambda:=2s-r-1\). If \(\lambda\notin\mathbb Z_{\ge0}\), then in a slit neighbourhood of \(w=+\pi^2n\) (\(n\ge1\)) one has
   \[
   \mathscr B_{r,s}^-(w)
   =-2(2\pi)^{r-2s}\cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr)
     \Gamma(r+1-2s)\,
     S_n\,(\pi^2n-w)^{\lambda}
     \bigl(1+O(|\pi^2n-w|)\bigr)
     +\text{(holomorphic)},
   \tag{B3}
   \]
   and near \(w=-\pi^2n\)
   \[
   \mathscr B_{r,s}^-(w)
   =+2(2\pi)^{r-2s}\cos\!\Bigl(\frac{\pi r}{2}\Bigr)
     \Gamma(r+1-2s)\,
     S_n\,(w+\pi^2n)^{\lambda}
     \bigl(1+O(|w+\pi^2n|)\bigr)
     +\text{(holomorphic)},
   \tag{B4}
   \]
   with the same finite sum
   \[
   S_n:=\sum_{\substack{c\in\{1,2,4\}\\ 4\mid cn}}
   C_c\,c^\lambda\,\sigma_{-r}\!\Bigl(\frac{cn}{4}\Bigr)
   \Bigl(\frac{cn}{4}\Bigr)^{r-s},
   \qquad C_1:=-1.
   \tag{B5}
   \]
   Equations (B3)–(B4) describe the leading singular coefficient: when \(S_n\neq0\) they give the full leading local behaviour with the indicated holomorphic remainder; if \(S_n=0\) the displayed leading term vanishes and only a weaker singularity may remain. At the nearest singularities \(n=1\), \(S_1=C_4 4^\lambda=-2^\lambda\neq0\), so
   \[
   \mathscr B_{r,s}^-(w)
   =2^{\lambda+1}(2\pi)^{r-2s}\cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr)
     \Gamma(r+1-2s)\,(\pi^2-w)^{\lambda}
     \bigl(1+O(|\pi^2-w|)\bigr)
   +\text{(holomorphic)}
   \tag{B6}
   \]
   as \(w\to\pi^2\).
3. (**Sharp non-summability threshold.**) If
   \[
   \cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr)\neq0
   \quad\text{and}\quad 2s-r-1\notin\mathbb Z_{\ge0},
   \tag{B7}
   \]
   then the coefficient (B6) is nonzero, so \(\mathscr B_{r,s}^-\) has a non-removable branch point (or pole when \(\lambda\in\mathbb Z_{<0}\)) at \(w=\pi^2\). In particular it cannot be analytically continued along the positive real ray past \(\pi^2\), and the asymptotic series \(\sum a_k^-t^k\) is **not Borel summable along \(\mathbb R_{>0}\)**.
4. (**Exceptional Borel-summable family.**) If \(\cos(\pi s-\pi r/2)=0\) and \(\operatorname{Re}s<0\), all positive-axis singularities disappear from each scaled archived transform; \(\mathscr B_{r,s}^-\) continues holomorphically across \((0,\infty)\) and satisfies \(\mathscr B_{r,s}^-(w)=O(|w|^{\operatorname{Re}s}(\log|w|)^2)\) along that ray. Hence the asymptotic series **is** classically Borel summable along \(\mathbb R_{>0}\) for every \(t>0\).
5. (**Degenerate case.**) If \(p_k\equiv0\) (equivalently \(r\) is an odd integer and \(s\in\mathbb Z\)), the archived series degenerates: for \(s\in\mathbb Z_{\le-1}\) one has \(\mathscr B_{r,s}^-\equiv0\), while for \(s=0\) it reduces to the constant \(a_0^-=\zeta(0)\zeta(-r)\). These cases are not covered by (B2).

**Theorem C (exact median resummation and Stokes jump at \(r=s=0\)).** Let
\[
d(N)=\sigma_0(N)=\sum_{n\mid N}1,\qquad
L(t):=L_0(t),\qquad L^-(t):=L_0^-(t):=\sum_{N\ge1}(-1)^Nd(N)e^{-Nt},
\]
and put
\[
P(t):=\frac1t\Bigl(\log\frac1t+\gamma\Bigr),\qquad
P^-(t):=\frac1t\Bigl(\frac12\log\frac1t+\frac{\gamma}{2}-\log2\Bigr).
\tag{C1}
\]
Let \(B(w)\) be the archived Borel transform of \(L(t)-P(t)\) from Proposition 2.9 of archive `swarm_smy4wuytj_m6`:
\[
B(w)=\frac14+2\sum_{N\ge1}d(N)\Bigl(\frac1{w-4\pi^2N}+\frac1{w+4\pi^2N}\Bigr).
\tag{C2}
\]
Then:
1. \(\displaystyle L^-(t)=P^-(t)+\frac14+\frac{t}{144}+O(t^2)\) as \(t\to0^+\), and
   \[
   \boxed{\;
   \mathscr B^-(w):=\mathscr B_{0,0}^-(w)
   =-B(w)+4B(2w)-2B(4w)
   =\frac14+\sum_{n=1}^{\infty}(-1)^n d(n)
   \Bigl(\frac1{w-\pi^2n}+\frac1{w+\pi^2n}\Bigr).
   \;}
   \tag{C3}
   \]
   The series converges absolutely and locally uniformly off the poles. Thus \(\mathscr B^-\) is meromorphic in \(\mathbb C\), has simple poles exactly at \(w=\pm\pi^2n\) with residues
   \[
   \operatorname*{Res}_{w=\pm\pi^2n}\mathscr B^-(w)=(-1)^n d(n),
   \tag{C4}
   \]
   and has radius of convergence \(\pi^2\).
2. For every \(t>0\) define the lateral Borel sums
   \[
   S_\pm^-(t):=\lim_{\varepsilon\downarrow0}\frac1t
   \int_0^{\infty e^{\pm i\varepsilon}}e^{-w/t}\mathscr B^-(w)\,dw .
   \]
   Both limits exist, and
   \[
   \boxed{\;
   S_\pm^-(t)=L^-(t)-P^-(t)\mp
   \frac{\pi i}{t}\,L^-\!\Bigl(\frac{\pi^2}{t}\Bigr).
   \;}
   \tag{C5}
   \]
   Consequently their median and jump are
   \[
   \frac{S_+^-(t)+S_-^-(t)}2=L^-(t)-P^-(t),\qquad
   S_+^-(t)-S_-^-(t)=-\frac{2\pi i}{t}\,L^-\!\Bigl(\frac{\pi^2}{t}\Bigr).
   \tag{C6}
   \]
   Equivalently, using \(L^-(x)=-L(x)+4L(2x)-2L(4x)\),
   \[
   S_+^-(t)-S_-^-(t)
   =\frac{2\pi i}{t}\left[L\!\Bigl(\frac{\pi^2}{t}\Bigr)
   -4L\!\Bigl(\frac{2\pi^2}{t}\Bigr)
   +2L\!\Bigl(\frac{4\pi^2}{t}\Bigr)\right].
   \tag{C7}
   \]
3. The jump is exponentially small as \(t\to0^+\) and is nonzero for all sufficiently small \(t>0\):
   \[
   S_+^-(t)-S_-^-(t)
   =\frac{2\pi i}{t}\,e^{-\pi^2/t}\bigl(1+O(e^{-\pi^2/t})\bigr).
   \tag{C8}
   \]
   The exact median identity also reads
   \[
   \boxed{\;
   L^-(t)-P^-(t)=\frac14+\frac1t\sum_{n=1}^{\infty}(-1)^n d(n)\,
   f\!\Bigl(\frac{\pi^2n}{t}\Bigr),
   \;}
   \tag{C9}
   \]
   where \(f(z)=e^zE_1(z)-e^{-z}\operatorname{Ei}(z)\) is the archived kernel of `swarm_smy57ytle_m5`.
4. Unlike the untwisted case, the jump is not sign-definite for all \(t>0\): there exists \(t_0>0\) at which it vanishes.

No statement about general roots of unity \(\omega\notin\{\pm1\}\), general Dirichlet characters, or quantum modularity is made here; see §6.

---

## 1. Imported archived facts

We use the following results from the accepted archive; they are quoted here and not re-proved.

### 1.1 Volume I archive m6 (`swarm_smy4v4gqj_m6`)

From `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m6/report.md`:

* **Weyl calculus.** Theorem 1.1: \(I^s(e^{-Nt})=N^{-s}e^{-Nt}\), and for \(f(t)=\sum a_Ne^{-Nt}\) in the stated growth class, \(I^sf(t)=\sum a_NN^{-s}e^{-Nt}\) is the unique entire-in-\(s\) continuation of the right-sided Weyl integral. Since \(|\sigma_r(N)|\le N^rd(N)=O_\varepsilon(N^{r+\varepsilon})\), both \(L_r\) and \(L_r^-=\sum(-1)^N\sigma_r(N)e^{-Nt}\) belong to that class, and
  \[
  F_{r,s}(t)=\sum_{N\ge1}\sigma_r(N)N^{-s}e^{-Nt},\qquad
  F_{r,s}^-(t)=\sum_{N\ge1}(-1)^N\sigma_r(N)N^{-s}e^{-Nt}.
  \tag{1.1}
  \]
* **Mellin transform.** Theorem 2.1: for \(\operatorname{Re}z>\max(0,1+r-\operatorname{Re}s)\),
  \[
  \int_0^\infty t^{z-1}F_{r,s}(t)\,dt
  =\Gamma(z)\zeta(z+s)\zeta(z+s-r).
  \tag{1.2}
  \]
* **Cusp expansion.** Theorems 3.1 and 3.4 and Remark 3.5(iii): under the non-resonance hypotheses (B0), for every \(N\ge1\),
  \[
  F_{r,s}(t)=P_{r,s}(t)+\sum_{k=0}^{N-1}a_kt^k+O(t^N)
  \qquad(t\to0^+),
  \tag{1.3}
  \]
  where
  \[
  a_k=\frac{(-1)^k}{k!}\,\zeta(s-k)\zeta(s-k-r),
  \tag{1.4}
  \]
  and \(P_{r,s}\) is the sum of the two residue terms (or the double-pole term when \(r=0\); explicitly (1.3)–(1.4) of archive `swarm_smy4wuytj_m6`). For \(r=s=0\),
  \[
  P_{0,0}(t)=P(t)=\frac1t\Bigl(\log\frac1t+\gamma\Bigr).
  \tag{1.5}
  \]

### 1.2 Volume II archive m6 (`swarm_smy4wuytj_m6`)

From `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m6/report.md`:

* **(1.3) and (1.4)** there give the explicit \(P_{r,s}\) used in (1.3)-(1.4) above.
* **Theorem 2.2, formula (2.6).** With
  \[
  p_k:=(-1)^k\cos\!\Bigl(\frac{\pi r}{2}\Bigr)
       -\cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr),
  \tag{1.6}
  \]
  as \(k\to\infty\) along any subsequence on which \(p_k\neq0\),
  \[
  \frac{a_k}{k!}
  =2(2\pi)^{2s-r-2}(2\pi)^{-2k}\,k^{r-2s}\,p_k\bigl(1+O(1/k)\bigr).
  \tag{1.7}
  \]
* **Theorem 2.4, formulas (2.9), (2.10), (2.10\('\)).** For \(\operatorname{Re}s<0\) the series
  \[
  \mathscr B_{r,s}(w)
  =2(2\pi)^{2s-r-2}\Gamma(a)\Gamma(b)
  \sum_{N=1}^\infty \sigma_{-r}(N)N^{s-1}
  \Bigl[
  \cos\frac{\pi r}{2}\;{}_2F_1\!\Bigl(a,b;1;-\frac{w}{4\pi^2N}\Bigr)
  -\cos\Bigl(\pi s-\frac{\pi r}{2}\Bigr)\,
  {}_2F_1\!\Bigl(a,b;1;\frac{w}{4\pi^2N}\Bigr)
  \Bigr]
  \tag{1.8}
  \]
  with \(a=1-s\), \(b=1-s+r\), represents the analytic continuation of the Borel transform and continues it to \(\mathbb C\setminus\{\pm4\pi^2N:N\ge1\}\) (multivalued). Set \(\lambda=2s-r-1\). If \(\lambda\notin\mathbb Z_{\ge0}\), then as \(w\to4\pi^2N\),
  \[
  \mathscr B_{r,s}(w)
  =-2(2\pi)^{r-2s}\cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr)
  \Gamma(r+1-2s)\,\sigma_{-r}(N)N^{r-s}\,
  (4\pi^2N-w)^{\lambda}\bigl(1+O(|4\pi^2N-w|)\bigr)
  +\text{(analytic)},
  \tag{1.9}
  \]
  and as \(w\to-4\pi^2N\),
  \[
  \mathscr B_{r,s}(w)
  =+2(2\pi)^{r-2s}\cos\!\Bigl(\frac{\pi r}{2}\Bigr)
  \Gamma(r+1-2s)\,\sigma_{-r}(N)N^{r-s}\,
  (w+4\pi^2N)^{\lambda}\bigl(1+O(|w+4\pi^2N|)\bigr)
  +\text{(analytic)}.
  \tag{1.10}
  \]
  For our combination the two scaled arguments below are taken in slit neighbourhoods from the left of the real axis; all branches of powers are the principal ones there.
* **Theorem 2.5.** If \(\cos(\pi s-\pi r/2)\neq0\) and \(\lambda\notin\mathbb Z_{\ge0}\), then \(\mathscr B_{r,s}\) has a non-removable singularity with nonzero leading coefficient at every \(4\pi^2N\); in particular it cannot be continued along \([0,\infty)\) past \(4\pi^2\) and the series is not Borel summable along \(\mathbb R_{>0}\).
* **Proposition 2.6.** If \(\operatorname{Re}s<0\) and \(\cos(\pi s-\pi r/2)=0\), the second hypergeometric term in (1.8) is absent; \(\mathscr B_{r,s}\) extends analytically to \(\mathbb C\setminus\{-4\pi^2N:N\ge1\}\) and, along the positive ray, satisfies
  \[
  |\mathscr B_{r,s}(w)|=O\bigl(|w|^{\operatorname{Re}s}(\log|w|)^2\bigr).
  \tag{1.11}
  \]
  Hence the series is Borel summable along \(\mathbb R_{>0}\).
* **Corollary 2.8.** If \(p_k\equiv0\) (equivalently \(r\) is an odd integer and \(s\in\mathbb Z\)) then \(a_k=0\) for all \(k\ge1\); if \(s\in\mathbb Z_{\le-1}\) also \(a_0=0\), so \(\mathscr B_{r,s}\equiv0\), while if \(s=0\) then \(a_0=\zeta(0)\zeta(-r)\neq0\) and \(\mathscr B_{r,s}\equiv a_0\).
* **Proposition 2.9, formula (2.18).** For \(r=s=0\),
  \[
  \mathscr B_{0,0}(w)=B(w)
  =\frac14+2\sum_{N\ge1}d(N)
  \Bigl(\frac1{w-4\pi^2N}+\frac1{w+4\pi^2N}\Bigr),
  \tag{1.12}
  \]
  absolutely locally uniformly off the simple poles \(\pm4\pi^2N\), where the residue is \(2d(N)\).

### 1.3 Volume IV archive m5 (`swarm_smy57ytle_m5`)

From `results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m5/report.md`, Theorem 1, formulas (1.1)–(1.4), with \(L=L_0\) and \(P=P_{0,0}\):

For every \(t>0\),
\[
L(t)-P(t)=\frac14+\frac2t\sum_{N\ge1}d(N)\,
f\!\Bigl(\frac{4\pi^2N}{t}\Bigr),
\qquad f(z)=e^zE_1(z)-e^{-z}\operatorname{Ei}(z),
\tag{1.13}
\]
and the lateral sums
\[
S_\pm^L(t):=\lim_{\varepsilon\downarrow0}\frac1t
\int_0^{\infty e^{\pm i\varepsilon}}e^{-w/t}B(w)\,dw
\tag{1.14}
\]
satisfy
\[
S_\pm^L(t)=L(t)-P(t)\mp\frac{2\pi i}{t}\,L\!\Bigl(\frac{4\pi^2}{t}\Bigr),
\qquad
S_+^L(t)-S_-^L(t)=-\frac{4\pi i}{t}\,L\!\Bigl(\frac{4\pi^2}{t}\Bigr).
\tag{1.15}
\]
Here and below the upper sign in \(S_\pm\) corresponds to the ray \(e^{+i\varepsilon}\) and the upper sign on the left of (1.15) is the \(+\) case, which carries the lower sign in \(\mp\) as displayed in the archive.

### 1.4 What is new

Everything in §2–§4 is new, namely: the exact dilation identity (A); the twisted Dirichlet series formula (2.1) and its consequences for the coefficients \(a_k^-\); the Borel identity (B1), radius (B2), local singularities (B3)–(B6), the threshold (B7), and the stated exceptional/degenerate analysis for the parity twist; and at \(r=s=0\) the explicit partial fraction (C3), residues (C4), lateral sums (C5), jump (C6)–(C8), median series (C9), and the sign-change observation. The untwisted inputs (1.1)–(1.15) are quoted, not reproved.

---

## 2. The parity-twisted Dirichlet series and the dilation identity

### Lemma 2.1 (twisted divisor zeta function)

For real \(r\ge0\) and \(\operatorname{Re}w>1+r\), the series
\[
D_r^-(w):=\sum_{N\ge1}(-1)^N\sigma_r(N)N^{-w}
\]
converges absolutely, and
\[
\boxed{\;
D_r^-(w)=E_r(w)\,\zeta(w)\zeta(w-r),
\qquad
E_r(w):=-1+2(1+2^r)2^{-w}-2^{r+1}2^{-2w}.
\;}
\tag{2.1}
\]
Consequently \(D_r^-\) extends meromorphically to \(\mathbb C\) with at most poles at \(w=1\) and \(w=1+r\).

*Proof.* Absolute convergence follows from \(\sigma_r(N)=\sum_{ab=N}a^r\) and Fubini for \(\operatorname{Re}w>1+r\):
\[
\sum_{N\ge1}\sigma_r(N)N^{-\operatorname{Re}w}
=\zeta(\operatorname{Re}w)\zeta(\operatorname{Re}w-r)<\infty.
\]
To evaluate the series, split \(N\) into odd and even:
\[
D_r^-(w)
=-\sum_{\substack{N\ge1\\N\ \mathrm{odd}}}\sigma_r(N)N^{-w}
 +\sum_{\substack{N\ge1\\N\ \mathrm{even}}}\sigma_r(N)N^{-w}.
\]
Since the full untwisted series is \(\sum_{N\ge1}\sigma_r(N)N^{-w}=\zeta(w)\zeta(w-r)=:G(w)\) and the even part is \(G(w)-\sum_{N\ \mathrm{odd}}\sigma_r(N)N^{-w}\), we obtain
\[
D_r^-(w)=G(w)-2\sum_{\substack{N\ge1\\N\ \mathrm{odd}}}\sigma_r(N)N^{-w}.
\tag{2.2}
\]
Now \(\sigma_r\) is multiplicative; the Euler product at the prime \(2\) is
\[
\sum_{a\ge0}\sigma_r(2^a)2^{-aw}
=\frac1{(1-2^{-w})(1-2^{r-w})}=:\frac1{L_2(w)},
\]
so the odd partial sum equals \(G(w)/L_2(w)=G(w)(1-2^{-w})(1-2^{r-w})\). Substituting into (2.2),
\[
D_r^-(w)=G(w)\Bigl[1-2(1-2^{-w})(1-2^{r-w})\Bigr]
=G(w)\,E_r(w),
\]
and expanding gives \(E_r(w)=-1+2(1+2^r)2^{-w}-2^{r+1}2^{-2w}\). This proves (2.1). \(\square\)

### Lemma 2.2 (an elementary divisor identity)

For every \(n\ge1\),
\[
-d(n)+4\,\mathbf 1_{2\mid n}\,d(n/2)-2\,\mathbf 1_{4\mid n}\,d(n/4)=(-1)^n d(n).
\tag{2.3}
\]
Here the indicator term is read as \(0\) if the divisibility fails.

*Proof.* Write \(n=2^a m\) with \(m\) odd. Then \(d(n)=(a+1)d(m)\). For \(a=0\), the left side is \(-d(m)=(-1)^n d(n)\) because \(n\) is odd and \((-1)^n=-1\). For \(a=1\), it is \(-2d(m)+4d(m)=2d(m)=d(n)=(-1)^nd(n)\). For \(a=2\), it is \(-3d(m)+8d(m)-2d(m)=3d(m)=d(n)=(-1)^nd(n)\). For \(a\ge3\), it is
\[
\bigl[-(a+1)+4a-2(a-1)\bigr]d(m)=(a+1)d(m)=d(n)=(-1)^nd(n),
\]
since \(n\) is even. \(\square\)

### Theorem 2.3 (exact dilation identity)

For every real \(r\ge0\), every \(s\in\mathbb C\), and every \(t>0\), identity (A) holds.

*Proof.* All series involved converge absolutely for \(t>0\), because
\(|\sigma_r(N)N^{-s}e^{-cNt}|\le C_{\varepsilon}N^{r+\varepsilon-\operatorname{Re}s}e^{-cNt}\) and \(\sum_N N^{r+\varepsilon-\operatorname{Re}s}e^{-cNt}<\infty\) for every \(c>0\). Thus it suffices to compare the coefficient of \(e^{-Nt}\) on both sides.

Let \(N=2^am\) with \(m\) odd and \(a\ge0\). We use \(\sigma_r(2^j m)=\sigma_r(2^j)\sigma_r(m)\) for \(j\ge0\), and write \(x:=2^r\), \(\sigma_j:=1+x+\cdots+x^j=\sigma_r(2^j)\). The coefficient of \(e^{-Nt}\) on the right-hand side of (A) is
\[
-\sigma_r(N)+2(1+x)\mathbf 1_{2\mid N}\sigma_r(N/2)
-2x\,\mathbf 1_{4\mid N}\sigma_r(N/4),
\tag{2.4}
\]
because \(2^{-s}F_{r,s}(2t)\) has \(e^{-2Mt}\)-coefficient \(2^{-s}\sigma_r(M)M^{-s}\), which reindexed by \(N=2M\) equals \(\sigma_r(N/2)(N/2)^{-s}2^{-s}=\sigma_r(N/2)N^{-s}\) (and similarly for \(F(4t)\)). More explicitly, the reindexing gives the coefficients displayed in (2.4) after factoring \(N^{-s}\). We now check (2.4) equals \((-1)^N\sigma_r(N)=\sigma_r(N)\) for even \(N\) and \(-\sigma_r(N)\) for odd \(N\):

* \(a=0\): (2.4) is \(-\sigma_0\sigma_r(m)=-\sigma_r(N)\).
* \(a=1\): \(-\sigma_1\sigma_r(m)+2(1+x)\sigma_0\sigma_r(m)=[-(1+x)+2(1+x)]\sigma_r(m)=\sigma_1\sigma_r(m)=\sigma_r(N)\).
* \(a=2\): \([-\sigma_2+2(1+x)\sigma_1-2x\sigma_0]\sigma_r(m)\); since \(\sigma_2=1+x+x^2\) and \(\sigma_1=1+x\), the bracket is \(-(1+x+x^2)+2(1+x)^2-2x=1+x+x^2=\sigma_2\).
* \(a\ge3\): using \(\sigma_a=(1+x)\sigma_{a-1}-x\sigma_{a-2}\), the bracket is \(-\sigma_a+2(1+x)\sigma_{a-1}-2x\sigma_{a-2}=-\sigma_a+2\sigma_a=\sigma_a\).

This matches \((-1)^N\sigma_r(N)\) in all cases, proving (A). \(\square\)

### Corollary 2.4 (asymptotic coefficients and parametrization)

Under the non-resonance hypotheses (B0), the parity-twisted function has asymptotic expansion
\[
F_{r,s}^-(t)=P_{r,s}^-(t)+\sum_{k=0}^{N-1}a_k^-t^k+O(t^N)
\qquad(t\to0^+),
\tag{2.5}
\]
for every \(N\ge1\), where
\[
P_{r,s}^-(t):=-P_{r,s}(t)+2(1+2^r)2^{-s}P_{r,s}(2t)
-2^{r+1}2^{-2s}P_{r,s}(4t),
\tag{2.6}
\]
\[
a_k^-=\frac{(-1)^k}{k!}D_r^-(s-k)
=\frac{(-1)^k}{k!}E_r(s-k)\zeta(s-k)\zeta(s-k-r),
\tag{2.7}
\]
and
\[
a_k^-=\Bigl[-1+C_2\,2^k+C_4\,4^k\Bigr]a_k,
\qquad
C_2=2(1+2^r)2^{-s},\quad C_4=-2^{r+1}2^{-2s}.
\tag{2.8}
\]
In particular (2.7) is the analytic continuation in \(s\) of the absolutely convergent twisted series \(D_r^-(s-k)\) when \(\operatorname{Re}(s-k)>1+r\).

*Proof.* Apply the archived expansion (1.3) to \(F_{r,s}(t)\), \(F_{r,s}(2t)\), \(F_{r,s}(4t)\) and insert into (A). The residue terms add to (2.6); the power-series part gives
\[
a_k^-=\bigl[-1+2(1+2^r)2^{-s}2^k-2^{r+1}2^{-2s}4^k\bigr]a_k,
\]
which is (2.8). Comparing with \(a_k\) in (1.4) and using (2.1) at \(w=s-k\) gives (2.7). \(\square\)

*Remark 2.5.* For \(r=0,s=0\), (2.1) gives
\[
D_0^-(w)=(-1+4\cdot2^{-w}-2\cdot2^{-2w})\zeta(w)^2,
\tag{2.9}
\]
which recovers the special root-of-unity evaluation of archive `swarm_smy4v4gqj_m6`, Corollary 5.3, as a special case of (2.1).

---

## 3. The parity-twisted Borel transform at arbitrary fractional order

Assume (B0) and \(p_k\not\equiv0\). Define \(\mathscr B_{r,s}^-(w)\) by the power series of (2.7):
\[
\mathscr B_{r,s}^-(w)=\sum_{k\ge0}\frac{a_k^-}{k!}w^k.
\tag{3.1}
\]
By (2.8) and the definition of \(\mathscr B_{r,s}\), we immediately have, coefficientwise on the common disc of convergence,
\[
\mathscr B_{r,s}^-(w)
=-\mathscr B_{r,s}(w)+C_2\,\mathscr B_{r,s}(2w)+C_4\,\mathscr B_{r,s}(4w),
\tag{3.2}
\]
which is (B1). Since the archived Borel transform has radius \(4\pi^2\) (as follows from (1.7)), the right side is initially defined for \(|w|<4\pi^2/4=\pi^2\).

### Theorem 3.1 (Gevrey class and radius)

Under (B0) and \(p_k\not\equiv0\),
\[
\limsup_{k\to\infty}\left|\frac{a_k^-}{k!}\right|^{1/k}=\frac1{\pi^2}.
\tag{3.3}
\]
Thus \(\mathscr B_{r,s}^-\) converges exactly on \(|w|<\pi^2\), and \(\sum a_k^-t^k\) is Gevrey-1 of type \(1/\pi^2\).

*Proof.* From (2.8), \(a_k^-/k!=F_k(s,r)(a_k/k!)\), where
\[
F_k(s,r):=-1+C_2\,2^k+C_4\,4^k=-2^{r+1-2s}4^k\bigl(1+o(1)\bigr)
\qquad(k\to\infty),
\]
because \(|C_2|2^k=o(4^k)\) and \(C_4=-2^{r+1-2s}\neq0\). Along any subsequence with \(p_k\neq0\), the archived asymptotic (1.7) gives
\[
\frac{a_k^-}{k!}
=-2^{r+1-2s}4^k\cdot 2(2\pi)^{2s-r-2}(4\pi^2)^{-k}k^{r-2s}p_k\bigl(1+O(1/k)\bigr)\bigl(1+o(1)\bigr).
\]
The modulus of the \(k\)-dependent exponential factor is
\[
4^k(4\pi^2)^{-k}=\pi^{-2k},
\]
and the remaining factor is \(k^{r-2s}(1+o(1))\), whose \(k\)-th root tends to \(1\). Since \(p_k\) is a nonzero periodic sequence, there is a subsequence on which \(p_k\neq0\), and along it the displayed \(k\)-th root tends to \(1/\pi^2\). On the zero subsequence \(a_k^-=0\), which does not affect the limsup. Hence (3.3). \(\square\)

### Theorem 3.2 (local singularities)

Let (B0) hold and let \(\lambda=2s-r-1\notin\mathbb Z_{\ge0}\). Then the leading singular coefficients of \(\mathscr B^-\) at \(w=\pm\pi^2n\) are given by (B3)–(B5); when \(S_n\neq0\) these are the full leading terms, and if \(S_n=0\) only a weaker singularity may remain. In particular \(S_1\neq0\), so at \(n=1\) one has the full local expansions
\[
\mathscr B_{r,s}^-(w)
=2^{\lambda+1}(2\pi)^{r-2s}\cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr)
\Gamma(r+1-2s)(\pi^2-w)^{\lambda}
\bigl(1+O(|\pi^2-w|)\bigr)
+\text{(holomorphic)}
\tag{3.4}
\]
as \(w\to\pi^2\), and
\[
\mathscr B_{r,s}^-(w)
=-2^{\lambda+1}(2\pi)^{r-2s}\cos\!\Bigl(\frac{\pi r}{2}\Bigr)
\Gamma(r+1-2s)(w+\pi^2)^{\lambda}
\bigl(1+O(|w+\pi^2|)\bigr)
+\text{(holomorphic)}
\tag{3.5}
\]
as \(w\to-\pi^2\).

*Proof.* By (3.2), \(\mathscr B_{r,s}^-\) is the sum of three scaled copies of the archived \(\mathscr B_{r,s}\), with coefficients \(C_1=-1\) for \(\mathscr B_{r,s}(w)\), \(C_2\) for \(\mathscr B_{r,s}(2w)\), and \(C_4\) for \(\mathscr B_{r,s}(4w)\). Fix \(n\ge1\). A singular contribution to \(\mathscr B^-\) at \(w=+\pi^2n\) from the \(c\)-term \(C_c\mathscr B_{r,s}(cw)\) (\(c\in\{1,2,4\}\)) occurs exactly when \(c\pi^2n=4\pi^2m\) for some integer \(m\ge1\), i.e. \(m=cn/4\), which requires \(4\mid cn\). In that case, near \(w=\pi^2n\), with \(W=cw\to4\pi^2m\),
\[
4\pi^2m-W=4\pi^2\frac{cn}{4}-cw=c(\pi^2n-w).
\]
Using (1.9) at \(W\to4\pi^2m\) gives
\[
C_c\,\mathscr B_{r,s}(cw)
\sim C_c\,\Bigl[-2(2\pi)^{r-2s}\cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr)
\Gamma(r+1-2s)\sigma_{-r}(m)m^{r-s}\Bigr]\,
c^\lambda(\pi^2n-w)^\lambda .
\]
All terms with \(4\nmid cn\) are holomorphic near \(w=\pi^2n\) (their branch points \(4\pi^2m/c\) are at a positive distance from \(\pi^2n\)); they are absorbed in the holomorphic part. Summing over \(c\in\{1,2,4\}\) with \(m=cn/4\) gives the coefficient \(S_n\) of (B5) in (B3); when \(S_n\neq0\) this is the full leading singular behaviour, while if \(S_n=0\) a weaker singularity may remain. The calculation at \(w=-\pi^2n\) is identical: a singular contribution from the \(c\)-term occurs when \(c(-\pi^2n)=-4\pi^2m\), i.e. again \(4\mid cn\), and
\[
W+4\pi^2m=c(w+\pi^2n);
\]
using (1.10) yields (B4) with the same \(S_n\). Finally at \(n=1\) the only admissible \(c\) is \(c=4\), with \(m=1\), \(\sigma_{-r}(1)=1\), so
\[
S_1=C_4\,4^\lambda=-2^{r+1-2s}2^{2\lambda}=-2^{\lambda},
\]
because \(r+1-2s+2\lambda=\lambda\). Inserting \(S_1=-2^\lambda\) into (B3) gives (3.4), and into (B4) gives (3.5). \(\square\)

### Corollary 3.3 (sharp non-summability threshold)

Assume (B0), \(p_k\not\equiv0\), (B7), and \(\lambda\notin\mathbb Z_{\ge0}\). Then \(\mathscr B_{r,s}^-\) has a non-removable singularity at \(w=\pi^2\) with leading coefficient
\[
K_1:=2^{\lambda+1}(2\pi)^{r-2s}
\cos\!\Bigl(\pi s-\frac{\pi r}{2}\Bigr)\Gamma(r+1-2s)\neq0.
\]
If \(\lambda\notin\mathbb Z\), it is a branch point of exponent \(\lambda\); if \(\lambda\in\mathbb Z_{<0}\), it is a pole of order \(-\lambda\). In either case \(\mathscr B_{r,s}^-\) cannot be analytically continued along \([0,\infty)\) past \(\pi^2\), and the asymptotic series \(\sum a_k^-t^k\) is not Borel summable along \(\mathbb R_{>0}\).

*Proof.* The coefficient is nonzero because \(2^{\lambda+1}\neq0\), \((2\pi)^{r-2s}\neq0\), \(\cos(\pi s-\pi r/2)\neq0\) by (B7), and \(\Gamma(r+1-2s)\) has no zeros and is finite exactly when \(r+1-2s\notin\mathbb Z_{\le0}\), i.e. \(\lambda\notin\mathbb Z_{\ge0}\). A nonzero leading branch/pole term is a non-removable singularity, so analytic continuation along the positive ray beyond \(w=\pi^2\) is impossible. A Borel-summable Gevrey-1 series along \(\mathbb R_{>0}\) would require a germ of \(\mathscr B\) analytically continuable along the whole ray (Gevrey order \(1\)), contradiction. \(\square\)

### Proposition 3.4 (exceptional Borel summable family)

Assume (B0), \(\operatorname{Re}s<0\), and \(\cos(\pi s-\pi r/2)=0\). Then the series \(\sum a_k^-t^k\) is classically Borel summable along \(\mathbb R_{>0}\).

*Proof.* Since \(\cos(\pi s-\pi r/2)=0\), Proposition 2.6 of the archive says that the second hypergeometric term in (1.8) is absent for \(\operatorname{Re}s<0\), so \(\mathscr B_{r,s}\) is analytic at every point of \((0,\infty)\) (its only singularities lie on the non-positive ray \(-4\pi^2N\)) and satisfies (1.11). Therefore each scaled function \(\mathscr B_{r,s}(cw)\), \(c\in\{1,2,4\}\), also has no singularities on \((0,\infty)\) and satisfies
\[
\bigl|\mathscr B_{r,s}(cw)\bigr|\le C_{\delta}|w|^{\operatorname{Re}s}(\log|w|)^2
\qquad(w\to+\infty)
\]
for an adjusted constant (the factor \(c^{\operatorname{Re}s}\) is absorbed). Hence the combination (3.2) is holomorphic in a neighbourhood of the positive ray, and the Laplace integral
\[
\frac1t\int_0^\infty e^{-w/t}\mathscr B_{r,s}^-(w)\,dw
\]
converges absolutely for every \(t>0\), because \(\mathscr B_{r,s}^-\) is bounded near \(0\) and \(w^{\operatorname{Re}s}(\log w)^2e^{-w/t}\in L^1(0,\infty)\). This is exactly Borel summability along \(\mathbb R_{>0}\). \(\square\)

### Proposition 3.5 (degenerate family)

If \(p_k\equiv0\), then \(r\) is an odd integer and \(s\in\mathbb Z\) by archive Corollary 2.8. Then \(a_k=0\) for all \(k\ge1\). For \(s\in\mathbb Z_{\le-1}\) also \(a_0=0\), hence \(\mathscr B_{r,s}^-\equiv0\) and all \(a_k^-=0\). For \(s=0\), \(a_0=\zeta(0)\zeta(-r)\neq0\), and since \(F_0(s,r)=-1+C_2+C_4=1\) at \(s=0\), one has \(a_0^-=a_0\) and \(a_k^-=0\) for all \(k\ge1\); hence \(\mathscr B_{r,s}^-\equiv a_0\) is constant (radius \(+\infty\)). In these cases (3.3) does not apply.

*Proof.* Archived Corollary 2.8 gives the statements about \(a_k\); then (2.8) is immediate. \(\square\)

---

## 4. The resonant case \(r=s=0\): exact median and Stokes jump

Now take \(r=s=0\). Then \(\lambda=-1\), \(C_1=-1\), \(C_2=4\), \(C_4=-2\). The dilation identity (A) becomes
\[
L^-(t):=L_0^-(t)=-L(t)+4L(2t)-2L(4t).
\tag{4.1}
\]
Also
\[
P^-(t):=-P(t)+4P(2t)-2P(4t)
=\frac1t\Bigl(\frac12\log\frac1t+\frac{\gamma}{2}-\log2\Bigr),
\tag{4.2}
\]
as is checked directly from \(P(t)=t^{-1}(\log(1/t)+\gamma)\):
\[
-P(t)+4P(2t)-2P(4t)
=\frac1t\Bigl[\log\frac1t+\gamma-2\log2\Bigr]
+\frac2t\Bigl[\log\frac1t+\gamma-\log2\Bigr]
-\frac1{2t}\Bigl[\log\frac1t+\gamma-2\log2\Bigr]
=\frac1t\Bigl[\frac12\log\frac1t+\frac{\gamma}{2}-\log2\Bigr].
\]
By (2.7)–(2.8) and (1.4), the asymptotic coefficients at \(r=s=0\) are, since \(D_0^-(w)=(-1+4\cdot2^{-w}-2\cdot2^{-2w})\zeta(w)^2\),
\[
a_k^-=\frac{(-1)^k}{k!}D_0^-(-k)
=\bigl(-1+4\cdot2^k-2\cdot4^k\bigr)\frac{(-1)^k}{k!}\zeta(-k)^2.
\tag{4.3}
\]
Combining (1.5) transformed by (4.1) with (1.3) at \(r=s=0\) gives
\[
L^-(t)=P^-(t)+\frac14+\frac{t}{144}+O(t^2)
\qquad(t\to0^+).
\tag{4.4}
\]
(Indeed the constant term of \(L-P\) is \(1/4\) and its \(t\)-coefficient is \(-1/144\), and the factor \(-1+4\cdot2^k-2\cdot4^k\) equals \(-1\) at \(k=0\) and \(1\) at \(k=1\), so the constant is \(1/4\) and the \(t\)-coefficient is \(1/144\). Higher even terms vanish because \(\zeta(-2m)=0\).)

### Proposition 4.1 (explicit partial fraction of \(\mathscr B^-\))

At \(r=s=0\),
\[
\boxed{\;
\mathscr B^-(w)=-B(w)+4B(2w)-2B(4w)
=\frac14+\sum_{n=1}^{\infty}(-1)^n d(n)
\Bigl(\frac1{w-\pi^2n}+\frac1{w+\pi^2n}\Bigr).
\;}
\tag{4.5}
\]
The series in (4.5) converges absolutely and locally uniformly on \(\mathbb C\setminus\{\pm\pi^2n:n\ge1\}\); \(\mathscr B^-\) is meromorphic in \(\mathbb C\) with simple poles exactly at \(\pm\pi^2n\), and the residue there is \((-1)^nd(n)\).

*Proof.* The first equality in (4.5) is (3.2) at \(r=s=0\). Using (1.12),
\[
\begin{aligned}
-B(w)+4B(2w)-2B(4w)
&=-\frac14-2\sum_{N\ge1}d(N)\Bigl(\frac1{w-4\pi^2N}+\frac1{w+4\pi^2N}\Bigr)\\
&\quad+1+4\sum_{N\ge1}d(N)\Bigl(\frac1{w-2\pi^2N}+\frac1{w+2\pi^2N}\Bigr)\\
&\quad-\frac12-\sum_{N\ge1}d(N)\Bigl(\frac1{w-\pi^2N}+\frac1{w+\pi^2N}\Bigr).
\end{aligned}
\tag{4.6}
\]
The constants add to \(-\tfrac14+1-\tfrac12=\tfrac14\). All three series converge absolutely locally off their respective pole sets, so we may regroup the summands at each point \(w\notin\pm\pi^2\mathbb N\). Collecting the coefficient of \(\bigl((w-\pi^2m)^{-1}+(w+\pi^2m)^{-1}\bigr)\) for a given \(m\ge1\) gives
\[
-d(m)+4\,\mathbf 1_{2\mid m}\,d(m/2)-2\,\mathbf 1_{4\mid m}\,d(m/4)=(-1)^m d(m)
\]
by Lemma 2.2. This is exactly (4.5). Absolute local convergence off the poles follows, for example, from the pairing
\[
\frac1{w-\pi^2n}+\frac1{w+\pi^2n}
=\frac{2w}{w^2-\pi^4n^2}=O(n^{-2})
\]
uniformly for \(w\) in a compact set avoiding \(\{\pm\pi^2n\}\); hence \(\sum_n d(n)O(n^{-2})<\infty\). The poles at \(\pm\pi^2m\) are simple with the stated residue because \((-1)^md(m)\neq0\). \(\square\)

### Theorem 4.2 (exact lateral Borel sums, median, and Stokes jump)

For every \(t>0\), the lateral limits
\[
S_\pm^-(t)=\lim_{\varepsilon\downarrow0}\frac1t
\int_0^{\infty e^{\pm i\varepsilon}}e^{-w/t}\mathscr B^-(w)\,dw
\]
exist and satisfy
\[
\boxed{\;
S_\pm^-(t)=L^-(t)-P^-(t)\mp\frac{\pi i}{t}\,
L^-\!\Bigl(\frac{\pi^2}{t}\Bigr).
\;}
\tag{4.7}
\]
Consequently
\[
\frac{S_+^-(t)+S_-^-(t)}2=L^-(t)-P^-(t),
\tag{4.8}
\]
and
\[
\boxed{\;
S_+^-(t)-S_-^-(t)
=-\frac{2\pi i}{t}\,L^-\!\Bigl(\frac{\pi^2}{t}\Bigr)
=\frac{2\pi i}{t}\left[
L\!\Bigl(\frac{\pi^2}{t}\Bigr)
-4L\!\Bigl(\frac{2\pi^2}{t}\Bigr)
+2L\!\Bigl(\frac{4\pi^2}{t}\Bigr)\right].
\;}
\tag{4.9}
\]
Furthermore the median identity (C9) holds, and the jump obeys (C8).

*Proof.* By (4.5) (or directly by (3.2) and finite linearity), for \(c\in\{1,2,4\}\),
\[
\frac1t\int_0^{\infty e^{\pm i\varepsilon}}e^{-w/t}\mathscr B_{0,0}(cw)\,dw
=\frac1{ct}\int_0^{\infty e^{\pm i\varepsilon}}e^{-u/(ct)}\mathscr B_{0,0}(u)\,du
=S_\pm^L(ct),
\]
where the substitution \(u=cw\) maps the ray to itself and the last equality is the definition (1.14). Letting \(\varepsilon\downarrow0\) and using the archived formula (1.15) at \(ct\) yields
\[
\begin{aligned}
S_\pm^-(t)
&=-S_\pm^L(t)+4S_\pm^L(2t)-2S_\pm^L(4t)\\
&=L^-(t)-P^-(t)\pm\frac{\pi i}{t}
\left[2L\!\Bigl(\frac{4\pi^2}{t}\Bigr)
-4L\!\Bigl(\frac{2\pi^2}{t}\Bigr)
+L\!\Bigl(\frac{\pi^2}{t}\Bigr)\right].
\end{aligned}
\tag{4.10}
\]
Using (4.1) at \(x=\pi^2/t\), the bracket is
\[
2L(4x)-4L(2x)+L(x)=-L^-(x),
\]
so (4.10) becomes (4.7). The median identity (4.8) is immediate; subtracting the two signs gives (4.9). The alternative form in (4.9) follows from (4.1) again.

For (C9), using the archived median formula (1.13) and the same substitution for \(B(cw)\) gives
\[
\frac1t\operatorname{PV}\int_0^\infty e^{-w/t}\mathscr B^-(w)\,dw
=-\Bigl(L(t)-P(t)\Bigr)+4\Bigl(L(2t)-P(2t)\Bigr)-2\Bigl(L(4t)-P(4t)\Bigr)
=L^-(t)-P^-(t).
\]
On the other hand, inserting the absolutely convergent partial fraction (4.5) and using the archived principal-value integrals (the same calculation as (1.13) with residues \((-1)^nd(n)\) at \(\pm\pi^2n\)) gives the right side of (C9); the absolute convergence follows from \(|f(z)|=O(z^{-2})\) as \(z\to\infty\) together with \(\sum d(n)n^{-2}<\infty\). This proves (C9).

Finally, as \(t\to0^+\), \(x=\pi^2/t\to\infty\), and
\[
L^-(x)=\sum_{n\ge1}(-1)^nd(n)e^{-nx}
=-e^{-x}+2e^{-2x}-2e^{-3x}+\cdots
=-e^{-x}\bigl(1+O(e^{-x})\bigr).
\]
Substituting in (4.9) gives (C8); in particular the jump is nonzero for all sufficiently small \(t>0\). \(\square\)

### Remark 4.3 (the jump changes sign)

The function \(L^-(x)\) is continuous on \((0,\infty)\). As \(x\to\infty\),
\[
L^-(x)=-e^{-x}+O(e^{-2x})<0
\]
for all large \(x\). As \(x\to0^+\), (4.2) and (4.4) give
\[
L^-(x)=P^-(x)+\frac14+O(x)
=\frac1x\Bigl(\frac12\log\frac1x+\frac{\gamma}{2}-\log2\Bigr)+\frac14+O(x)\longrightarrow+\infty.
\]
Hence \(L^-(x_0)=0\) for some \(x_0>0\); by the intermediate value theorem and (4.9), the twisted Stokes jump vanishes at \(t_0:=\pi^2/x_0\). (Numerically \(x_0\approx0.6062\).) This is in sharp contrast with the untwisted jump in (1.15), whose sign is fixed because \(L(4\pi^2/t)>0\). We do not claim uniqueness of \(x_0\).

---

## 5. Deterministic verification

`verify.py` (Python, `sympy` and `mpmath`, fixed precision, no randomness) checks:

1. the algebraic local-factor identity and the divisor identity (2.3);
2. the dilation identity (A) on a grid of real and complex \(s\), real \(r\ge0\), and \(t>0\), at 60-digit precision;
3. the Dirichlet-series formula (2.1) against partial sums with a rigorous a priori tail bound (choosing \(\operatorname{Re}w\) large so the tail is far below tolerance);
4. the coefficient identities (2.7)–(2.8), the Gevrey scaling leading to (B2), and the Taylor form of (B1) on a disc;
5. the local singular coefficients (B3)–(B6) at \(w=\pm\pi^2\), against the archived hypergeometric representation (1.8) at small distance from the singularities (corroborative numerical evaluation, not used as proof);
6. the vanishing of the positive-axis coefficient when \(\cos(\pi s-\pi r/2)=0\);
7. at \(r=s=0\): the identities (4.1), (4.2), (4.4), the partial fraction (4.5) and its Taylor coefficients, the residues (C4), the median series (C9), the lateral-sum identity (C5) and jump (C6)–(C7), the exponential asymptotic (C8), and the sign change of Remark 4.3.

All numerical checks are checks of identities already proved; the saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 6. Scope, limitations, and what is not claimed

* **Root of unity.** This report treats only the parity twist \(\omega=(-1)^N\). General primitive \(m\)-th roots of unity \(\omega^N\) with \(m\ge3\) are not treated; for those the Dirichlet series is a finite sum of products of Hurwitz zeta functions (archived Volume I `m6`, Theorem 5.1) and does not reduce to the finite dilation identity (A). The additive complex-shift interpretation \(F(t-i\theta)\) is also not treated.
* **Characters.** Dirichlet-character twists are not addressed here (the primitive nonprincipal resonant case is archived in `swarm_smy591bsg_m6`; principal, imprimitive, and general fractional orders remain outside this note). No overlap with those results is claimed.
* **Fractional orders.** For general real \(r\ge0\) and complex \(s\), Theorem B determines the Borel radius, local singularities, and the non-summability threshold, but does not compute exact lateral sums or a Stokes jump except at \(r=s=0\). The exceptional Borel-summable statement (Proposition 3.4) is proved under \(\operatorname{Re}s<0\), where the archived hypergeometric representation (1.8) is absolutely convergent; other regions are not treated here. The degenerate family \(p_k\equiv0\) is separated in Proposition 3.5.
* **Resonant Stokes jump.** At \(r=s=0\), the exact formulas are unconditional. The jump is nonzero for small \(t\), but we explicitly do not claim it is nonzero for every \(t>0\); in fact Remark 4.3 proves it changes sign. We do not claim uniqueness of its zero.
* **No quantum modularity or RH-type claims.** No modular/quantum-modular completion, no identity for general Hecke/Eisenstein fractional operators, no statement about zeros of zeta or related open conjectures, and no literature-priority claim is made.
* **Verification scope.** Numerical checks are corroborative only; every theorem above is proved analytically from the quoted archived results and the elementary lemmas of §2–§4.

---

## References (archived inputs)

1. `results/fractional_qseries_modular_findings/swarm_smy4v4gqj_m6/report.md` (Volume I, member m6), Theorems 1.1, 2.1, 3.1, 3.2, 3.4, Remark 3.5, Theorem 5.1 and Corollary 5.3.
2. `results/fractional_qseries_modular_findings_ii/swarm_smy4wuytj_m6/report.md` (Volume II, member m6), formulas (1.2)–(1.5), Theorem 2.2, Theorem 2.4, Theorem 2.5, Proposition 2.6, Corollary 2.8, Proposition 2.9.
3. `results/fractional_qseries_modular_findings_iv/swarm_smy57ytle_m5/report.md` (Volume IV, member m5), Theorem 1, formulas (1.1)–(1.4), and Lemma 2.1.
4. `results/fractional_qseries_modular_findings_v/swarm_smy591bsg_m6/report.md` (Volume V, member m6), §8 (scope/open statement for character and root-of-unity twists); used only for locating the open question, not as an input to any proof.
