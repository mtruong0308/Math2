# Cofinite integer-moment determinacy, canonical products, and infinite limiting models for admissible zero multisets

**Member:** m3, swarm `smy578f5e`  
**Status:** self-contained unconditional theorems on the abstract class of admissible symmetric zero multisets of archived Part II. The Riemann Hypothesis is never asserted or disproved; it appears only as an explicitly labelled zero-set equivalence. No statement is made that the constructed finite models are zero sets of the Riemann xi-function.

---

## 0. Setup, archived inputs, and what is new

We use the definitions of archived `smy3fiw8o/m2` (Part II of the findings volume). A multiset \(\mathcal Z\subset\{z\in\mathbb C:0<\Re z<1\}\) is **admissible** if

- (A1) \(\mathcal Z=\overline{\mathcal Z}\) and \(\mathcal Z=1-\mathcal Z\) as multisets;
- (A2) \(\mathcal Z\) has no finite accumulation point and \(\inf_{\rho\in\mathcal Z}|\rho|>0\);
- (A3) \(N_{\mathcal Z}(R):=\#\{\rho\in\mathcal Z:|\rho|\le R\}=O(R\log R)\) as \(R\to\infty\).

For \(\Re w>1\),
\[
F_{\mathcal Z}(w):=\sum_{\rho\in\mathcal Z}\rho^{-w},
\]
with the principal logarithm. Archived Theorem 2.1 proves absolute convergence exactly for \(\Re w>1\); archived Theorem 4.5 proves that the full function \(F_{\mathcal Z}(w)\) on the whole half-plane \(\Re w>1\) determines \(\mathcal Z\). Archived `smy55x32g/m7` proves finite interpolation: every finite compatible list \((w_j,y_j)\) is realized by infinitely many finite admissible models with all zeros off \(\Re z=\tfrac12\).

This report addresses the infinite-data / limiting-model side of `smy55x32g/m7`. The new results are:

1. **Cofinite integer-moment determinacy (Theorem 2):** the values \(F_{\mathcal Z}(m)\) for integers \(m\ge M\), for any fixed \(M\ge2\) (in particular all \(m\ge2\)), already determine an admissible multiset \(\mathcal Z\) uniquely. This strictly reduces the exponent set of archived Theorem 4.5 from the whole half-plane \(\Re w>1\) to any cofinite tail of the positive integers.
2. **Canonical product and explicit truncation bound (Theorems 1 and 3):** the genus-one canonical product \(E_{\mathcal Z}(t)=\prod_{\rho\in\mathcal Z}(1-t/\rho)e^{t/\rho}\) satisfies
   \[
   \log E_{\mathcal Z}(t)=-\sum_{m=2}^{\infty}\frac{F_{\mathcal Z}(m)}{m}\,t^m\qquad(|t|<r_0(\mathcal Z)),
   \]
   with an explicit geometric-in-\(M\) remainder bound (1.6) in terms of an explicit counting constant \(A\), the minimal modulus \(r_0\), and the truncation order \(M\).
3. **Infinite limiting models (Theorem 4):** if a sequence of admissible models with uniform counting and minimal-modulus bounds has convergent integer moments, then its canonical products converge locally uniformly on \(\mathbb C\) and the zero multisets converge locally to the unique model determined by the limiting moments; a quantitative canonical-product rate on the zero-free disc follows from (3.6). Thus finite models matching growing integer prefixes have only one possible locally bounded infinite limit.

Everything here concerns abstract admissible multisets; RH enters in Corollary 5 only as a labelled equivalence.

---

## 1. Main results

For a nonempty admissible multiset put
\[
r_0(\mathcal Z):=\min_{\rho\in\mathcal Z}|\rho|>0,\qquad
F_{\mathcal Z}(m):=\sum_{\rho\in\mathcal Z}\rho^{-m}\quad(m\ge2).
\]
The minimum exists by (A2) and is positive. The following elementary consequence of (A3) is used repeatedly:
\[
\sum_{\rho\in\mathcal Z}|\rho|^{-s}<\infty\qquad(s>1).
\tag{1.1}
\]

### Theorem 1 (canonical product and integer-moment series)

Let \(\mathcal Z\) be a nonempty multiset in \(\mathbb C\setminus\{0\}\) satisfying (A2) and (A3). Then

\[
E_{\mathcal Z}(t):=\prod_{\rho\in\mathcal Z}\left(1-\frac{t}{\rho}\right)e^{t/\rho}
\tag{1.2}
\]
converges uniformly on compact subsets of \(\mathbb C\), is entire, and its zero multiset (with multiplicities) is exactly \(\mathcal Z\). Moreover, for \(|t|<r_0(\mathcal Z)\),
\[
\log E_{\mathcal Z}(t)
=-\sum_{m=2}^{\infty}\frac{F_{\mathcal Z}(m)}{m}\,t^m,
\tag{1.3}
\]
both sides converging absolutely and locally uniformly on \(\{|t|<r_0(\mathcal Z)\}\), with the branch normalized by \(\log E_{\mathcal Z}(0)=0\).

### Theorem 2 (cofinite integer moments determine an admissible model)

Let \(\mathcal Z_1,\mathcal Z_2\) satisfy (A2)–(A3), possibly empty (for the empty multiset put \(F_\varnothing\equiv0\)) (admissibility (A1) is not needed for this statement). Suppose there is an integer \(M\ge2\) such that
\[
F_{\mathcal Z_1}(m)=F_{\mathcal Z_2}(m)\qquad\text{for every integer }m\ge M.
\tag{1.4}
\]
Then \(\mathcal Z_1=\mathcal Z_2\) as multisets. In particular, the sequence \(\{F_{\mathcal Z}(m)\}_{m=2}^{\infty}\), or any tail \(\{F_{\mathcal Z}(m)\}_{m\ge M}\), determines \(\mathcal Z\) uniquely.

### Theorem 3 (explicit truncation bound)

Let \(\mathcal Z\) be a nonempty admissible multiset with
\[
r_0:=r_0(\mathcal Z)\ge1,\qquad
N_{\mathcal Z}(R)\le A\,R\log(eR)\quad\text{for all }R\ge1
\tag{1.5}
\]
for some constant \(A>0\). Then for every integer \(M\ge2\), every \(0<\theta<1\), and every complex \(t\) with \(|t|\le\theta r_0\),
\[
\left|\log E_{\mathcal Z}(t)+\sum_{m=2}^{M}\frac{F_{\mathcal Z}(m)}{m}t^m\right|
\le
B_M(A,r_0,\theta):=
\frac{A\,r_0\,\theta^{M+1}}{1-\theta}
\left(\frac{\log(e r_0)}{M}+\frac{1}{M^2}\right).
\tag{1.6}
\]
For \(\theta=\tfrac12\) this reads \(B_M=A r_0 2^{-M}\bigl(\log(er_0)/M+1/M^2\bigr)\). In addition, for \(|t|\le\theta r_0\),
\[
|\log E_{\mathcal Z}(t)|\le C_A(r_0,\theta):=
\frac{A\,r_0\,\theta^2}{1-\theta}\bigl(\log(e r_0)+1\bigr).
\tag{1.7}
\]

### Theorem 4 (infinite limiting models)

Let \(\mathcal Z_n\) (\(n\ge1\)) and \(\mathcal Z_*\) be admissible multisets, with \(\mathcal Z_*\) possibly empty (for the empty set put \(E_\varnothing\equiv1\), \(F_\varnothing\equiv0\)). Assume that there are constants \(r_0\ge1\) and \(A>0\) such that for every nonempty \(\mathcal Z_n\),
\[
\min_{\rho\in\mathcal Z_n}|\rho|\ge r_0,\qquad
N_{\mathcal Z_n}(R)\le A\,R\log(eR)\quad(R\ge1),
\tag{1.8}
\]
and that \(\mathcal Z_*\) satisfies the same bounds if nonempty. Suppose
\[
F_{\mathcal Z_n}(m)\longrightarrow F_{\mathcal Z_*}(m)
\qquad(n\to\infty)\quad\text{for every integer }m\ge2.
\tag{1.9}
\]
Then:

1. \(E_{\mathcal Z_n}\to E_{\mathcal Z_*}\) uniformly on compact subsets of \(\mathbb C\).
2. The zero multisets converge locally: for every bounded open \(V\subset\mathbb C\) whose boundary contains no point of \(\mathcal Z_*\), the total multiplicities satisfy
   \[
   \#(\mathcal Z_n\cap V)\longrightarrow\#(\mathcal Z_*\cap V),
   \tag{1.10}
   \]
   and every zero of \(\mathcal Z_*\) is approached with eventually constant matching multiplicity. Zeros may escape to infinity but cannot converge to a finite limit outside \(\mathcal Z_*\).
3. Quantitative form on the zero-free disc: if \(F_{\mathcal Z_n}(m)=F_{\mathcal Z_*}(m)\) for \(2\le m\le M_n\), then for every \(0<\theta<1\) and \(|t|\le\theta r_0\),
   \[
   \left|E_{\mathcal Z_n}(t)-E_{\mathcal Z_*}(t)\right|
   \le e^{C_A(r_0,\theta)}\,2\,B_{M_n}(A,r_0,\theta).
   \tag{1.11}
   \]
   Hence prefix matching with \(M_n\to\infty\) gives explicit geometric-in-\(M_n\) convergence of canonical products on \(\{|t|\le\theta r_0\}\).

### Corollary 5 (integer Taylor data of \(\log\xi\); RH as a labelled equivalence)

For the zero multiset \(\mathcal Z_\xi\) of \(\xi\), archived Proposition 2.7 gives
\[
F_{\mathcal Z_\xi}(m)=-\frac{1}{(m-1)!}\bigl(\log\xi\bigr)^{(m)}(0)
\qquad(m\ge2).
\tag{1.12}
\]
Consequently, for every fixed \(M\ge2\), the derivatives \((\log\xi)^{(m)}(0)\), \(m\ge M\), determine the zero multiset of \(\xi\) among all admissible zero multisets, and the whole Taylor germ of \(\log\xi\) at \(0\) is not needed for uniqueness beyond any cofinite tail. In particular, with RH used only as a labelled statement about this uniquely determined multiset,
\[
\mathrm{RH}\quad\Longleftrightarrow\quad
\text{the unique admissible }\mathcal Z\text{ with }
F_{\mathcal Z}(m)=F_{\mathcal Z_\xi}(m)\ (m\ge2)
\text{ satisfies }\Re\rho=\tfrac12\ \forall\rho\in\mathcal Z.
\tag{1.13}
\]
This is a zero-set reformulation, not a proof of RH.

### Corollary 6 (finite prefixes versus infinite tails; limiting model)

Archived `smy55x32g/m7` provides, for every finite integer \(N\) and every compatible real list \(y_2,\dots,y_N\), infinitely many finite admissible models with all zeros off \(\Re z=\tfrac12\) and \(F_{\mathcal Z}(m)=y_m\) for \(2\le m\le N\). In particular this applies to the prefixes \(y_m=F_{\mathcal Z_\xi}(m)\). By contrast, Theorem 2 shows that no finite prefix is enough in the limit: any two admissible models agreeing on a cofinite integer tail coincide. Theorem 4 adds that if a sequence of such finite prefix-matching models satisfies the uniform bounds (1.8), then it must converge locally to the target model \(\mathcal Z_\xi\) (or to \(\mathcal Z_*\) in general). For target \(\mathcal Z_*=\varnothing\), any uniformly bounded sequence matching growing zero-moment prefixes must have all its zeros escape to infinity.

---

## 2. Proofs

### 2.1 Elementary consequences of admissibility

The disc \(|\rho|\le R\) contains only finitely many points of \(\mathcal Z\): otherwise a bounded infinite set would have a finite accumulation point, contradicting (A2). Also \(r_0=\min|\rho|\) is attained: if not, a sequence with \(|\rho|\downarrow r_0\) would be bounded and have a finite accumulation point. Since
\[
N_{\mathcal Z}(R)\le C R\log R\le C'R^{1+\varepsilon}\qquad(R\ge R_0)
\]
for every \(\varepsilon>0\), integration by parts (or the Stieltjes formula below) gives (1.1) for every \(s>1\).

### 2.2 Proof of Theorem 1

For \(|t|\le R\) and \(|\rho|>2R\) we have \(|t/\rho|\le\tfrac12\), so
\[
\left|\log\!\left(1-\frac t\rho\right)+\frac t\rho\right|
\le\sum_{m=2}^{\infty}\frac{|t/\rho|^m}{m}
\le\frac{|t|^2}{|\rho|^2}.
\tag{2.1}
\]
Hence, after treating the finitely many \(|\rho|\le2R\) separately, the series of logarithms \(\sum_\rho[\log(1-t/\rho)+t/\rho]\) converges uniformly on \(|t|\le R\), because \(\sum|\rho|^{-2}<\infty\) by (1.1). Therefore (1.2) defines an entire function, with zeros exactly at \(t=\rho\) with matching multiplicity; the exponential factors are zero-free and all other factors are nonzero at \(t=\rho'\).

Now fix \(|t|<r_0\) and put \(q=|t|/r_0<1\). For every \(\rho\in\mathcal Z\), \(|t/\rho|\le q\), so
\[
\sum_{\rho\in\mathcal Z}\sum_{m=2}^{\infty}\frac{|t/\rho|^m}{m}
\le\sum_{\rho\in\mathcal Z}\frac{|t/\rho|^2}{2(1-q)}
\le\frac{|t|^2}{2(1-q)}\sum_{\rho\in\mathcal Z}|\rho|^{-2}<\infty.
\tag{2.2}
\]
By absolute convergence we may interchange the sums and expand the logarithm:
\[
\log E_{\mathcal Z}(t)
=\sum_{\rho\in\mathcal Z}\left[\log\!\left(1-\frac t\rho\right)+\frac t\rho\right]
=-\sum_{m=2}^{\infty}\frac{t^m}{m}\sum_{\rho\in\mathcal Z}\rho^{-m}
=-\sum_{m=2}^{\infty}\frac{F_{\mathcal Z}(m)}{m}t^m.
\tag{2.3}
\]
The convergence is uniform on every closed subdisc \(|t|\le qr_0\), \(q<1\). This proves Theorem 1. \(\square\)

### 2.3 Proof of Theorem 2

If one of \(\mathcal Z_1,\mathcal Z_2\) is empty, the moment series of the other is identically zero on a tail. By (1.3) its canonical product has logarithm equal to a polynomial (coming only from the finitely many moments with \(2\le m<M\)), so \(E_{\mathcal Z}\) is the exponential of a polynomial and has no zeros; Theorem 1 then forces \(\mathcal Z=\varnothing\). Assume both nonempty and put
\[
r:=\min\bigl(r_0(\mathcal Z_1),r_0(\mathcal Z_2)\bigr)>0,\qquad
P(t):=-\sum_{m=2}^{M-1}\frac{F_{\mathcal Z_1}(m)-F_{\mathcal Z_2}(m)}{m}\,t^m
\]
(the sum is empty when \(M=2\), so \(P\equiv0\)). For \(|t|<r\), Theorem 1 gives
\[
\log E_{\mathcal Z_1}(t)-\log E_{\mathcal Z_2}(t)=P(t).
\]
Exponentiating,
\[
E_{\mathcal Z_1}(t)=E_{\mathcal Z_2}(t)\,e^{P(t)}\qquad(|t|<r).
\tag{2.4}
\]
Both sides of (2.4) are entire functions of \(t\), so equality extends to all \(t\in\mathbb C\) by the identity theorem. Since \(e^{P(t)}\) is never zero, the zero multisets of \(E_{\mathcal Z_1}\) and \(E_{\mathcal Z_2}\) coincide with multiplicity. By Theorem 1 these zero multisets are \(\mathcal Z_1\) and \(\mathcal Z_2\). Hence \(\mathcal Z_1=\mathcal Z_2\). \(\square\)

### 2.4 Proof of Theorem 3

We first bound the power sums. For \(s>1\), Tonelli's theorem gives
\[
\sum_{\rho\in\mathcal Z}|\rho|^{-s}
=\int_0^\infty sR^{-s-1}N_{\mathcal Z}(R)\,dR
=s\int_{r_0}^{\infty}R^{-s-1}N_{\mathcal Z}(R)\,dR.
\tag{2.5}
\]
Using (1.5) with \(R\ge r_0\ge1\),
\[
\sum_{\rho\in\mathcal Z}|\rho|^{-s}
\le sA\int_{r_0}^{\infty}R^{-s}\log(eR)\,dR.
\]
An elementary integration by parts gives, for \(s>1\),
\[
\int_{r_0}^{\infty}R^{-s}\log(eR)\,dR
=r_0^{1-s}\left(\frac{\log(e r_0)}{s-1}+\frac{1}{(s-1)^2}\right).
\tag{2.6}
\]
Hence
\[
\sum_{\rho\in\mathcal Z}|\rho|^{-s}
\le A\,s\,r_0^{1-s}\left(\frac{\log(e r_0)}{s-1}+\frac{1}{(s-1)^2}\right).
\tag{2.7}
\]

Now let \(M\ge2\) and \(|t|\le\theta r_0\), \(0<\theta<1\). By (1.3),
\[
R_M(t):=\log E_{\mathcal Z}(t)+\sum_{m=2}^{M}\frac{F_{\mathcal Z}(m)}{m}t^m
=-\sum_{m=M+1}^{\infty}\frac{F_{\mathcal Z}(m)}{m}t^m.
\]
For each \(\rho\in\mathcal Z\), write \(x_\rho=|t/\rho|\le\theta r_0/|\rho|\le\theta<1\). Then
\[
|R_M(t)|
\le\sum_{\rho\in\mathcal Z}\sum_{m=M+1}^{\infty}\frac{x_\rho^m}{m}
\le\frac{1}{(M+1)(1-\theta)}\sum_{\rho\in\mathcal Z}x_\rho^{M+1}
\le\frac{\theta^{M+1}r_0^{M+1}}{(M+1)(1-\theta)}\sum_{\rho\in\mathcal Z}|\rho|^{-(M+1)}.
\]
Apply (2.7) with \(s=M+1\):
\[
\sum_{\rho\in\mathcal Z}|\rho|^{-(M+1)}
\le A(M+1)r_0^{-M}\left(\frac{\log(e r_0)}{M}+\frac{1}{M^2}\right).
\]
Multiplying gives exactly (1.6).

For (1.7), use \(|t/\rho|\le\theta\) and
\[
|\log(1-z)+z|\le\sum_{m=2}^{\infty}\frac{|z|^m}{m}\le\frac{|z|^2}{2(1-|z|)}
\qquad(|z|\le\theta<1).
\]
Therefore
\[
|\log E_{\mathcal Z}(t)|
\le\sum_{\rho\in\mathcal Z}\left|\log\!\left(1-\frac t\rho\right)+\frac t\rho\right|
\le\frac{\theta^2r_0^2}{2(1-\theta)}\sum_{\rho\in\mathcal Z}|\rho|^{-2}
\le\frac{A\,r_0\,\theta^2}{1-\theta}\bigl(\log(e r_0)+1\bigr),
\]
where (2.7) at \(s=2\) was used in the last step. This proves Theorem 3. \(\square\)

### 2.5 Proof of Theorem 4

The case \(\mathcal Z_*=\varnothing\) is included by setting \(F_*=0\) and \(E_*=1\); below write \(Z_n\) for the nonempty ones. First, for fixed \(0<\theta<1\) and \(|t|\le\theta r_0\), the truncation bound (1.6) with the uniform constants \(A,r_0\) is valid for every \(\mathcal Z_n\) and for \(\mathcal Z_*\). For any fixed integer \(M\ge2\),
\[
\log E_{\mathcal Z_n}(t)-\log E_{\mathcal Z_*}(t)
=-\sum_{m=2}^{M}\frac{F_{\mathcal Z_n}(m)-F_{\mathcal Z_*}(m)}{m}t^m
-\bigl(R^{(n)}_M(t)-R^{(*)}_M(t)\bigr).
\]
By (1.9) the finite sum tends to \(0\) as \(n\to\infty\), while each remainder is bounded by \(B_M(A,r_0,\theta)\). Hence
\[
\limsup_{n\to\infty}\left|\log E_{\mathcal Z_n}(t)-\log E_{\mathcal Z_*}(t)\right|
\le 2B_M(A,r_0,\theta).
\]
Letting \(M\to\infty\) gives \(B_M\to0\) (since \(\theta<1\)), so
\[
\log E_{\mathcal Z_n}(t)\longrightarrow \log E_{\mathcal Z_*}(t)
\quad\text{for }|t|<r_0,
\tag{2.8}
\]
and the convergence is uniform on every \(|t|\le\theta r_0\), \(0<\theta<1\).

Next we show that the family \(\{E_{\mathcal Z_n}\}\) is uniformly bounded on compact subsets of \(\mathbb C\). For \(|t|\le R\), \(R\ge1\), split the product (1.2) into \(|\rho|\le2R\) and \(|\rho|>2R\). For the tail, (2.1) gives
\[
\sum_{|\rho|>2R}\left|\log\!\left(1-\frac t\rho\right)+\frac t\rho\right|
\le R^2\sum_{\rho\in\mathcal Z_n}|\rho|^{-2}\le A\,R^2\,2r_0^{-1}\bigl(\log(er_0)+1\bigr).
\]
For \(|\rho|\le2R\), the number of factors is at most \(N_{\mathcal Z_n}(2R)\le 2AR\log(2eR)\), and
\[
\left|\left(1-\frac t\rho\right)e^{t/\rho}\right|
\le\left(1+\frac{R}{r_0}\right)e^{R/r_0},
\]
so their product has logarithm of modulus at most
\[
2AR\log(2eR)\left[\log\!\left(1+\frac{R}{r_0}\right)+\frac{R}{r_0}\right].
\]
Thus, with a constant \(M_A(R)\) depending only on \(A,r_0,R\) and not on \(n\),
\[
|E_{\mathcal Z_n}(t)|\le M_A(R)\qquad(|t|\le R).
\tag{2.9}
\]
By Montel's theorem the sequence is normal. Any locally uniform subsequential limit is entire and, by (2.8), equals \(E_{\mathcal Z_*}\) on the nonempty open disc \(|t|<r_0\); by the identity theorem it equals \(E_{\mathcal Z_*}\) everywhere. Since every subsequence has a further subsequence converging to \(E_{\mathcal Z_*}\), the full sequence converges locally uniformly on \(\mathbb C\) to \(E_{\mathcal Z_*}\). This is part 1.

Part 2 is the standard Hurwitz–Rouché consequence of local uniform convergence of entire functions. If \(\rho\) is a zero of \(E_{\mathcal Z_*}\) of multiplicity \(m\), choose a small circle around \(\rho\) containing no other zero of \(E_{\mathcal Z_*}\) and on which \(E_{\mathcal Z_*}\neq0\); Rouché's theorem gives exactly \(m\) zeros of \(E_{\mathcal Z_n}\) inside for all large \(n\). Conversely, any sequence of zeros \(z_n\in\mathcal Z_n\) converging to a finite point \(z\) satisfies \(E_{\mathcal Z_*}(z)=0\) by Hurwitz. The argument principle on the boundary of \(V\) gives (1.10). This proves part 2.

For part 3, if the moments agree for \(2\le m\le M_n\), the finite sum in the displayed difference vanishes and both remainder terms are bounded by \(B_{M_n}(A,r_0,\theta)\); hence on \(|t|\le\theta r_0\),
\[
|\log E_{\mathcal Z_n}(t)-\log E_{\mathcal Z_*}(t)|\le2B_{M_n}.
\]
By (1.7), both logarithms have modulus at most \(C_A(r_0,\theta)\); since \(|e^a-e^b|\le e^{\max(\Re a,\Re b)}|a-b|\), this yields (1.11). This completes the proof of Theorem 4. \(\square\)

### 2.6 Proof of Corollaries 5 and 6

Corollary 5 is Theorem 2 applied to \(F_{\mathcal Z_\xi}(m)\) together with archived Proposition 2.7 and archived Corollary 4.6 (which gives the labelled RH reformulation). Note that no assertion about the truth of RH is used.

Corollary 6 combines archived `smy55x32g/m7` Theorem 1.1/Corollary 1.4 with Theorem 2 and Theorem 4; the empty-target statement follows by the same proof as Theorem 4 with \(F_*=0\), \(E_*=1\). \(\square\)

---

## 3. Explicit numerical corroboration

The deterministic script `verify.py` checks the following finite and infinite instances (numerics are corroboration only; the proofs are above):

- **Finite model** \(\mathcal Z_{\mathrm{fin}}=\bigcup_{\gamma\in\{2,3,5\}}\mathcal O(\tfrac14,\gamma)\subset\{0<\Re z<1\}\), \(12\) points, invariant under conjugation and \(z\mapsto1-z\), with
  \[
  r_0=\frac{\sqrt{65}}{4}\approx2.0155644371.
  \]
  The script checks the counting bound \(N(R)\le A R\log(eR)\) at all jumps with \(A=1.3\), verifies (1.3) directly against the product for \(M=2,4,8,12\) on a grid of \(|t|\le0.49r_0\), and confirms the error is below the explicit bound (1.6). For \(M=12\) the observed maximum error is about \(1.0\times10^{-5}\), while \(B_{12}\approx9.5\times10^{-5}\).
- **Infinite geometric model** \(\mathcal Z_{\mathrm{geom}}=\bigcup_{k\ge1}\mathcal O(\tfrac14,4^k)\), for which \(r_0=\sqrt{257}/4\approx4.0078048855\) and the bound \(N(R)\le R\log(eR)\) (\(R\ge1\)) is certified; the tail of \(\sum|\rho|^{-2}\) after \(K=7\) orbits is at most \(9.9\times10^{-10}\). The script checks the truncation bound (1.6) for this infinite model (using that tail estimate) and checks that the canonical products of the finite orbit truncations converge rapidly at sample points, illustrating Theorem 4.
- **Finite prefixes do not suffice:** using the two explicit \(8\)- and \(12\)-zero models of archived `smy55x32g/m7` (their Models C and D), the script verifies \(F(2)=1.2\), \(F(3)=-0.7\) for both while \(F(4)\) equals about \(25.9973\) and \(9.1735\), respectively, confirming that distinct off-line finite models can share a finite integer prefix but separate at the next integer moment, in agreement with Theorem 2.
- **Counting integral (2.6):** verified by deterministic high-precision quadrature with `mpmath`.

The saved output is `verification_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 4. Scope, limitations, and what is not claimed

1. **RH is untouched.** The theorems are statements about abstract admissible zero multisets. Corollary 5 is an equivalence in the sense of zero-set reformulations; it neither proves nor assumes RH.
2. **Complex moments versus integer moments.** Archived Theorem 4.5 uses all complex \(w\) with \(\Re w>1\). Theorem 2 is a strict strengthening in the exponent variable (a cofinite tail of positive integers suffices) but contains no information about \(F_{\mathcal Z}(w)\) at noninteger \(w\); conversely it does not construct a model from finite data.
3. **Finite prefix nonuniqueness is archived input.** The existence of finite off-line models matching any finite compatible moment list is `smy55x32g/m7`, not reproved here. Only the infinite-tail rigidity and the limiting-model convergence are new.
4. **No convergence without uniform bounds.** Theorem 4 assumes uniform lower bounds on moduli and an explicit counting bound \(N(R)\le A R\log(eR)\). Without such bounds zeros can escape to \(0\) or \(\infty\) or accumulate, and no locally convergent limit is forced; the theorem deliberately makes these hypotheses explicit.
5. **Quantitative reconstruction is only on the zero-free disc.** The bound (1.6)/(1.11) concerns the canonical product and its logarithm on \(|t|<r_0\). It does not claim numerical stability of individual zeros located on the boundary \(|t|=r_0\); locating zeros quantitatively would require separate lower-bound/Rouché estimates not established here.
6. **Numerical checks.** The script uses floating-point arithmetic for corroboration and exact/high-precision quadrature only for (2.6); all inequalities asserted in the text are proved analytically. No literature-priority claim is made: Hadamard canonical products, Hurwitz/Rouché/Montel theorems and Stieltjes integration are classical tools. The archived admissibility framework is the project input; the cofinite determinacy, explicit truncation constants and limiting-model theorem are derived here.

---

## Appendix: Notation summary

| Symbol | Meaning |
|---|---|
| \(\mathcal Z\) | admissible zero multiset (A1)–(A3) |
| \(r_0(\mathcal Z)\) | \(\min_{\rho\in\mathcal Z}|\rho|\) |
| \(N_{\mathcal Z}(R)\) | \(\#\{\rho\in\mathcal Z:|\rho|\le R\}\) |
| \(F_{\mathcal Z}(w)\) | \(\sum_{\rho\in\mathcal Z}\rho^{-w}\) for \(\Re w>1\); \(F_{\mathcal Z}(m)\) for integer \(m\ge2\) |
| \(E_{\mathcal Z}(t)\) | genus-one canonical product \(\prod_{\rho}(1-t/\rho)e^{t/\rho}\) |
| \(A\) | explicit constant in \(N_{\mathcal Z}(R)\le A R\log(eR)\) |
| \(B_M,C_A\) | explicit remainder bounds (1.6), (1.7) |
