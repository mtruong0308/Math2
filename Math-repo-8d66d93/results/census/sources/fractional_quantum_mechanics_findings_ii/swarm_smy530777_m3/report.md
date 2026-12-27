# Imaginary-time positivity thresholds for spectral fractional Laplacians on finite cycles

**Member:** m3, swarm `smy530777`  
**Direction:** d2 (QM3, imaginary-time positivity on finite cycles)  
**Status:** self-contained finite-dimensional theorem with complete proof, explicit failure time, and deterministic numerical verification in `verify.py` / `verification_output.txt`. This settles open point 4 of the archived report `.ultramath/smy3ieoz7/m7/report.md`.

## 0. Result

Let $N\ge 2$ and let $C_N$ be the $N$-cycle with the standard combinatorial discrete Laplacian
\[
L_N:=2I-S-S^{-1},
\]
where $(Su)_n=u_{n+1}$ on $\ell^2(\mathbb Z_N;\mathbb C)$. For $\alpha>0$, let
\[
L_N^{(\alpha)}:=L_N^{\alpha/2}
\]
be the spectral fractional Laplacian, defined by functional calculus. Consider the imaginary-time semigroup
\[
K_{N,\alpha}(t):=e^{-tL_N^{(\alpha)}},\qquad t\ge 0.
\]

**Main theorem (complete positivity threshold).**

1. If $N\in\{2,3\}$, then for every $\alpha>0$ and every $t>0$, all entries of $K_{N,\alpha}(t)$ are strictly positive.
2. If $N\ge 4$, then:
   - for every $0<\alpha\le 2$ and every $t>0$, all entries of $K_{N,\alpha}(t)$ are strictly positive;
   - for every $\alpha>2$, the matrix $K_{N,\alpha}(t)$ has a strictly negative entry for some explicit $t>0$ (given in (4.6)–(4.7) below).

Equivalently, for $N\ge4$ the semigroup is entrywise nonnegative for all $t\ge0$ if and only if $0<\alpha\le2$; for $N=2,3$ it is nonnegative for all $t\ge0$ and every $\alpha>0$. Here "entrywise" refers to the standard vertex basis of $\ell^2(\mathbb Z_N)$.

---

## 1. Definitions and exact Fourier spectrum

Put $\theta_j:=2\pi j/N$ for $j=0,\dots,N-1$. The discrete Fourier vectors diagonalize $S$, and hence $L_N$, with eigenvalues
\[
\lambda_j=2-2\cos\theta_j=4\sin^2\!\left(\frac{\pi j}{N}\right)\in[0,4],
\qquad \lambda_0=0.
\]
The spectral fractional operator $L_N^{(\alpha)}=L_N^{\alpha/2}$ therefore has eigenvalues
\[
\lambda_j^{\alpha/2}=\bigl(2\sin(\pi j/N)\bigr)^\alpha.
\]
It is convenient to write
\[
\beta:=\frac{\alpha}{2}>0.
\]
Then $L_N^\beta$ has eigenvalues $\lambda_j^\beta\ge0$.

Because $L_N$ is a circulant matrix, so is $L_N^\beta$. Let
\[
A_{N,\beta}(r):=(L_N^\beta)_{0,r}
   =\frac1N\sum_{j=0}^{N-1}\lambda_j^\beta e^{2\pi i jr/N},
   \qquad r\in\mathbb Z.
\tag{1.1}
\]
The kernel of the imaginary-time semigroup is
\[
K_{N,\alpha}(t)_{0,r}
   =:E_{N,\beta}(t;r)
   =\frac1N\sum_{j=0}^{N-1}e^{-t\lambda_j^\beta}e^{2\pi i jr/N}.
\tag{1.2}
\]
All entries are real because the spectrum is symmetric under $j\mapsto N-j$.

We use the archived spectral diagonalization from `.ultramath/smy3ieoz7/m7/report.md`, Theorem 2.1, only as the starting definition; all positivity statements below are proved here.

---

## 2. The distance-two trigonometric sum

For $r=2$ and $\beta>0$, (1.1) gives
\[
A_{N,\beta}(2)
 =\frac1N\sum_{j=0}^{N-1}\left(4\sin^2\frac{\pi j}{N}\right)^\beta
      \cos\frac{4\pi j}{N}
 =\frac{4^\beta}{N}S_N(\beta),
\tag{2.1}
\]
where the $j=0$ term vanishes for $\beta>0$, and
\[
S_N(\beta):=\sum_{j=1}^{N-1}
  \left(\sin^2\frac{\pi j}{N}\right)^\beta\cos\frac{4\pi j}{N}.
\tag{2.2}
\]

### Lemma 2.1 (sign of the distance-two sum)

Let $N\ge4$. Then, as a real-analytic function of the real variable $\beta$:
\[
S_N(0)=-1,\qquad S_N(1)=0,
\tag{2.3}
\]
and
\[
S_N(\beta)<0\quad(0<\beta<1),\qquad
S_N(\beta)>0\quad(\beta>1).
\tag{2.4}
\]
In particular,
\[
A_{N,\beta}(2)>0\quad\text{for every }N\ge4\text{ and every }\beta>1.
\tag{2.5}
\]

#### Proof

Set $M:=\lfloor N/2\rfloor$ and $x_j:=\sin^2(\pi j/N)$ for $1\le j\le M$. Pairing $j$ with $N-j$ in (2.2) yields
\[
S_N(\beta)=\sum_{j=1}^{M}a_j x_j^\beta,\qquad
a_j:=w_j\cos\frac{4\pi j}{N},
\tag{2.6}
\]
where $w_j=2$ except that $w_{N/2}=1$ when $N$ is even. The numbers
\[
0<x_1<x_2<\cdots<x_M\le1
\]
are distinct: $\sin^2(\pi j/N)$ is strictly increasing for $1\le j\le N/2$. Also $x_M=1$ when $N$ is even, and $x_M<1$ when $N$ is odd.

**Coefficient signs.** Since $w_j>0$, the signs of the nonzero $a_j$ are those of $\cos(4\pi j/N)$ for $0<4\pi j/N\le2\pi$. As $j$ increases, this cosine is positive on $(0,\pi/2)$, negative on $(\pi/2,3\pi/2)$, and positive on $(3\pi/2,2\pi]$. Deleting zero coefficients if necessary, the sequence $a_1,\dots,a_M$ therefore has at most two sign changes.

We use the following elementary form of Descartes' rule for exponential sums.

**Exponential Descartes lemma.** Let $\mu_1<\cdots<\mu_m$ be distinct real numbers and $c_1,\dots,c_m\in\mathbb R\setminus\{0\}$. Then
\[
F(t):=\sum_{j=1}^{m}c_j e^{\mu_j t}
\]
has at most $V(c_1,\dots,c_m)$ real zeros, counted with multiplicity, where $V$ is the number of sign changes $c_jc_{j+1}<0$.

*Proof of the lemma.* Induct on $m$. For $m=1$, $F$ never vanishes. If $V=0$, all $c_j$ have the same sign and $F$ has no zero. If $V\ge1$, let $k$ be the first index with $c_kc_{k+1}<0$. Set
\[
G(t):=F'(t)-\mu_kF(t)
     =\sum_{j\ne k}(\mu_j-\mu_k)c_j e^{\mu_j t}.
\]
The coefficients of $G$ have $V-1$ sign changes: for $j<k$ they are multiplied by the same sign $(\mu_j-\mu_k)<0$, while for $j>k$ the multipliers are positive; deleting the $k$-th term joins two coefficients of the same sign. Moreover, $H(t):=e^{-\mu_k t}F(t)$ has the same zeros as $F$ and $H'(t)=e^{-\mu_k t}G(t)$. Rolle's theorem, including multiplicity at multiple zeros, gives $Z(G)\ge Z(F)-1$. By induction
\[
Z(F)\le Z(G)+1\le (V-1)+1=V.
\]
This proves the lemma. $\square$

Returning to (2.6), after zero coefficients are deleted, the exponents $\log x_j$ are strictly increasing and the coefficient sequence has at most two sign changes. Hence
\[
\#\{\text{real zeros of }S_N,\text{ with multiplicity}\}\le2.
\tag{2.7}
\]

Next, at $\beta=0$, every $x_j^0=1$, so by (2.6) and the root-of-unity sum,
\[
S_N(0)=\sum_{j=1}^{N-1}\cos\frac{4\pi j}{N}
      =\operatorname{Re}\sum_{j=0}^{N-1}e^{2\pi i(2j)/N}-1=-1,
\tag{2.8}
\]
because $N\ge4$ does not divide $2$.

At $\beta=1$, using $\sin^2(\pi j/N)=(1-\cos\theta_j)/2$ and $\cos(4\pi j/N)=\cos(2\theta_j)$,
\[
S_N(1)=\frac12\sum_{j=1}^{N-1}
 \bigl(\cos2\theta_j-\cos\theta_j\cos2\theta_j\bigr).
\]
Now $\cos\theta_j\cos2\theta_j=\tfrac12(\cos3\theta_j+\cos\theta_j)$, and each of the sums $\sum_{j=0}^{N-1}\cos(k\theta_j)$ for $k=1,2,3$ vanishes since $N\ge4$ (the $j=0$ terms individually cancel in the displayed difference). Thus
\[
S_N(1)=0.
\tag{2.9}
\]

Finally, for large positive $\beta$, the largest $x_j$ dominates with a positive coefficient:
- if $N$ is even, $x_M=1$ and $a_M=\cos(2\pi)=1$, so $S_N(\beta)\to1>0$;
- if $N$ is odd, $M=(N-1)/2$ and
  \[
  a_M=2\cos\!\left(\frac{4\pi M}{N}\right)
      =2\cos\!\left(2\pi-\frac{2\pi}{N}\right)
      =2\cos\frac{2\pi}{N}>0
  \]
  for $N\ge5$, while $x_j<x_M$ for $j<M$, so $S_N(\beta)\sim a_M x_M^\beta>0$ as $\beta\to+\infty$.

Thus $S_N$ is negative at $\beta=0$, has a zero at $\beta=1$, and is eventually positive. Let $m$ be the multiplicity of the zero at $\beta=1$. Because the signs at $0$ and at $+\infty$ differ, the number of sign-changing (odd-multiplicity) zeros in $(0,\infty)$ is odd. If $m$ were even, another odd-multiplicity zero would be needed, giving total multiplicity at least $2+1=3$, impossible by (2.7). Hence $m$ is odd, and since total multiplicity is at most $2$, we get $m=1$. If there were any further zero, it would have to be simple (otherwise total multiplicity is at least $3$), giving two simple sign changes and hence the same sign at $0$ and at $+\infty$, a contradiction. Therefore $\beta=1$ is the only zero in $(0,\infty)$, and $S_N$ is negative on $(0,1)$ and positive on $(1,\infty)$. This proves (2.4)–(2.5). $\square$

---

## 3. Positivity for $0<\alpha\le2$: subordination

### Lemma 3.1 (strict positivity of the ordinary heat kernel)

For every $N\ge2$ and every $s>0$, every entry of $e^{-sL_N}$ is strictly positive.

#### Proof

Because $S$ and $S^{-1}$ commute,
\[
e^{-sL_N}=e^{-2s}e^{s(S+S^{-1})}
           =e^{-2s}e^{sS}e^{sS^{-1}}.
\tag{3.1}
\]
For any $i,j\in\mathbb Z_N$ there is $k\in\{0,\dots,N-1\}$ with $(S^k)_{ij}=1$. Hence
\[
(e^{sS})_{ij}=\sum_{n\ge0}\frac{s^n}{n!}(S^n)_{ij}
\]
contains the positive term with $n=k$ (or $n=0$ if $k=0$), so $e^{sS}$ has strictly positive entries; the same holds for $e^{sS^{-1}}$. A finite product of matrices with strictly positive entries has strictly positive entries. Since $e^{-2s}>0$, (3.1) proves the claim. $\square$

### Lemma 3.2 (subordination)

Let $0<\beta\le1$ and $t>0$. There exists a Borel probability measure $\nu_{t,\beta}$ on $[0,\infty)$ such that
\[
e^{-t x^\beta}=\int_{[0,\infty)}e^{-sx}\,\nu_{t,\beta}(ds)
\qquad(x\ge0),
\tag{3.2}
\]
and $\nu_{t,\beta}((0,\infty))>0$.

#### Proof

For $\beta=1$ take $\nu_{t,1}=\delta_t$. For $0<\beta<1$, the function $x\mapsto x^\beta$ is a Bernstein function on $[0,\infty)$, and $y\mapsto e^{-ty}$ is completely monotone; hence $x\mapsto e^{-tx^\beta}$ is completely monotone. By the classical Bernstein–Hausdorff–Widder theorem it is the Laplace transform of a positive finite Borel measure on $[0,\infty)$, which has total mass $1$ by evaluating at $x=0$. If the measure were concentrated at $0$, its Laplace transform would be identically $1$, contradicting $e^{-t}<1$ at $x=1$; thus it charges $(0,\infty)$. $\square$

### Corollary 3.3

For every $N\ge2$, every $0<\alpha\le2$ (that is, $0<\beta\le1$), and every $t>0$,
\[
\bigl(e^{-tL_N^\beta}\bigr)_{ij}>0
\qquad\text{for all }i,j\in\mathbb Z_N.
\tag{3.3}
\]

#### Proof

Spectral functional calculus and (3.2) give the matrix identity
\[
e^{-tL_N^\beta}
  =\int_{[0,\infty)}e^{-sL_N}\,\nu_{t,\beta}(ds).
\tag{3.4}
\]
Indeed, both sides are diagonal in the Fourier basis and have the same eigenvalue $e^{-t\lambda_j^\beta}$ on the $j$-th eigenvector. By Lemma 3.1, every entry of $e^{-sL_N}$ is strictly positive for $s>0$ and nonnegative for $s=0$. Since $\nu_{t,\beta}$ has positive mass on $(0,\infty)$, every entry in (3.4) is strictly positive. $\square$

---

## 4. Failure for $\alpha>2$ on every cycle $N\ge4$

Assume now that $N\ge4$ and $\alpha>2$, so $\beta=\alpha/2>1$. Put
\[
A:=L_N^\beta.
\]
By Lemma 2.1 and (2.1),
\[
A_{0,2}=A_{N,\beta}(2)=\frac{4^\beta}{N}S_N(\beta)>0.
\tag{4.1}
\]
Now $A$ is real symmetric, positive semidefinite, and has all eigenvalues $\lambda_j^\beta\le4^\beta$; hence
\[
\|A\|_{2\to2}\le4^\beta,\qquad \|A^2\|_{2\to2}\le16^\beta.
\tag{4.2}
\]
The second-order Taylor formula for the matrix exponential with integral remainder is
\[
e^{-tA}=I-tA+\int_0^t(t-s)e^{-sA}A^2\,ds.
\tag{4.3}
\]
Since $A\ge0$, $\|e^{-sA}\|_{2\to2}\le1$. Therefore the remainder $R(t)$ satisfies
\[
\|R(t)\|_{2\to2}\le\int_0^t(t-s)\|A^2\|\,ds
   \le \frac{t^2}{2}\,16^\beta.
\tag{4.4}
\]
Looking at the $(0,2)$ entry (with $0\ne2$ modulo $N$ for $N\ge4$), and using $I_{0,2}=0$,
\[
\bigl(e^{-tA}\bigr)_{0,2}
  \le -tA_{0,2}+\frac{t^2}{2}\,16^\beta.
\tag{4.5}
\]
Choose the explicit positive time
\[
t_*:=t_* (N,\alpha):=\frac{A_{0,2}}{16^\beta}
    =\frac{S_N(\beta)}{N\,4^\beta}>0.
\tag{4.6}
\]
Substitution in (4.5) gives
\[
\bigl(e^{-t_* L_N^\beta}\bigr)_{0,2}
  \le -\frac{A_{0,2}^{\,2}}{2\cdot16^\beta}<0.
\tag{4.7}
\]
Thus entrywise positivity fails. This proves the second assertion of the main theorem for $\alpha>2$.

*(In terms of the original order $\alpha=2\beta$, one may write
$t_*=(S_N(\alpha/2)/N)\,2^{-\alpha}$ since $4^\beta=2^{2\beta}=2^\alpha$.)*

---

## 5. The two exceptional cycle sizes $N=2,3$

For $N=2$ and $N=3$, $L_N$ has only one positive eigenvalue.

- If $N=2$, the eigenvalues of $L_2=2I-2S$ are $0$ and $4$. Let $P_0$ be the orthogonal projection onto the constants. Then
  \[
  L_2^{(\alpha)}=4^{\alpha/2}(I-P_0)=2^\alpha(I-P_0).
  \]
  Consequently
  \[
  e^{-tL_2^{(\alpha)}}=P_0+e^{-t\,2^\alpha}(I-P_0),
  \]
  whose diagonal entries are $\frac12(1+e^{-t2^\alpha})>0$ and whose off-diagonal entries are $\frac12(1-e^{-t2^\alpha})>0$ for every $t>0$.
- If $N=3$, the eigenvalues of $L_3$ are $0,3,3$. Thus
  \[
  L_3^{(\alpha)}=3^{\alpha/2}(I-P_0),
  \qquad
  e^{-tL_3^{(\alpha)}}=P_0+e^{-t\,3^{\alpha/2}}(I-P_0).
  \]
  The diagonal entries are $\frac13+\frac23e^{-t3^{\alpha/2}}>0$, and the off-diagonal entries are $\frac13-\frac13e^{-t3^{\alpha/2}}>0$ for every $t>0$.

Since these hold for every $\alpha>0$, both exceptional cases are settled.

---

## 6. Proof of the main theorem

Combine the preceding sections.

- For $N=2,3$: Section 5 gives strict positivity for all $t>0$ and all $\alpha>0$.
- For $N\ge4$ and $0<\alpha\le2$: Corollary 3.3 gives strict positivity for all $t>0$.
- For $N\ge4$ and $\alpha>2$: (4.7) gives a strictly negative $(0,2)$-entry at the explicit time $t_*$, so the semigroup cannot be entrywise nonnegative for all $t\ge0$.

At $t=0$ the matrix is the identity, which is entrywise nonnegative. This completes the proof. $\square$

---

## 7. Numerical verification

The deterministic script `verify.py` checks:

1. the root-of-unity identities $S_N(0)=-1$ and $S_N(1)=0$, and the exact sign split of $S_N(\beta)$ for $\beta<1$, $\beta=1$, $\beta>1$ over a range of cycle sizes and orders;
2. that the paired coefficient sequence in (2.6) has at most two sign changes (checking the hypothesis of the exponential Descartes lemma for $N=4,\dots,200$);
3. the Fourier identity (2.1) against direct spectral matrix powers;
4. strict positivity of $e^{-tL_N^{(\alpha)}}$ for $N=2,3$ at all tested orders and for $N\ge4$ with $\alpha\le2$;
5. strict positivity of $A_{N,\beta}(2)$ for $\beta>1$ and the explicit negative bound (4.7) at $t=t_*$ for $N=4,\dots,12$.

The full saved output is in `verification_output.txt`; it ends with `ALL CHECKS PASSED`. The numerical checks corroborate but do not replace the analytic proof above.

---

## 8. Scope and limitations

This result concerns only the finite-cycle spectral fractional Laplacian $L_N^{(\alpha)}=L_N^{\alpha/2}$ and entrywise positivity (positivity preserving / Markov property) of its imaginary-time semigroup. It does not assert anything about real-time evolution, unitary dynamics, other graphs, non-spectral fractional differences, or continuum limits. The finite-cycle exception at $N=2,3$ is genuine: on those graphs the nonzero eigenspace is one-dimensional, so $L_N^{(\alpha)}$ is always a scalar multiple of a complete-graph Markov generator, and positivity holds for all orders.

No claim of literature priority is made.

---

## 9. Provenance of inputs

- **Archived input:** `.ultramath/smy3ieoz7/m7/report.md`, §1.1–1.2 and Theorem 2.1 (definitions, cycle Fourier diagonalization, spectral fractional operator). Its §8 item 4 states the open positivity threshold addressed here.
- **Classical inputs:** finite-dimensional spectral theorem; Bernstein–Hausdorff–Widder theorem / subordination of complete Bernstein functions; root-of-unity sums; Rolle's theorem and Taylor's formula. The exponential Descartes lemma used in §2 is proved in full in this report.
- **New result of this report:** the complete threshold classification for all $N\ge2$ in §0 and §6, the exact distance-two sign theorem Lemma 2.1, and the explicit failure time and bound (4.6)–(4.7).
