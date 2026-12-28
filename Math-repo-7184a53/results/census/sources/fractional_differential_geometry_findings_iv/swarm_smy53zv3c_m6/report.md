# Sharp spectral-dimension threshold for fractional resistance on discrete $d$-tori

**Member:** `m6` — **swarm:** `smy53zv3c` — **direction:** `d2` (Part V / DG5, higher-dimensional discrete tori and spectral-dimension threshold).

**Status.** Complete, self-contained theorem with proof, explicit constants, and deterministic verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made; provenance is separated in `sources.md`.

---

## 0. Result

Let $d\ge 1$, $N\ge 3$, and let $T_N^{(d)}=(\mathbb Z/N\mathbb Z)^d$ be the $d$-dimensional discrete torus with its nearest-neighbour graph. Thus each vertex has $2d$ neighbours $\pm e_1,\dots,\pm e_d$, and $L_N^{(d)}$ is the combinatorial graph Laplacian. For $s>0$ let
\[
L_N^{(d),s}:=\sum_{k\in\mathbb Z_N^d\setminus\{0\}}\lambda_{N,k}^{\,s}\,\phi_k\phi_k^*
\]
be the spectral fractional graph Laplacian of Part V of the archived volume, where
\[
\lambda_{N,k}=4\sum_{i=1}^d\sin^2\!\left(\frac{\pi k_i}{N}\right)>0
\quad(k\in\mathbb Z_N^d\setminus\{0\}),\qquad
\phi_k(x)=N^{-d/2}e^{2\pi i\,k\cdot x/N}.
\]
Let
\[
R_s^{(d,N)}:=\bigl(e_0-e_{e_1}\bigr)^{\mathsf T}\bigl(L_N^{(d),s}\bigr)^+
\bigl(e_0-e_{e_1}\bigr)
\]
be the fractional resistance between two adjacent vertices (all adjacent pairs are equivalent by translation and coordinate permutation). Put
\[
s_c(d):=\frac d2+1,\qquad
\omega_{d-1}:=\frac{2\pi^{d/2}}{\Gamma(d/2)}
\]
(the area of the unit sphere $S^{d-1}\subset\mathbb R^d$; for $d=1$, $\omega_0=2$), and for $\sigma>d/2$ let
\[
Z_d(\sigma):=\sum_{k\in\mathbb Z^d\setminus\{0\}}|k|^{-2\sigma}
\]
be the Epstein zeta function of the cubic lattice.

**Theorem.**
1. **(Exact Fourier formula.)** For every $d\ge1$, $N\ge3$ and $s>0$,
   \[
   R_s^{(d,N)}
   =4^{1-s}N^{-d}\sum_{k\in\mathbb Z_N^d\setminus\{0\}}
   \frac{\sin^2(\pi k_1/N)}
   {\left(\sum_{i=1}^d\sin^2(\pi k_i/N)\right)^s}>0.
   \tag{0.1}
   \]
2. **(Subcritical regime, $0<s<s_c(d)=d/2+1$.)** The limit
   \[
   C_{d,s}:=\lim_{N\to\infty}R_s^{(d,N)}
   =4^{1-s}\int_{[0,1]^d}
   \frac{\sin^2(\pi x_1)}
   {\left(\sum_{i=1}^d\sin^2(\pi x_i)\right)^s}\,dx
   \tag{0.2}
   \]
   exists and is finite. In particular $C_{d,1}=1/d$; thus the classical adjacent effective resistance on the $d$-dimensional torus converges to $1/d$ (namely $1$ for $d=1$, $1/2$ for $d=2$, $1/3$ for $d=3$).
3. **(Critical regime, $s=s_c(d)=d/2+1$.)** As $N\to\infty$,
   \[
   R_{s_c(d)}^{(d,N)}
   =\frac{\omega_{d-1}}{d\,(4\pi)^{d/2}}\log N+O(1)
   =\frac{2}{d\,\Gamma(d/2)(4\pi)^{d/2}}\log N+O(1).
   \tag{0.3}
   \]
   In particular the critical constants are $1/\pi$ for $d=1$, $1/(4\pi)$ for $d=2$, $1/(6\pi^2)$ for $d=3$, and $1/(32\pi^2)$ for $d=4$.
4. **(Supercritical regime, $s>s_c(d)$.)** As $N\to\infty$,
   \[
   \frac{R_s^{(d,N)}}{N^{2s-d-2}}
   \longrightarrow
   A_{d,s}:=\frac{4^{1-s}\pi^{2-2s}}{d}\,Z_d(s-1).
   \tag{0.4}
   \]
   Equivalently, $A_{d,s}=4^{1-s}\pi^{2-2s}\sum_{k\ne0}k_1^2|k|^{-2s}$. For $d=1$ this is the archived formula $2\cdot4^{1-s}\pi^{2-2s}\zeta(2s-2)$; at $d=1,s=2$ it gives $A_{1,2}=1/12$.

Thus the spectral-dimension threshold for adjacent fractional resistance on the $d$-dimensional discrete torus is exactly
\[
\boxed{\ s_c(d)=\frac d2+1\ },
\]
with three regimes: a finite continuum limit below $s_c$, logarithmic growth with the exact coefficient above at $s_c$, and the power growth $N^{2s-d-2}$ times an Epstein-zeta constant above $s_c$. This resolves the higher-dimensional discrete-torus part of Part V, open point 3 (and recovers the archived $d=1$ Theorem 3.9 as the case $d=1$).

---

## 1. Setting and exact formula

For $N\ge3$ the torus graph $T_N^{(d)}$ is simple, connected and $2d$-regular. Its Laplacian acts on $f:\mathbb Z_N^d\to\mathbb C$ by
\[
(L_N^{(d)}f)(x)=2d\,f(x)-\sum_{i=1}^d\bigl(f(x+e_i)+f(x-e_i)\bigr).
\]
The functions $\phi_k(x)=N^{-d/2}e^{2\pi i k\cdot x/N}$, $k\in\mathbb Z_N^d$, form an orthonormal eigenbasis with
\[
L_N^{(d)}\phi_k=\lambda_{N,k}\phi_k,\qquad
\lambda_{N,k}=2d-2\sum_{i=1}^d\cos\!\left(\frac{2\pi k_i}{N}\right)
=4\sum_{i=1}^d\sin^2\!\left(\frac{\pi k_i}{N}\right).
\]
Only $k=0$ has $\lambda_{N,0}=0$, since $N\ge3$. By diagonalising the real symmetric matrix $L_N^{(d)}$,
\[
(L_N^{(d),s})^+
 =\sum_{k\ne0}\lambda_{N,k}^{-s}\phi_k\phi_k^*,
\]
where $\phi_k\phi_k^*$ is the orthogonal projection onto $\mathbb C\phi_k$. Therefore
\[
\begin{aligned}
R_s^{(d,N)}
&=\sum_{k\ne0}\lambda_{N,k}^{-s}
   \bigl|\langle e_0-e_{e_1},\phi_k\rangle\bigr|^2\\
&=\sum_{k\ne0}\lambda_{N,k}^{-s}N^{-d}\bigl|1-e^{2\pi i k_1/N}\bigr|^2\\
&=N^{-d}\sum_{k\ne0}
  \frac{4\sin^2(\pi k_1/N)}
       {\left(4\sum_{i=1}^d\sin^2(\pi k_i/N)\right)^s},
\end{aligned}
\]
which is (0.1). Every summand is nonnegative (the numerator vanishes only when $k_1=0$), and the term $k=e_1$ is strictly positive, so $R_s^{(d,N)}>0$ for all $s>0$.

---

## 2. Lattice lemmas

We use the standard Euclidean norm $|k|=(\sum_i k_i^2)^{1/2}$ on $\mathbb Z^d$.

**Lemma 2.1 (lattice point count and critical harmonic sum).**
*For every $d\ge1$, as $R\to\infty$,*
\[
\sum_{\substack{k\in\mathbb Z^d\\1\le |k|\le R}}\frac1{|k|^d}
 =\omega_{d-1}\log R+O(1).
\tag{2.1}
\]
*Moreover, for every $s>s_c(d)=d/2+1$,*
\[
\sum_{k\in\mathbb Z^d\setminus\{0\}}k_1^2|k|^{-2s}
 =\frac1d\,Z_d(s-1),
\tag{2.2}
\]
*and $Z_d(s-1)<\infty$.*

**Proof.** Let $A(t)=\#\{k\in\mathbb Z^d:|k|\le t\}$. Comparing the union of unit cubes centred at lattice points with balls of radii $t-\sqrt d/2$ and $t+\sqrt d/2$ gives, for $t\ge1$,
\[
A(t)=\frac{\omega_{d-1}}{d}\,t^d+O(t^{d-1}).
\tag{2.3}
\]
Indeed, the volume of the union of cubes $\bigcup_{k\in\mathbb Z^d}(k+[-1/2,1/2]^d)$ that intersect the ball of radius $t$ lies between the volumes of balls of radii $t-\sqrt d/2$ and $t+\sqrt d/2$, and the difference of the two volumes is $O(t^{d-1})$.

Put $M(R)=\#\{k:1\le|k|\le R\}=A(R)-1$. By summation by parts (Stieltjes integration),
\[
\sum_{1\le|k|\le R}\frac1{|k|^d}
 =\frac{A(R)-1}{R^d}
  +d\int_1^R\frac{A(t)-1}{t^{d+1}}\,dt.
\]
Inserting (2.3) yields
\[
\sum_{1\le|k|\le R}\frac1{|k|^d}
 =\frac{\omega_{d-1}}d+O(R^{-1})
  +\omega_{d-1}\int_1^R\frac{dt}{t}
  +O\!\left(\int_1^R t^{-2}\,dt\right)
 =\omega_{d-1}\log R+O(1),
\]
which is (2.1).

For (2.2), the ball $\{1\le|k|\le R\}$ is invariant under permutations of coordinates and sign changes, so for each $R$
\[
\sum_{1\le|k|\le R}k_1^2|k|^{-(d+2)}
 =\frac1d\sum_{1\le|k|\le R}|k|^2|k|^{-(d+2)}
 =\frac1d\sum_{1\le|k|\le R}|k|^{-d}.
\]
Letting $R\to\infty$ and using (2.1) with the sum \(\sum_{|k|>R}k_1^2|k|^{-2s}\le \sum_{|k|>R}|k|^{2-2s}\) shows the convergence when $2s-d-2>0$, i.e. $s>s_c(d)$, and gives (2.2) after replacing the exponent $d+2$ by $2s$ in the definition $Z_d(s-1)=\sum_{k\ne0}|k|^{2-2s}$. $\square$

**Lemma 2.2 (corner integrability).**
*Let $s>0$ and $f_s(x):=\sin^2(\pi x_1)\bigl(\sum_{i=1}^d\sin^2(\pi x_i)\bigr)^{-s}$ for $x\in[0,1]^d\setminus\{0,1\}^d$. Then $f_s\in L^1([0,1]^d)$ if and only if $s<s_c(d)=d/2+1$.*

**Proof.** Away from the $2^d$ corners $\{0,1\}^d$ the denominator is bounded away from $0$, so $f_s$ is continuous and bounded there. Near a corner $c\in\{0,1\}^d$, put $y_i=|x_i-c_i|\in[0,1/2]$. Since $2y_i\le\sin(\pi y_i)\le \pi y_i$ for $0\le y_i\le1/2$, we have
\[
\sin^2(\pi x_i)=\sin^2(\pi y_i)\asymp y_i^2,
\qquad
\sum_{i=1}^d\sin^2(\pi x_i)\asymp |y|^2,
\]
and hence
\[
f_s(x)\asymp \frac{y_1^2}{|y|^{2s}}\le |y|^{2-2s}.
\]
Integrating in polar coordinates around the corner gives
\[
\int_0^\varepsilon r^{d-1}r^{2-2s}\,dr<\infty
\quad\Longleftrightarrow\quad d+1-2s>-1
\quad\Longleftrightarrow\quad s<\frac d2+1.
\]
The numerator only improves the bound; for a lower bound take $y_1\asymp |y|$ in a cone, so the condition is also necessary. $\square$

---

## 3. Proof of the subcritical limit (Theorem part 2)

Assume $0<s<s_c(d)$. By Lemma 2.2, $f_s\in L^1([0,1]^d)$. Set $f_s=0$ at the corners (this changes nothing in the integral). Using the representatives $k_i\in\{0,\dots,N-1\}$ of $\mathbb Z_N^d$,
\[
R_s^{(d,N)}=N^{-d}\sum_{k\in\mathbb Z_N^d\setminus\{0\}}f_s(k/N)
=N^{-d}\sum_{k\in\mathbb Z_N^d}f_s(k/N),
\tag{3.1}
\]
because at $k=0$ we set $f_s(0)=0$. We claim that
\[
\lim_{N\to\infty}N^{-d}\sum_{k\in\mathbb Z_N^d}f_s(k/N)
 =\int_{[0,1]^d}f_s(x)\,dx.
\tag{3.2}
\]

To prove (3.2), fix $M\ge2$ large and split $[0,1]^d$ into the union of the $2^d$ corner cubes of radius $1/M$ and the complement. On the complement (at distance $\ge1/M$ from every corner), $f_s$ is bounded, and its truncation $f_s^{(M)}:=f_s\,\mathbf 1_{\{\mathrm{dist}(x,\{0,1\}^d)\ge1/M\}}$ is bounded and Riemann integrable. Hence its Riemann sums converge to its integral. The difference between the grid sum of $f_s$ and of $f_s^{(M)}$ is supported on grid points $k$ whose scaled coordinate lies within $1/M$ of a corner. Near each corner we have $f_s(k/N)\le C(|l|/N)^{2-2s}$ where $l$ is the integer vector of distances to that corner (in coordinates $k_i$ or $N-k_i$). For $N\ge2M$, every contributing grid point satisfies $|l|\le 2\sqrt d\,N/M$. For $s<s_c(d)$ the exponent $\beta:=2-2s$ satisfies $d+\beta>0$, and the dyadic shell estimate (or comparison with an integral) gives
\[
\sum_{1\le|l|\le R}|l|^{\beta}\le C R^{d+\beta}\qquad(\beta>-d,\ R\ge1).
\]
Therefore the contribution of one corner is at most
\[
N^{-d}\sum_{1\le|l|\le 2\sqrt d\,N/M}C\left(\frac{|l|}{N}\right)^{\beta}
 \le C'N^{-d-\beta}\left(\frac{2\sqrt d\,N}{M}\right)^{d+\beta}
 =C''M^{-(d+\beta)}\longrightarrow0
\]
as $M\to\infty$, uniformly in $N\ge 2M$. Taking first $N\to\infty$ with $M$ fixed and then $M\to\infty$ gives (3.2). This proves (0.2).

For $s=1$, the identity
\[
\sum_{j=1}^d\int_{[0,1]^d}
 \frac{\sin^2(\pi x_j)}{\sum_{i=1}^d\sin^2(\pi x_i)}\,dx
 =\int_{[0,1]^d}1\,dx=1
\]
and permutation symmetry show that each summand integral equals $1/d$. Since $4^{1-1}=1$, we get $C_{d,1}=1/d$. (For $d=1$ this is the classical limit $(N-1)/N\to1$ of the adjacent resistance of a cycle.)

---

## 4. Proof of the critical asymptotic (Theorem part 3)

Let $s=s_c(d)=d/2+1$. For $N$ large, choose for each residue class in $\mathbb Z_N^d$ a signed representative $k\in\mathbb Z^d$ with $|k_i|\le N/2$ and $k_i$ congruent to the class modulo $N$ (with any fixed convention at $|k_i|=N/2$; the summand depends only on $\sin^2(\pi k_i/N)$). Call this box $\mathcal B_N$. The summand in (0.1) is an even function of each $k_i$ and satisfies
\[
\sin^2\!\left(\frac{\pi(N-k_i)}N\right)=\sin^2\!\left(\frac{\pi k_i}N\right),
\]
so it is well-defined in terms of the signed representatives.

Split the sum into the points $|k|\le N/4$ and the rest. For $|k|\le N/4$ we are away from the fringe of the box, and every integer vector $k\in\mathbb Z^d$ with $1\le|k|\le N/4$ occurs exactly once. Since $|k_i|/N\le1/4$, Taylor expansion gives uniformly
\[
\sin^2\!\left(\frac{\pi k_i}{N}\right)
 =\frac{\pi^2 k_i^2}{N^2}\left(1+O\!\left(\frac{|k_i|^2}{N^2}\right)\right),
\]
and summing over $i$,
\[
\sum_{i=1}^d\sin^2\!\left(\frac{\pi k_i}{N}\right)
 =\frac{\pi^2|k|^2}{N^2}\left(1+O\!\left(\frac{|k|^2}{N^2}\right)\right).
\]
Consequently, at $s=d/2+1$,
\[
\begin{aligned}
N^{-d}4^{1-s}
 \frac{\sin^2(\pi k_1/N)}
 {\left(\sum_i\sin^2(\pi k_i/N)\right)^s}
 &=4^{1-s}\pi^{2-2s}N^{2s-d-2}\frac{k_1^2}{|k|^{2s}}
   \left(1+O\!\left(\frac{|k|^2}{N^2}\right)\right)\\
 &=4^{1-s}\pi^{2-2s}\frac{k_1^2}{|k|^{d+2}}
   \left(1+O\!\left(\frac{|k|^2}{N^2}\right)\right),
\end{aligned}
\tag{4.1}
\]
because $2s-d-2=0$. The accumulated relative error on $1\le|k|\le N/4$ is bounded by
\[
C N^{-2}\sum_{1\le|k|\le N/4}\frac{k_1^2}{|k|^d}
 \le C N^{-2}\sum_{1\le|k|\le N/4}|k|^{2-d}
 \le C'N^{-2}N^2=O(1),
\tag{4.2}
\]
using \(\sum_{1\le|k|\le R}|k|^{2-d}=O(R^2)\) (the exponent \(2-d>-d\)).

For the main sum, Lemma 2.1 gives exactly
\[
\begin{aligned}
\sum_{1\le|k|\le N/4}\frac{k_1^2}{|k|^{d+2}}
 &=\frac1d\sum_{1\le|k|\le N/4}\frac1{|k|^d}\\
 &=\frac{\omega_{d-1}}d\log(N/4)+O(1)
 =\frac{\omega_{d-1}}d\log N+O(1).
\end{aligned}
\tag{4.3}
\]

It remains to bound the tail $|k|>N/4$ in $\mathcal B_N$. For such $k$, since $|k_i|\le N/2$, we have $2|k_i|/N\le \sin(\pi|k_i|/N)$ for $|k_i|\le N/2$. Hence
\[
\sum_{i=1}^d\sin^2\!\left(\frac{\pi k_i}{N}\right)
 \ge4\sum_{i=1}^d\frac{k_i^2}{N^2}
 =\frac{4|k|^2}{N^2}
 >\frac14 .
\]
Therefore the denominator is bounded below by a positive constant, and each tail summand in (0.1) is bounded by an $N$-independent constant $C$; since there are at most $N^d$ residue classes,
\[
R_{s_c}^{(d,N)}\text{ tail}\le N^{-d}\cdot C N^d=O(1).
\tag{4.4}
\]
Combining (4.1)–(4.4),
\[
R_{s_c}^{(d,N)}
 =4^{1-s_c}\pi^{2-2s_c}\frac{\omega_{d-1}}d\log N+O(1).
\]
Now $s_c=d/2+1$, so $4^{1-s_c}=4^{-d/2}$ and $\pi^{2-2s_c}=\pi^{-d}$; hence
\[
4^{-d/2}\pi^{-d}\frac{\omega_{d-1}}d
 =\frac{2\pi^{d/2}}{d\,\Gamma(d/2)}\,\frac{1}{4^{d/2}\pi^d}
 =\frac{2}{d\,\Gamma(d/2)(4\pi)^{d/2}}.
\]
This proves (0.3) with an absolute $O(1)$ remainder (in fact our proof gives the explicit decomposition and a bound on the constant).

---

## 5. Proof of the supercritical limit (Theorem part 4)

Let $s>s_c(d)=d/2+1$. We use the same signed representatives and split at $|k|=N/4$:
\[
R_s^{(d,N)}
 =4^{1-s}N^{-d}\sum_{1\le|k|\le N/4}\frac{\sin^2(\pi k_1/N)}
 {\left(\sum_i\sin^2(\pi k_i/N)\right)^s}
 +\text{tail}.
\tag{5.1}
\]
For $1\le|k|\le N/4$, the Taylor expansion used in (4.1) gives
\[
N^{-d}4^{1-s}\frac{\sin^2(\pi k_1/N)}
 {\left(\sum_i\sin^2(\pi k_i/N)\right)^s}
 =4^{1-s}\pi^{2-2s}N^{2s-d-2}\frac{k_1^2}{|k|^{2s}}
 \left(1+O\!\left(\frac{|k|^2}{N^2}\right)\right).
\tag{5.2}
\]
Dividing (5.1) by $N^{2s-d-2}$ and using (5.2), the error from the Taylor factor is bounded by
\[
C N^{-2}\sum_{1\le|k|\le N/4}\frac{k_1^2}{|k|^{2s-2}}
 \le C N^{-2}\sum_{1\le|k|\le N/4}|k|^{4-2s}.
\tag{5.3}
\]
We claim (5.3) tends to $0$. Indeed, with exponent $\gamma:=4-2s$, we have $\gamma+d= d+4-2s$. Since $2s>d+2$, if $\gamma>-d$ then the sum is $O(N^{d+4-2s})$ and after multiplying by $N^{-2}$ it is $O(N^{d+2-2s})=o(1)$; if $\gamma=-d$ the sum is $O(\log N)$ and divided by $N^2$ is $o(1)$; if $\gamma<-d$ the sum is $O(1)$ and divided by $N^2$ is $o(1)$.

The scaled tail $N^{-(2s-d-2)}R_{\rm tail}$ is $O(N^{-(2s-d-2)})$ because, exactly as in (4.4), the tail of $R_s^{(d,N)}$ is $O(1)$ (the denominator is bounded below by $1/4$ for $|k|>N/4$, uniformly in $s$ for fixed $s$). Since $2s-d-2>0$, the scaled tail tends to $0$.

Finally, the truncated lattice sum converges by dominated convergence:
\[
\sum_{1\le|k|\le N/4}\frac{k_1^2}{|k|^{2s}}
 \longrightarrow \sum_{k\in\mathbb Z^d\setminus\{0\}}\frac{k_1^2}{|k|^{2s}}
 =\frac1d Z_d(s-1),
\]
where the equality is (2.2) and absolute convergence holds because $2s>d+2$. Combining these facts with (5.1)–(5.2) proves (0.4):
\[
\lim_{N\to\infty}\frac{R_s^{(d,N)}}{N^{2s-d-2}}
 =4^{1-s}\pi^{2-2s}\cdot\frac1d Z_d(s-1).
\]

---

## 6. Remarks and relation to prior work

* The theorem covers every dimension $d\ge1$. For $d=1$ it recovers the threshold $s=3/2$ and the leading asymptotics of the archived Part V Theorem 3.9 (for $d=1$, $Z_1(s-1)=2\zeta(2s-2)$ and $\omega_0=2$).
* For $d=2$ the threshold is $s=2$: the adjacent fractional resistance is bounded for $s<2$, grows as $N^{2s-4}$ for $s>2$, and at the integer order $s=2$ — where $L^2$ is a local bandwidth-$2$ operator — the pseudoinverse resistance still grows as $\frac{1}{4\pi}\log N+O(1)$.
* For $d=3$ the threshold is $s=5/2$ with critical constant $1/(6\pi^2)$.
* The proof uses only the finite-dimensional spectral calculus, elementary lattice-point estimates, and Riemann-sum convergence; no result from any other swarm member is used. The previously accepted cycle positivity report (`swarm_smy52qsdd_m6`) and six-vertex report (`swarm_smy518nlu_m5`) concern entrywise signs of $L^s$, not the resistance asymptotics on $d\ge2$ tori, and are not duplicated here.
* No claim of literature priority is made.

---

## 7. Deterministic verification

`verify.py` (run with Python 3; uses `numpy` and `mpmath`) performs deterministic checks:
1. Direct matrix construction of $L_N^{(d)}$ and its spectral fractional pseudoinverse for small tori confirms the exact Fourier formula (0.1) to machine precision.
2. Subcritical exact value $C_{d,1}=1/d$ for $d=1,2,3$ and the one-dimensional Beta-integral values for $s=1/2,3/4,1$ are checked against large-$N$ sums.
3. Critical constant $c_d=\omega_{d-1}/[d(4\pi)^{d/2}]$ is checked via the cancellation difference $(R(2N)-R(N))/\log2$ for $d=1,2,3,4$, agreeing to high precision.
4. Supercritical constants are checked against exact $A_{1,2}=1/12$, against the square-lattice Epstein identity $Z_2(2)=4\zeta(2)\beta(2)$ for $(d,s)=(2,3)$, and against a directly truncated three-dimensional lattice sum for $(d,s)=(3,4)$.
5. Positivity of all computed resistances is checked throughout.

The saved output ends with `ALL CHECKS PASSED`.
