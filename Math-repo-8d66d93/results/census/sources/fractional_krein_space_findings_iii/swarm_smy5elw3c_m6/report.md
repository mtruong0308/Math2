# A two-dimensional finite-size Weyl law for bandlimited Toeplitz compressions

**Member `m6`, swarm `smy5elw3c`, direction `d11`.**

**Status.** This report proves one narrow theorem (Theorem 1 below) with complete
proof, its Fourier–Galerkin corollary (Corollary 1), and an exact sharpness
statement (Theorem 2). All bounds have explicit constants. The deterministic
script `verify.py` (saved output in `verify_output.txt`, ending in
`ALL CHECKS PASSED`) corroborates the statements symbolically and numerically.
No literature-priority claim is made. Archived inputs and classical tools are
separated from the new material in `sources.md`.

---

## 1. Setting and statement of results

Let $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$. For $w\in L^1(\mathbb T^2)$
write
$$
\widehat w(k):=\frac1{(2\pi)^2}\int_{[0,2\pi]^2}w(\theta)e^{-ik\cdot\theta}\,d\theta,
\qquad k=(k_1,k_2)\in\mathbb Z^2 .
\tag{1.1}
$$
Let $d\ge0$ and suppose that
$$
w(\theta)=\sum_{\substack{k\in\mathbb Z^2\\ |k_1|\le d,\ |k_2|\le d}}
\widehat w(k)e^{ik\cdot\theta},
\qquad \theta=(\theta_1,\theta_2),
\tag{1.2}
$$
is a **real-valued** trigonometric polynomial of coordinate degree at most $d$
(that is, $\overline{\widehat w(k)}=\widehat w(-k)$, and the Fourier support is
contained in the square $[-d,d]^2$).

For $N\ge1$, define the $N^2\times N^2$ Hermitian matrix $T_N(w)$, indexed by
$j=(j_1,j_2)\in\{0,\dots,N-1\}^2$, by
$$
\bigl(T_N(w)\bigr)_{j,k}:=\widehat w(j-k),\qquad j,k\in\{0,\dots,N-1\}^2 .
\tag{1.3}
$$
For a Hermitian matrix $A$ let $n_+(A),n_-(A),n_0(A)$ be the numbers of
positive, negative and zero eigenvalues counted with multiplicity. Define the
normalized areas
$$
\mu_\pm(w):=\frac1{(2\pi)^2}\bigl|\{\theta\in[0,2\pi]^2:\pm w(\theta)>0\}\bigr|,
\qquad
\mu_0(w):=\frac1{(2\pi)^2}\bigl|\{\theta\in[0,2\pi]^2:w(\theta)=0\}\bigr| .
\tag{1.4}
$$

### Theorem 1 (two-dimensional finite-size Weyl law)

Let $d\ge1$ and let $w$ be a real trigonometric polynomial of coordinate degree
at most $d$ with $w\not\equiv0$. Then for every $N\ge1$,
$$
\boxed{\;
\bigl|n_\pm\bigl(T_N(w)\bigr)-N^2\mu_\pm(w)\bigr|
   \le 7dN+5d^2
\;}
\tag{1.5}
$$
and
$$
\boxed{\;
\bigl|n_0\bigl(T_N(w)\bigr)-N^2\mu_0(w)\bigr|
   \le 14dN+10d^2 .
\;}
\tag{1.6}
$$
Moreover $\mu_0(w)=0$ whenever $w\not\equiv0$. If $d=0$ (so $w$ is constant)
the quantities on the left-hand sides of (1.5)–(1.6) vanish exactly; if
$w\equiv0$ all three are also zero.

In particular, for every fixed bandlimited real symbol $w$ of coordinate degree
$d$,
$$
\frac{n_\pm(T_N(w))}{N^2}\longrightarrow \mu_\pm(w)
\qquad (N\to\infty).
\tag{1.7}
$$
For $w\not\equiv0$ one also has the explicit zero-eigenvalue count
$n_0(T_N(w))\le 14dN+10d^2$.

### Corollary 1 (Fourier–Galerkin compression of a fractional pencil)

Let $s>0$, $m>0$ and on $L^2(\mathbb T^2)$ put
$$
e_k(\theta)=\frac{e^{ik\cdot\theta}}{2\pi}\quad(k\in\mathbb Z^2),
\qquad
A_s e_k=\Bigl(\bigl(|k_1|^2+|k_2|^2\bigr)^s+m^2\Bigr) e_k,
$$
where $|k|^2=|k_1|^2+|k_2|^2$ (so $A_s e_0=m^2 e_0>0$). For $N\ge0$ let
$V_N=\operatorname{span}\{e_k:|k_1|,|k_2|\le N\}$ and let $P_N$ be the
orthogonal projection onto $V_N$. For a real symbol $w$ as in (1.2) put
$W_{w,N}:=P_NM_wP_N$. Then with $n:=2N+1$,
$$
\bigl|n_\pm(W_{w,N})-n^2\mu_\pm(w)\bigr|
   \le 7dn+5d^2,
\qquad
\bigl|n_0(W_{w,N})-n^2\mu_0(w)\bigr|
   \le 14dn+10d^2 .
\tag{1.8}
$$
Consequently $n_\pm(W_{w,N})/n^2\to\mu_\pm(w)$ as $N\to\infty$, uniformly in
$s>0$ and $m>0$. If $A_{s,N}:=P_NA_sP_N$ and $A_{s,N}u=\lambda W_{w,N}u$
is the truncated fractional pencil, then $n_-(W_{w,N})$ (respectively
$n_+(W_{w,N})$) equals the number of negative (respectively positive) finite
generalized eigenvalues of this pencil counted with multiplicity.

### Theorem 2 (sharpness in $dN$ and in the zero count)

Fix an integer $d\ge1$ and put $w_d(\theta):=\cos(d\theta_1)$. Then
$w_d$ is real, independent of $\theta_2$, of coordinate degree $d$, and
$\mu_\pm(w_d)=\frac12$, $\mu_0(w_d)=0$. For every $m\ge0$, with
$N=d(2m+1)$,
$$
n_\pm\bigl(T_N(w_d)\bigr)=\frac{N(N-d)}2,
\qquad
n_0\bigl(T_N(w_d)\bigr)=Nd .
\tag{1.9}
$$
Hence
$$
\bigl|n_\pm(T_N(w_d))-N^2/2\bigr|=\frac{Nd}{2},
\qquad
\bigl|n_0(T_N(w_d))\bigr|=Nd .
\tag{1.10}
$$
Thus a bound of the order $dN$ in (1.5) is sharp; no universal constant smaller
than $\tfrac12$ can be placed in front of $dN$ in a uniform bound of the form
$C_1dN+C_2d^2$ for $n_\pm$, and no uniform $o(dN)$ bound is possible. In
particular, for every fixed $d\ge1$ the error in (1.5) is not $o(N)$ as
$N\to\infty$ along $N=d(2m+1)$.

---

## 2. Proof of Theorem 1

We use three elementary one-dimensional lemmas from the archived report
`results/fractional_krein_space_findings_ii/swarm_smy5apaiy_m8/report.md`
(Lemmas 1, 2 and 4 there). They are quoted here, not reproved; their proofs are
elementary and are separated in `sources.md`.

**Lemma A ([KII-m8, Lemma 1], sign arcs of a real trigonometric polynomial).**
Let $d\ge1$ and let $g\not\equiv0$ be a real trigonometric polynomial on
$\mathbb T$ of degree at most $d$. Then $\{\theta:g(\theta)>0\}$ and
$\{\theta:g(\theta)<0\}$ are each finite unions of pairwise disjoint open arcs,
and the numbers $r_\pm(g)$ of these arcs satisfy $r_\pm(g)\le d$. (The full
circle, when $g$ has constant sign, counts as one arc.)

**Lemma B ([KII-m8, Lemma 2], grid discrepancy for arcs).**
For $M\ge1$ let $\Theta_M=\{2\pi q/M:q=0,\dots,M-1\}\subset\mathbb T$. If
$E\subset\mathbb T$ is a union of $r$ pairwise disjoint open arcs, then
$$
\left|\#\bigl(\Theta_M\cap E\bigr)-M\frac{|E|}{2\pi}\right|\le r .
\tag{2.1}
$$

**Lemma C ([KII-m8, Lemma 4], Cauchy interlacing for a principal submatrix).**
Let $A$ be an $M\times M$ Hermitian matrix with eigenvalues
$\lambda_1\le\dots\le\lambda_M$. Let $I=\{i_1<\dots<i_n\}$ and let
$B=A_{II}$ be the principal $n\times n$ submatrix with eigenvalues
$\mu_1\le\dots\le\mu_n$. Then
$$
\lambda_j(A)\le\mu_j(B)\le\lambda_{j+M-n}(A),\qquad j=1,\dots,n.
\tag{2.2}
$$
(The proof in [KII-m8] uses only the coordinate subspace
$\{x:x_i=0\text{ for }i\notin I\}$ and the Courant–Fischer min–max formulas,
so it applies to arbitrary principal submatrices, not only leading ones.)

### 2.1 New grid-discrepancy bound in two dimensions

For $\theta_1\in\mathbb T$ define the slice
$w_{\theta_1}(\theta_2):=w(\theta_1,\theta_2)$ and
$$
E_\pm(\theta_1):=\{\theta_2\in\mathbb T:\pm w(\theta_1,\theta_2)>0\},
\qquad
L_\pm(\theta_1):=\bigl|E_\pm(\theta_1)\bigr|.
\tag{2.3}
$$
Let
$$
\Theta_M^2=\{(2\pi q_1/M,2\pi q_2/M):q_1,q_2\in\{0,\dots,M-1\}\},
\qquad M\ge1 .
\tag{2.4}
$$

**Lemma 1 (two-dimensional grid discrepancy).**
Let $d\ge1$ and let $w\not\equiv0$ be as in (1.2). Then for every $M\ge1$,
$$
\left|\#\bigl(\Theta_M^2\cap\{\pm w>0\}\bigr)
      -M^2\mu_\pm(w)\right|\le 3dM .
\tag{2.5}
$$

**Proof.** Fix a grid value $\theta_1=2\pi q_1/M$. If $w_{\theta_1}\equiv0$
on $\mathbb T$, then $E_\pm(\theta_1)=\varnothing$ and both the row count and
$L_\pm(\theta_1)$ vanish. Otherwise $w_{\theta_1}$ is a nonzero real
trigonometric polynomial of degree at most $d$ in $\theta_2$, so by Lemma A,
$E_\pm(\theta_1)$ is a union of $r_\pm(w_{\theta_1})\le d$ disjoint open arcs.
Lemma B applied on $\Theta_M$ in the $\theta_2$-variable gives
$$
\left|\#\bigl(\{\theta_2\in\Theta_M:(\theta_1,\theta_2)\in\{\pm w>0\}\}\bigr)
      -M\frac{L_\pm(\theta_1)}{2\pi}\right|\le d .
\tag{2.6}
$$
Summing (2.6) over the $M$ choices of $\theta_1$ yields
$$
\left|\#\bigl(\Theta_M^2\cap\{\pm w>0\}\bigr)
      -\frac{M}{2\pi}\sum_{q=0}^{M-1}L_\pm\!\left(\frac{2\pi q}{M}\right)\right|
   \le Md .
\tag{2.7}
$$

It remains to compare the Riemann sum of $L_\pm$ with its integral. We claim
that $L_\pm$ has bounded cyclic variation and
$$
\operatorname{Var}_{\mathbb T}(L_\pm)\le 4\pi d .
\tag{2.8}
$$
Indeed, write $1_{\{\pm w(s,t)>0\}}$ for the indicator of the slice at
$\theta_1=s$ evaluated at $\theta_2=t$. For any finite cyclic partition
$s_0,s_1,\dots,s_m=s_0+2\pi$ of $\mathbb T$,
$$
\begin{aligned}
\sum_{i=0}^{m-1}\bigl|L_\pm(s_{i+1})-L_\pm(s_i)\bigr|
&\le \int_0^{2\pi}\sum_{i=0}^{m-1}
 \bigl|1_{\{\pm w(s_{i+1},t)>0\}}-1_{\{\pm w(s_i,t)>0\}}\bigr|\,dt .
\end{aligned}
\tag{2.9}
$$
For each fixed $t$, the function $s\mapsto w(s,t)$ is a trigonometric
polynomial of degree at most $d$ in $s$. If it is identically zero its
indicator is zero and has variation $0$; otherwise, by Lemma A, the set of $s$
with, say, $\pm w(s,t)>0$ is a union of $r\le d$ arcs, so the indicator
function on the circle has total variation $2r\le2d$. (A full-circle arc has
variation $0$.) Hence the right-hand side of (2.9) is at most
$\int_0^{2\pi}2d\,dt=4\pi d$. Taking the supremum over partitions proves (2.8).

For any function $f$ of bounded cyclic variation and the uniform grid
$s_q=2\pi q/M$, one has
$$
\left|\frac1M\sum_{q=0}^{M-1}f(s_q)-\frac1{2\pi}\int_0^{2\pi}f(s)\,ds\right|
   \le\frac{\operatorname{Var}_{\mathbb T}(f)}{M}.
\tag{2.10}
$$
Indeed, the cumulative discrepancy
$F_M(s)=\frac1M\#\{q:s_q\le s\}-\frac{s}{2\pi}$ satisfies $|F_M(s)|\le1/M$
on a circle and Stieltjes integration by parts gives (2.10). Applying (2.10)
to $f=L_\pm$ and using (2.8),
$$
\left|\frac{M}{2\pi}\sum_{q=0}^{M-1}L_\pm\!\left(\frac{2\pi q}{M}\right)
      -M^2\mu_\pm(w)\right|
=\frac{M^2}{2\pi}\left|\frac1M\sum_{q=0}^{M-1}L_\pm\!\left(\frac{2\pi q}{M}\right)
      -\frac1{2\pi}\int_0^{2\pi}L_\pm(s)\,ds\right|
\le \frac{M}{2\pi}\,4\pi d=2Md .
\tag{2.11}
$$
Combining (2.7) and (2.11) gives (2.5). $\square$

### 2.2 Two-dimensional circulant embedding

Let $M\ge N$ and for $m\in(\mathbb Z/M\mathbb Z)^2$ put
$$
c^{(M)}_m:=\frac1{M^2}\sum_{q\in(\mathbb Z/M\mathbb Z)^2}
 w\!\left(\frac{2\pi q_1}{M},\frac{2\pi q_2}{M}\right)
 e^{-2\pi i\,q\cdot m/M}.
\tag{2.12}
$$
Let $C_M$ be the $M^2\times M^2$ matrix indexed by
$r,s\in\{0,\dots,M-1\}^2$ with entries
$$
(C_M)_{r,s}:=c^{(M)}_{r-s},\qquad r-s\ \text{taken modulo }M\text{ in each coordinate}.
\tag{2.13}
$$

**Lemma 2 (2D Fourier alias and circulant eigenvalues).**
The matrix $C_M$ is Hermitian. Its eigenvalues are exactly the samples
$w(2\pi q_1/M,2\pi q_2/M)$, $q\in\{0,\dots,M-1\}^2$, counted with
multiplicity, and
$$
c^{(M)}_m=\sum_{\substack{\ell\in\mathbb Z^2\\ \ell\equiv m\pmod{M\times M}}}
\widehat w(\ell).
\tag{2.14}
$$

**Proof.** For $q\in(\mathbb Z/M\mathbb Z)^2$ define the vector
$v^{(q)}_r:=e^{-2\pi i q\cdot r/M}$. Since $w$ is real,
$c^{(M)}_{-m}=\overline{c^{(M)}_m}$, hence $C_M$ is Hermitian. Using (2.12),
$$
\begin{aligned}
(C_Mv^{(q)})_r
&=\sum_{s\in(\mathbb Z/M\mathbb Z)^2}c^{(M)}_{r-s}e^{-2\pi i q\cdot s/M}
 =e^{-2\pi i q\cdot r/M}\sum_{m\in(\mathbb Z/M\mathbb Z)^2}
   c^{(M)}_m e^{2\pi i q\cdot m/M}\\
&=e^{-2\pi i q\cdot r/M}\,
   w\!\left(\frac{2\pi q_1}{M},\frac{2\pi q_2}{M}\right),
\end{aligned}
$$
where the last equality is the finite two-dimensional Fourier inversion
formula. The $M^2$ vectors $v^{(q)}$ form an orthogonal basis, so the
eigenvalues are the stated samples. For (2.14), insert the Fourier series
(1.2) into (2.12) and sum over $q$:
$$
\frac1{M^2}\sum_{q}e^{2\pi i q\cdot(\ell-m)/M}
=\mathbf 1_{\{\ell\equiv m\pmod{M\times M}\}} .
$$
$\square$

**Lemma 3 (principal compression identity).** Put $M:=N+d$. Then the
$N^2\times N^2$ principal submatrix of $C_M$ with index set
$I=\{0,\dots,N-1\}^2$ is exactly $T_N(w)$.

**Proof.** Let $r,s\in I$. Choosing representatives $\ell\in[-d,d]^2$ in
(2.14), we have $\ell\equiv r-s\pmod{M}$ coordinatewise and
$|r_i-s_i|\le N-1$ for $i=1,2$. Hence
$$
|\ell_i-(r_i-s_i)|\le d+(N-1)=M-1<M,
$$
so congruence modulo $M$ forces $\ell_i=r_i-s_i$ for $i=1,2$. Therefore
$(C_M)_{r,s}=c^{(M)}_{r-s}=\widehat w(r-s)=T_N(w)_{r,s}$. $\square$

### 2.3 End of the proof of Theorem 1

Let $M=N+d$ and let $A=C_M$, $B=T_N(w)$ as in Lemmas 2–3. The index set $I$
has size $N^2$ while $C_M$ has size $M^2$, so the codimension is
$$
c:=M^2-N^2=2dN+d^2 .
\tag{2.15}
$$
By Lemma C, applied to the principal submatrix $B$ of $A$,
$$
\bigl|n_\pm(B)-n_\pm(A)\bigr|\le c,\qquad
\bigl|n_0(B)-n_0(A)\bigr|\le c .
\tag{2.16}
$$
Indeed, (2.2) gives for every $j$:
$\lambda_j(A)\le\mu_j(B)\le\lambda_{j+c}(A)$; counting positive entries
(or applying the same argument to $-A$) yields
$n_+(A)\ge n_+(B)\ge n_+(A)-c$ and analogously for $n_-$ and $n_0$.
By Lemma 2, $n_\pm(A)=\#(\Theta_M^2\cap\{\pm w>0\})$ and
$n_0(A)=\#(\Theta_M^2\cap\{w=0\})$. By Lemma 1,
$$
\left|n_\pm(A)-M^2\mu_\pm(w)\right|\le 3dM .
\tag{2.17}
$$
Finally,
$$
\begin{aligned}
\bigl|n_\pm(T_N(w))-N^2\mu_\pm(w)\bigr|
&\le \bigl|n_\pm(B)-n_\pm(A)\bigr|
   +\bigl|n_\pm(A)-M^2\mu_\pm(w)\bigr| \\
&\quad +\bigl|M^2\mu_\pm(w)-N^2\mu_\pm(w)\bigr|\\
&\le c+3dM+c\,\mu_\pm(w)\le 2c+3dM .
\end{aligned}
\tag{2.18}
$$
Since $2c+3dM=2(2dN+d^2)+3d(N+d)=7dN+5d^2$, this proves (1.5).
The zero-eigenvalue bound (1.6) follows from
$n_0(T_N)=N^2-n_+(T_N)-n_-(T_N)$ and
$\mu_0=1-\mu_+-\mu_-$ by adding the two bounds (1.5):
$$
\bigl|n_0(T_N)-N^2\mu_0\bigr|
\le\bigl|n_+(T_N)-N^2\mu_+\bigr|
   +\bigl|n_-(T_N)-N^2\mu_-\bigr|
\le 14dN+10d^2 .
$$

It remains to justify $\mu_0(w)=0$ for $w\not\equiv0$. Write
$w(\theta_1,\theta_2)=\sum_{k_2=-d}^d c_{k_2}(\theta_1)e^{ik_2\theta_2}$,
where each $c_{k_2}$ is a trigonometric polynomial in $\theta_1$ of degree
at most $d$. At least one $c_{k_2}$ is not identically zero; its zero set in
$\theta_1$ has at most $2d$ points. Hence the set
$S=\{\theta_1:w(\theta_1,\cdot)\equiv0\}$ is finite, in particular has
measure zero. For $\theta_1\notin S$, the slice is a nonzero trigonometric
polynomial in $\theta_2$, so its zero set is finite and has measure zero. By
Fubini, $\mu_0(w)=0$. If $d=0$ then $w$ is constant and the assertions are
immediate; if $w\equiv0$ then $T_N(w)=0$ and all statements are trivial.
This completes the proof of Theorem 1. $\square$

---

## 3. Proof of Corollary 1

Since $e_k=(2\pi)^{-1}e^{ik\cdot\theta}$ is an orthonormal basis of
$L^2(\mathbb T^2)$ and $M_w e_k=\sum_\ell\widehat w(\ell)e_{k+\ell}$, the
matrix elements of $W_{w,N}=P_NM_wP_N$ in the basis
$\{e_k:|k_1|,|k_2|\le N\}$ are
$$
\langle e_j,M_we_k\rangle=\widehat w(j-k).
$$
Relabelling $k\mapsto k+(N,N)\in\{0,\dots,2N\}^2$ identifies $W_{w,N}$
unitarily with $T_{2N+1}(w)$ (with the same difference $j-k$), so Theorem 1
with $N$ replaced by $n=2N+1$ immediately gives (1.8). The statement about
generalized eigenvalues is Sylvester's law of inertia: since
$A_{s,N}=P_NA_sP_N$ is positive definite on $V_N$ (its eigenvalues are
$|k|^{2s}+m^2>0$, or $m^2>0$ at $k=0$), the finite generalized eigenvalues
of $A_{s,N}u=\lambda W_{w,N}u$ are the eigenvalues of the Hermitian matrix
$A_{s,N}^{-1/2}W_{w,N}A_{s,N}^{-1/2}$, which is congruent to $W_{w,N}$ and
therefore has the same inertia. The bounds are independent of $s$ and $m$.
$\square$

---

## 4. Proof of Theorem 2 (sharpness)

Let $d\ge1$ and $w(\theta)=\cos(d\theta_1)$. Its Fourier coefficients are
$\widehat w(\pm d,0)=\tfrac12$ and all others zero, so its coordinate degree is
$d$; moreover $\mu_\pm(w)=\frac12$ and $\mu_0(w)=0$ (by Theorem 1's
argument or directly).

The matrix $T_N(w)$ has entries $\widehat w(j_1-k_1,j_2-k_2)$, so it is zero
unless $j_2=k_2$ and $|j_1-k_1|=d$, where the entry is $\tfrac12$. Thus,
after grouping indices by $j_2\in\{0,\dots,N-1\}$, $T_N(w)$ is the direct sum
of $N$ identical copies of the $N\times N$ matrix $P_N^{(d)}$ whose nonzero
entries are $\tfrac12$ at $|j-k|=d$. This graph on $\{0,\dots,N-1\}$ with
edges between $j$ and $j+d$ is the disjoint union, over residue classes
modulo $d$, of paths.

Now take $N=d(2m+1)$ with $m\ge0$. Each residue class modulo $d$ has exactly
$2m+1$ elements, so $P_N^{(d)}$ is the direct sum of $d$ copies of
$\tfrac12\operatorname{Adj}(P_{2m+1})$, where $P_L$ denotes the path graph on
$L$ vertices. The eigenvalues of the adjacency matrix of the path $P_L$ are
$2\cos\bigl(\pi j/(L+1)\bigr)$, $j=1,\dots,L$. With $L=2m+1$, the matrix
$\tfrac12\operatorname{Adj}(P_{2m+1})$ has eigenvalues
$\cos\bigl(\pi j/(2m+2)\bigr)$, $j=1,\dots,2m+1$:
- $m$ of them are negative ($j=m+2,\dots,2m+1$),
- one is zero ($j=m+1$),
- $m$ of them are positive ($j=1,\dots,m$).

Hence $P_N^{(d)}$ has inertia
$$
n_\pm(P_N^{(d)})=dm,\qquad n_0(P_N^{(d)})=d .
$$
Taking $N$ identical copies gives for $T_N(w)$
$$
n_\pm(T_N(w))=Ndm=\frac{N(N-d)}{2},
\qquad
n_0(T_N(w))=Nd,
$$
which is (1.9). Since $N^2\mu_\pm=N^2/2$, (1.10) follows. This proves the
stated lower bounds on any constants $C_1,C_2$ in a bound
$|n_\pm(T_N(w))-N^2\mu_\pm(w)|\le C_1dN+C_2d^2$: along $N=d(2m+1)$,
$C_1dN+C_2d^2\ge Nd/2$ for all $m$ forces $C_1\ge1/2$, and for fixed
$d$ the error equals $dN/2\asymp N$, so no $o(N)$ error is possible. The
zero count gives $C_1'\ge1$ for the zero-eigenvalue bound. $\square$

---

## 5. Scope, limitations, and relation to archived work

**Archived inputs used (quoted, not re-proved).**
- The one-dimensional $O(d)$ Toeplitz Weyl law of Krein II m8
  (`results/fractional_krein_space_findings_ii/swarm_smy5apaiy_m8/report.md`,
  Theorem 1, Lemmas 1, 2, 4) is the direct one-dimensional predecessor. Its
  Lemma 1 (sign arcs), Lemma 2 (1D arc grid discrepancy) and Lemma 4 (Cauchy
  interlacing) are quoted as Lemmas A–C above.
- The open gap addressed here is stated explicitly in that report's §4:
  "No higher-dimensional or matrix-valued extension. Only scalar Toeplitz
  matrices on the one-dimensional circle are treated; no multidimensional
  Toeplitz or block-Toeplitz analogue is claimed." The present Theorem 1
  proves the two-dimensional scalar Toeplitz analogue. The Fourier–Galerkin
  interpretation in Corollary 1 is the two-dimensional analogue of Theorem 2
  of that report.

**New material.**
- The two-dimensional grid discrepancy estimate of Lemma 1, especially the
  slicing argument and the variation bound $\operatorname{Var}_{\mathbb T}(L_\pm)\le4\pi d$;
- the two-dimensional circulant embedding Lemma 2 and principal-compression
  Lemma 3;
- the assembly and explicit constants in Theorem 1 and Corollary 1;
- the exact sharpness family in Theorem 2.

**What is not claimed.**
1. No matrix-valued or block-Toeplitz extension is proved; only scalar
   two-dimensional Toeplitz matrices are treated.
2. No dimension $m\ge3$ theorem is stated here. The slicing argument suggests
   an $m$-dimensional error of order $O_d(N^{m-1})$, but that extension is not
   proved in this report.
3. The constants $7,5$ (and $14,10$) are explicit but not claimed optimal;
   Theorem 2 only gives the lower bounds $C_1\ge1/2$ and $C_1'\ge1$ for
   constants in front of $dN$.
4. No claim is made for non-bandlimited smooth weights, for an infinite-
   dimensional Weyl law of the weighted pencil with error term, for
   multidimensional block Toeplitz matrices, or for any probabilistic,
   reflection-positivity or physical ghost interpretation.
5. No literature-priority claim is made; the classical ingredients are
   standard (finite abelian Fourier analysis, Courant–Fischer interlacing and
   bounded-variation quadrature, quoted in `sources.md`).

---

## 6. Deterministic verification summary

`verify.py` runs deterministic exact/numerical checks (SymPy for rational
algebra, NumPy for Hermitian inertias, no randomness) and prints its summary
to `verify_output.txt`, ending in `ALL CHECKS PASSED`. It checks:
1. the 2D circulant alias identity (2.14), Hermiticity and the eigenvalue
   property of $C_M$, and the principal-compression identity $C_M|_I=T_N(w)$
   for explicit rational symbols;
2. the two-dimensional grid discrepancy bound (2.5) for a deterministic suite
   of symbols (including tangential zeros and slices that vanish identically)
   and several grid sizes $M$;
3. the main bound (1.5)–(1.6) against direct Hermitian inertias of
   $T_N(w)$ for a suite of symbols with exact areas $\mu_\pm$ and dimensions
   up to $N=7$;
4. the Fourier–Galerkin identification and the generalized-eigenvalue inertia
   statement of Corollary 1;
5. the exact sharpness formulas (1.9)–(1.10) for $d=1,2,3,4$ and several
   $m$, and the path-eigenvalue sign counts used in their proof;
6. the endpoint cases $d=0$, $w\equiv0$, and the statement $\mu_0(w)=0$ for
   nonzero analytic $w$ on the test suite.
