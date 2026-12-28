# Two-branch algebraic Pick kernels: sharp negative-square threshold and endpoint index jump

**Member:** `m5` — **swarm:** `smy5g23om` — **direction:** `d9`.

**Status.** Complete, self-contained proof of Theorem 1 below. The deterministic verification script `verify.py` (saved output in `verify_output.txt`) checks the boundary phase, the sign regions, an eight-point negative matrix, and the exact endpoint inertia; its output ends with `ALL CHECKS PASSED`. Archived/classical inputs are separated from the new material in `sources.md`. No literature-priority claim is made.

---

## 1. Setting and definitions

Let
\[
\mathbb C_+=\{z\in\mathbb C:\operatorname{Im}z>0\}.
\]
For \(z\notin(-\infty,0]\) write \(\Log z=\log|z|+i\Arg z\) with the principal argument
\(\Arg z\in(-\pi,\pi)\), and set \(z^\gamma:=\exp(\gamma\Log z)\) for real \(\gamma\).

For \(0<\alpha,\beta\le 1\), define
\[
F_{\alpha,\beta}(z):=z^\alpha (z+1)^\beta,
\qquad z\in\mathbb C_+.
\tag{1.1}
\]
Since \(z\in\mathbb C_+\) implies \(z+1\in\mathbb C_+\), both principal logarithms are holomorphic on \(\mathbb C_+\); hence \(F_{\alpha,\beta}\) is holomorphic there. At \(\alpha=1\) or \(\beta=1\) the corresponding power is the identity, so \(F_{1,\beta}(z)=z(z+1)^\beta\) and \(F_{\alpha,1}(z)=z^\alpha(z+1)\).

For a holomorphic function \(f\) on \(\mathbb C_+\), its Hermitian Nevanlinna (Pick) kernel is
\[
K_f(z,w):=\frac{f(z)-\overline{f(w)}}{z-\bar w},
\qquad z,w\in\mathbb C_+.
\tag{1.2}
\]
For pairwise distinct \(z_1,\dots,z_n\in\mathbb C_+\), let
\[
K_f(Z):=\bigl(K_f(z_a,z_b)\bigr)_{a,b=1}^n,
\qquad Z=(z_1,\dots,z_n),
\tag{1.3}
\]
a Hermitian \(n\times n\) matrix. Write \(n_-(A)\) and \(n_+(A)\) for the numbers of negative and positive eigenvalues of a Hermitian matrix \(A\), counted with multiplicity. Following the archived definition (Krein I, m3 and Krein II, m5), define
\[
\kappa_-(f):=\sup_{\substack{n\ge1\\ Z\in\mathbb C_+^n\ \mathrm{distinct}}}
n_-\bigl(K_f(Z)\bigr)\in\mathbb N_0\cup\{\infty\},
\qquad
\kappa_+(f):=\sup_{\substack{n\ge1\\ Z\in\mathbb C_+^n\ \mathrm{distinct}}}
n_+\bigl(K_f(Z)\bigr).
\tag{1.4}
\]
We write \(K_{\alpha,\beta}:=K_{F_{\alpha,\beta}}\) and \(\kappa_-(\alpha,\beta):=\kappa_-(F_{\alpha,\beta})\).

Notice the elementary diagonal identity
\[
K_f(z,z)=\frac{f(z)-\overline{f(z)}}{z-\bar z}
=\frac{\operatorname{Im}f(z)}{\operatorname{Im}z}.
\tag{1.5}
\]

---

## 2. Statement of the theorem

### Theorem 1 (sharp classification)

Let \(0<\alpha,\beta\le1\) and \(F_{\alpha,\beta}\) be given by (1.1).

1. **Nonnegative index region.** If
   \[
   0<\alpha+\beta\le1,
   \tag{2.1}
   \]
   then \(\operatorname{Im}F_{\alpha,\beta}(z)>0\) for every \(z\in\mathbb C_+\), and hence
   \[
   \kappa_-(\alpha,\beta)=0.
   \tag{2.2}
   \]

2. **Infinite-index region.** If
   \[
   1<\alpha+\beta<2,
   \tag{2.3}
   \]
   then for every integer \(N\ge1\) there are pairwise distinct points
   \(z_1,\dots,z_N\in\mathbb C_+\) such that \(K_{\alpha,\beta}(Z)\) has exactly
   \(N\) negative eigenvalues. Consequently
   \[
   \kappa_-(\alpha,\beta)=\infty.
   \tag{2.4}
   \]

3. **Integer-corner endpoint.** At \((\alpha,\beta)=(1,1)\),
   \[
   F_{1,1}(z)=z^2+z,\qquad
   K_{1,1}(z,w)=z+\bar w+1.
   \tag{2.5}
   \]
   This kernel has at most one positive and at most one negative square; both values are attained:
   \[
   \kappa_-(1,1)=1,\qquad \kappa_+(1,1)=1.
   \tag{2.6}
   \]
   Explicitly,
   \[
   K_{1,1}(-1+i,-1+i)=-1<0,
   \qquad
   K_{1,1}(i,i)=1>0.
   \tag{2.7}
   \]

Since \(0<\alpha,\beta\le1\), the possible sums cover \((0,2]\): the boundary at sum \(1\) belongs to the positive region (2.1), while the only point with sum \(2\) is the corner \((1,1)\), where the index jumps from \(\infty\) to \(1\).

---

## 3. Classical Pick-kernel lemma

We use the Herglotz–Nevanlinna representation as a classical tool.

### Lemma 1 (Holomorphic self-maps of the upper half-plane)

Let \(f\) be holomorphic on \(\mathbb C_+\) with \(\operatorname{Im}f(z)\ge0\) for all \(z\in\mathbb C_+\). Then \(K_f(Z)\) is positive semidefinite for every \(n\ge1\) and every \(Z\in\mathbb C_+^n\); in particular \(\kappa_-(f)=0\).

*Proof.* By the Herglotz–Nevanlinna theorem there exist \(a\in\mathbb R\), \(b\ge0\), and a positive Borel measure \(\mu\) on \(\mathbb R\) satisfying
\(\int_{\mathbb R}(1+t^2)^{-1}\,d\mu(t)<\infty\), such that
\[
f(z)=a+bz+\int_{\mathbb R}
\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t),
\qquad z\in\mathbb C_+.
\tag{3.1}
\]
Taking conjugates at \(w\in\mathbb C_+\) and subtracting gives
\[
f(z)-\overline{f(w)}
=(z-\bar w)\left[
b+\int_{\mathbb R}\frac{d\mu(t)}{(t-z)(t-\bar w)}
\right].
\tag{3.2}
\]
Indeed,
\[
\frac{1}{t-z}-\frac{1}{t-\bar w}
=\frac{z-\bar w}{(t-z)(t-\bar w)}.
\]
Thus
\[
K_f(z,w)=b+\int_{\mathbb R}\frac{d\mu(t)}{(t-z)(t-\bar w)}.
\tag{3.3}
\]
For any \(c_1,\dots,c_n\in\mathbb C\),
\[
\sum_{a,b=1}^n \bar c_a c_b\,K_f(z_a,z_b)
=b\left|\sum_{a=1}^n c_a\right|^2
+\int_{\mathbb R}\left|\sum_{a=1}^n\frac{c_a}{t-z_a}\right|^2 d\mu(t)\ge0.
\tag{3.4}
\]
This is positive semidefiniteness of \(K_f(Z)\). \(\square\)

---

## 4. Proof of Theorem 1(1): the angle region

Assume \(0<\alpha+\beta\le1\) and \(z\in\mathbb C_+\). Put
\[
\theta:=\Arg z\in(0,\pi),\qquad
\varphi:=\Arg(z+1)\in(0,\pi).
\]
Because \(z\) and \(z+1\) both lie in \(\mathbb C_+\), their principal arguments lie strictly between \(0\) and \(\pi\). By the definition of the principal powers,
\[
F_{\alpha,\beta}(z)
=|z|^\alpha |z+1|^\beta
\exp\!\bigl(i(\alpha\theta+\beta\varphi)\bigr).
\tag{4.1}
\]
Now \(\alpha\theta+\beta\varphi>0\). On the other hand,
\[
\alpha\theta+\beta\varphi
<(\alpha+\beta)\pi\le\pi,
\tag{4.2}
\]
because \(\theta<\pi\), \(\varphi<\pi\), and \(\alpha+\beta\le1\). Therefore
\[
\operatorname{Im}F_{\alpha,\beta}(z)
=|z|^\alpha |z+1|^\beta\sin(\alpha\theta+\beta\varphi)>0
\]
for every \(z\in\mathbb C_+\). Lemma 1 now gives \(\kappa_-(\alpha,\beta)=0\).

At the boundary \(\alpha+\beta=1\) the strict inequality (4.2) still holds, since both \(\theta,\varphi\) are individually strictly less than \(\pi\). Thus there is no endpoint loss at sum \(1\).

---

## 5. Proof of Theorem 1(2): negative boundary jump and unbounded negative index

Assume \(1<\alpha+\beta<2\), and put
\[
s:=\alpha+\beta,\qquad 1<s<2.
\tag{5.1}
\]
Then
\[
\sin(\pi s)<0.
\tag{5.2}
\]

### 5.1 Upper boundary value on \((-\infty,-1)\)

Fix \(r>1\) and let \(y\downarrow0\). For \(z=-r+iy\in\mathbb C_+\),
\[
\Arg z\longrightarrow\pi,\qquad
\Arg(z+1)\longrightarrow\pi,
\]
while \(|z|\to r\) and \(|z+1|\to r-1\). Hence
\[
F_{\alpha,\beta}(-r+i0)
=r^\alpha(r-1)^\beta e^{i\pi s}.
\tag{5.3}
\]
In particular,
\[
\lim_{y\downarrow0}\operatorname{Im}F_{\alpha,\beta}(-r+iy)
=r^\alpha(r-1)^\beta\sin(\pi s)<0.
\tag{5.4}
\]
The convergence is uniform for \(r\) in any compact subinterval of \((1,\infty)\).

### 5.2 Uniform negativity on a compact boundary interval

Take, for instance, the compact interval
\[
I:=[2,3].
\tag{5.5}
\]
By (5.4) and continuity of \(F_{\alpha,\beta}\) on a neighbourhood of \(I\),
there exist constants \(\eta>0\) and \(\epsilon_0>0\) such that
\[
\operatorname{Im}F_{\alpha,\beta}(-r+iy)\le-\eta
\qquad(r\in[2,3],\ 0<y\le\epsilon_0).
\tag{5.6}
\]

Fix any integer \(N\ge1\). Choose \(N\) distinct points \(r_a\in[2,3]\), for example
\[
r_a=2+\frac{a}{N+1}\qquad (a=1,\dots,N),
\tag{5.7}
\]
and set
\[
z_a:=-r_a+i\epsilon\in\mathbb C_+,
\qquad a=1,\dots,N,
\tag{5.8}
\]
where \(0<\epsilon\le\epsilon_0\).

By (1.5) and (5.6), the diagonal entries of \(K_{\alpha,\beta}(Z)\) satisfy
\[
K_{\alpha,\beta}(z_a,z_a)
=\frac{\operatorname{Im}F_{\alpha,\beta}(z_a)}{\epsilon}
\le-\frac{\eta}{\epsilon}
\longrightarrow-\infty
\qquad(\epsilon\downarrow0).
\tag{5.9}
\]

For \(a\ne b\), the denominator \(z_a-\bar z_b\) has modulus
\[
|z_a-\bar z_b|\ge |z_a-z_b|=|r_a-r_b|\ge \frac{1}{N+1}>0,
\tag{5.10}
\]
while \(F_{\alpha,\beta}(z_c)\) stays bounded uniformly for \(\epsilon\in(0,\epsilon_0]\) and \(c=1,\dots,N\). Consequently there is \(M_N>0\), independent of \(\epsilon\in(0,\epsilon_0]\), such that
\[
|K_{\alpha,\beta}(z_a,z_b)|\le M_N
\qquad(a\ne b).
\tag{5.11}
\]
For example one may take any explicit upper bound for \(|F|\) on the compact rectangle \(\{x\in[-3,-2],\,0\le y\le\epsilon_0\}\) multiplied by \(2(N+1)\).

The matrix \(K_{\alpha,\beta}(Z)\) is Hermitian. Its \(a\)-th Gershgorin disk is centred at the real number \(K_{\alpha,\beta}(z_a,z_a)\le-\eta/\epsilon\) and has radius at most \((N-1)M_N\). Choosing \(\epsilon>0\) so small that
\[
\frac{\eta}{\epsilon}>(N-1)M_N
\tag{5.12}
\]
makes every Gershgorin disk lie strictly in the negative real half-axis; since all eigenvalues of a Hermitian matrix are real, all \(N\) eigenvalues of \(K_{\alpha,\beta}(Z)\) are strictly negative. Thus
\[
n_-\bigl(K_{\alpha,\beta}(Z)\bigr)=N.
\tag{5.13}
\]
Because \(N\ge1\) was arbitrary, the supremum in (1.4) is unbounded:
\[
\kappa_-(\alpha,\beta)=\infty.
\]
In particular, for \(N=1\) and \(z=-2+i\epsilon\) with \(\epsilon\) small, the scalar quantity \(K_{\alpha,\beta}(z,z)<0\) is already an explicit one-point witness that the Pick kernel is not positive semidefinite.

---

## 6. Proof of Theorem 1(3): the corner \((1,1)\)

At \(\alpha=\beta=1\), \(F_{1,1}(z)=z^2+z\). For \(z,w\in\mathbb C_+\),
\[
K_{1,1}(z,w)
=\frac{(z^2+z)-(\bar w^2+\bar w)}{z-\bar w}
=z+\bar w+1.
\tag{6.1}
\]
For \(Z=(z_1,\dots,z_n)\) define
\[
\mathbf z=(z_1,\dots,z_n)^{\mathsf T}\in\mathbb C^n,
\qquad
\mathbf 1=(1,\dots,1)^{\mathsf T}\in\mathbb C^n.
\]
Then entrywise
\[
K_{1,1}(Z)=\mathbf z\,\mathbf 1^*
+\mathbf 1\,\mathbf z^*
+\mathbf 1\,\mathbf 1^*.
\tag{6.2}
\]
Hence \(\operatorname{rank}K_{1,1}(Z)\le2\).

To locate the signature, let \(c=(c_1,\dots,c_n)^{\mathsf T}\in\mathbb C^n\) and set
\[
A:=\sum_{j=1}^n c_j,\qquad
B:=\sum_{j=1}^n \bar z_j c_j.
\]
Then
\[
\begin{aligned}
c^*K_{1,1}(Z)c
&=\sum_{a,b=1}^n \bar c_a(z_a+\bar z_b+1)c_b\\
&=\bar B A+\bar A B+|A|^2
=2\operatorname{Re}(\bar A B)+|A|^2.
\end{aligned}
\tag{6.3}
\]
The Hermitian form on \((A,B)\in\mathbb C^2\),
\[
|A|^2+2\operatorname{Re}(\bar A B)
=
\begin{pmatrix}\bar A&\bar B\end{pmatrix}
\begin{pmatrix}1&1\\[2pt]1&0\end{pmatrix}
\begin{pmatrix}A\\ B\end{pmatrix},
\tag{6.4}
\]
has matrix eigenvalues
\[
\frac{1+\sqrt5}{2}>0,\qquad \frac{1-\sqrt5}{2}<0.
\]
Thus it has exactly one positive and exactly one negative direction. Since (6.3) is its pullback under \(c\mapsto(A,B)\), every Pick matrix \(K_{1,1}(Z)\) has at most one negative eigenvalue and at most one positive eigenvalue. Therefore
\[
\kappa_-(1,1)\le1,\qquad \kappa_+(1,1)\le1.
\tag{6.5}
\]
The bounds are attained already at \(n=1\). By (1.5),
\[
K_{1,1}(-1+i,-1+i)
=\operatorname{Im}\bigl((-1+i)^2+(-1+i)\bigr)
=\operatorname{Im}(-1-i)=-1<0,
\tag{6.6}
\]
and
\[
K_{1,1}(i,i)=\operatorname{Im}(i^2+i)=\operatorname{Im}(-1+i)=1>0.
\tag{6.7}
\]
Hence \(\kappa_-(1,1)=\kappa_+(1,1)=1\), proving (2.6).

---

## 7. Scope, limitations, and what is not claimed

- **Objects covered.** Only the scalar Pick kernel of
  \(F_{\alpha,\beta}(z)=z^\alpha(z+1)^\beta\) on \(\mathbb C_+\) in the parameter square
  \(0<\alpha,\beta\le1\). The boundary points with \(\alpha=0\) or \(\beta=0\) are excluded because they reduce to the single-power kernel already treated in the archived work and in the parallel Krein IV direction on scalar \(z^\alpha\).
- **No meromorphic continuation or boundary poles.** The functions here are holomorphic on \(\mathbb C_+\), and the definition of \(\kappa_-\) uses only Pick matrices with points in \(\mathbb C_+\). No claim is made about meromorphic continuations across the branch cut, about point masses on the real axis, or about operator realizations in a model Krein space.
- **Infinite index.** In the region \(1<\alpha+\beta<2\), the theorem proves that no finite negative-square bound exists. It does not assign a more refined cardinal invariant or a growth rate for finite-point approximations beyond the explicit \(N\)-point construction.
- **Integer corner.** The jump at \((1,1)\) is proved for the polynomial \(z^2+z\) only. Values with \(\alpha>1\) or \(\beta>1\) away from that corner are not classified here.
- **No physical or priority claim.** No interpretation as a physical Källén–Lehmann spectral function, ghost field, reflection-positivity statement, or quantum model is made. No claim of priority in the literature is made.

---

## 8. Summary

For \(0<\alpha,\beta\le1\):
\[
\boxed{
\begin{array}{ll}
0<\alpha+\beta\le1 &\Longrightarrow\ \kappa_-(K_{\alpha,\beta})=0,\\[2mm]
1<\alpha+\beta<2 &\Longrightarrow\ \kappa_-(K_{\alpha,\beta})=\infty,\\[2mm]
(\alpha,\beta)=(1,1) &\Longrightarrow\ \kappa_-(K_{\alpha,\beta})=1,\quad
\kappa_+(K_{\alpha,\beta})=1.
\end{array}}
\]
The proof uses the upper-half-plane angle bound in the positive region, the negative jump on the ray \((-\infty,-1)\) together with an \(N\)-point Gershgorin argument in the infinite-index region, and an exact rank-two signature computation at the integer corner.
