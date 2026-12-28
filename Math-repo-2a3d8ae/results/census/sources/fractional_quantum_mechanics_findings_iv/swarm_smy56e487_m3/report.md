# Small-order Weyl law for the fractional harmonic oscillator: accumulation at every energy above the bottom $\kappa$

**Member:** m3, swarm `smy56e487` (direction d8).
**Target:** the explicitly unclaimed point at the end of Corollary 8 of the archived report `smy530777/m1` (volume II): whether the eigenvalues of the confined fractional oscillator accumulate at each individual point of $(\kappa,\infty)$ as $\alpha\downarrow0$.

**Status:** complete, self-contained proof of the theorem and its corollary below; deterministic numerical verification in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No claim of literature priority is made. This report does not reprove the archived fixed-order Weyl law (volume I, Theorem 3, equation (3.17)) nor the archived first-order fixed-index expansion of `smy530777/m1`; it proves a complementary small-order Weyl law at fixed energy $E>\kappa$.

---

## 0. Result in one page

Let $d\ge1$, $0<\alpha<2$, $\kappa,g>0$, and let
$$
H_{\alpha,\kappa,g}=\kappa\,|D|^\alpha+g\,|x|^2
$$
be the self-adjoint fractional harmonic oscillator defined by the closed, nonnegative form
$$
q_{\alpha,\kappa,g}(f)=\kappa\int_{\mathbb R^d}|\xi|^\alpha|\widehat f(\xi)|^2\,d\xi
+g\int_{\mathbb R^d}|x|^2|f(x)|^2\,dx,
\qquad
\widehat f(\xi)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{-i\xi\cdot x}f(x)\,dx .
\tag{0.1}
$$
Let $E_0\le E_1\le\cdots$ be its eigenvalues counted with multiplicity and
$$
N_\alpha(E):=\#\{n\in\mathbb N_0:E_n(\alpha,\kappa,g)\le E\}.
\tag{0.2}
$$
Put, with $\omega_d=\pi^{d/2}/\Gamma(d/2+1)$ and
$$
\theta_\alpha:=\frac d\alpha+\frac d2,
\tag{0.3}
$$
$$
W_\alpha(E):=
\frac{\omega_d^2}{(2\pi)^d}\,
\frac{\Gamma\!\left(1+\frac d\alpha\right)\Gamma\!\left(1+\frac d2\right)}
{\Gamma\!\left(1+\frac d\alpha+\frac d2\right)}
\,\kappa^{-d/\alpha}g^{-d/2}E^{\,d/\alpha+d/2}.
\tag{0.4}
$$
Equivalently, $W_\alpha(E)=(2\pi)^{-d}\,\mathrm{Vol}\{(x,\xi)\in\mathbb R^{2d}:\kappa|\xi|^\alpha+g|x|^2\le E\}$; this is the same phase-space expression as the archived fixed-order Weyl constant (volume I, (3.17) at $p=2$).

**Main theorem (small-order Weyl law at fixed energy).**
For every $d\ge1$, $\kappa,g>0$ and every fixed $E>\kappa$, there is $\alpha_0=\alpha_0(d,\kappa,g,E)\in(0,\tfrac12]$ such that for all $0<\alpha\le\alpha_0$,
$$
N_\alpha(E)=(1+o(1))\,W_\alpha(E)\qquad(\alpha\downarrow0),
\tag{0.5}
$$
with the quantitative remainder
$$
\left|\frac{N_\alpha(E)}{W_\alpha(E)}-1\right|\le C_{d,\kappa,g,E}\,\alpha^{3/4}.
\tag{0.6}
$$
In particular, for fixed $E>\kappa$,
$$
N_\alpha(E)=\exp\!\Bigl(\frac d\alpha\log\frac E\kappa+O_{d,\kappa,g,E}\bigl(\log\tfrac1\alpha\bigr)\Bigr),
\qquad
\lim_{\alpha\downarrow0}\alpha\log N_\alpha(E)=d\log\frac E\kappa .
\tag{0.7}
$$

**Corollary (accumulation at every point above $\kappa$).**
Let $0<\kappa<a<b$. Then, as $\alpha\downarrow0$,
$$
N_\alpha(b)-N_\alpha(a)
=W_\alpha(b)\bigl(1+o(1)\bigr),
\tag{0.8}
$$
because $W_\alpha(a)/W_\alpha(b)=(a/b)^{d/\alpha+o(1)}\to0$.
Consequently, for every $E>\kappa$ and every $\varepsilon>0$ (with $E-\varepsilon>\kappa$, or simply using $N_\alpha(E-\varepsilon)=0$ when $E-\varepsilon\le\kappa$),
$$
N_\alpha(E+\varepsilon)-N_\alpha(E-\varepsilon)\longrightarrow\infty,
\qquad
N_\alpha(E+\varepsilon)-N_\alpha(E-\varepsilon)\sim W_\alpha(E+\varepsilon).
\tag{0.9}
$$
Thus every $E>\kappa$ is an accumulation point of the eigenvalue family as $\alpha\downarrow0$: every interval $(E-\varepsilon,E+\varepsilon)$ contains not only one but asymptotically $W_\alpha(E+\varepsilon)$ eigenvalues of $H_{\alpha,\kappa,g}$ for all sufficiently small $\alpha>0$. This settles the question left open after Corollary 8 of `smy530777/m1`.

The proof is completely elementary: Fourier transformation turns the nonlocal operator into a local Schrödinger operator in the dual variable $\xi$, where Dirichlet--Neumann bracketing on cubes, explicit lattice counts for the Dirichlet and Neumann Laplacian in a cube, and a small-$\alpha$ Riemann-sum estimate give both bounds.

---

## 1. Fourier representation and cube bracketing

### 1.1 Unitary Fourier representation

Let $\mathcal F:L^2(\mathbb R^d)\to L^2(\mathbb R^d)$ be the unitary Fourier transform and write $u=\widehat f$. On the standard core $C_c^\infty(\mathbb R^d)$,
$$
q_{\alpha,\kappa,g}(f)
=\kappa\int_{\mathbb R^d}|\xi|^\alpha|u(\xi)|^2\,d\xi
+g\int_{\mathbb R^d}|\nabla u(\xi)|^2\,d\xi ;
\tag{1.1}
$$
here $\int|x|^2|f(x)|^2dx=\int|\nabla \widehat f(\xi)|^2d\xi$ by Plancherel and the elementary Fourier identity $\widehat{x_jf}=i\partial_{\xi_j}\widehat f$. By the usual Friedrichs extension, $H_{\alpha,\kappa,g}$ is unitarily equivalent to the self-adjoint operator
$$
\widetilde H_{\alpha,\kappa,g}
=-g\Delta_\xi+\kappa|\xi|^\alpha
\tag{1.2}
$$
on $L^2(\mathbb R^d,\xi)$ with form domain
$\mathcal D=H^1(\mathbb R^d)\cap L^2(\mathbb R^d,|\xi|^\alpha d\xi)$.
Since $\kappa|\xi|^\alpha\to\infty$ as $|\xi|\to\infty$ ($\alpha>0$), $\widetilde H_{\alpha,\kappa,g}$ has compact resolvent and purely discrete spectrum; its eigenvalues are exactly those of $H_{\alpha,\kappa,g}$.

We denote
$$
V(\xi):=\kappa|\xi|^\alpha,\qquad E>0.
\tag{1.3}
$$

### 1.2 Dirichlet--Neumann bracketing

Fix $\ell>0$ and let
$$
\mathcal Q_\ell=\bigl\{Q_z=\textstyle\prod_{j=1}^d[z_j\ell,(z_j+1)\ell):z\in\mathbb Z^d\bigr\}
\tag{1.4}
$$
be the standard grid of cubes of side $\ell$. For $Q=Q_z$ put
$$
m_Q:=\inf_{\xi\in \overline Q}V(\xi),\qquad
M_Q:=\sup_{\xi\in \overline Q}V(\xi).
\tag{1.5}
$$
Let $\widetilde H_{D,Q}$ be the operator $-g\Delta_D+\kappa|\xi|^\alpha$ on $Q$ with Dirichlet boundary condition on $\partial Q$, and $\widetilde H_{N,Q}$ the corresponding Neumann operator. Let $\mathcal N_D(\ell,\lambda)$ (resp. $\mathcal N_N(\ell,\lambda)$) denote the number of eigenvalues $\le\lambda$ of the Dirichlet Laplacian $-g\Delta_D$ (resp. Neumann Laplacian $-g\Delta_N$) in a cube of side $\ell$.

**Lemma 1 (bracketing).** For every $E\in\mathbb R$,
$$
\sum_{Q\in\mathcal Q_\ell}\mathcal N_D(\ell,E-M_Q)
\ \le\ N_\alpha(E)\ \le\
\sum_{Q\in\mathcal Q_\ell}\mathcal N_N(\ell,E-m_Q).
\tag{1.6}
$$
Only finitely many cubes have a nonzero contribution.

**Proof.** The form domain $H^1(\mathbb R^d)$ decomposes as the closure of direct sums of $H^1(Q)$ over $Q\in\mathcal Q_\ell$, while the Dirichlet domain $\bigoplus_Q H^1_0(Q)$ is a subspace of $H^1(\mathbb R^d)$. Adding the nonnegative potential $V$ preserves the ordering of forms. By the min--max principle, the eigenvalues of the direct sum of the Dirichlet cube operators are $\ge$ those of $\widetilde H$ (hence fewer of them are $\le E$), and the eigenvalues of the direct sum of the Neumann cube operators are $\le$ those of $\widetilde H$ (hence more of them are $\le E$). On each cube $m_Q\le V\le M_Q$, so the comparison of forms gives
$$
\#\{\text{eigenvalues of }\widetilde H_{D,Q}\le E\}
\ge \mathcal N_D(\ell,E-M_Q),
$$
$$
\#\{\text{eigenvalues of }\widetilde H_{N,Q}\le E\}
\le \mathcal N_N(\ell,E-m_Q).
$$
Summing over $Q$ yields (1.6). Finiteness follows from $V(\xi)\to\infty$ and the fact that for all but finitely many cubes $m_Q>E$. $\square$

### 1.3 Exact Laplacian counts on a cube

The Dirichlet eigenvalues of $-g\Delta$ on $(0,\ell)^d$ are
$$
\frac{g\pi^2}{\ell^2}|n|^2,\qquad n\in\mathbb N_{\ge1}^d,
$$
and the Neumann eigenvalues are the same with $n\in\mathbb N_0^d$. Therefore, with the convention $\mathcal N=0$ for $\lambda<0$,
$$
\mathcal N_D(\ell,\lambda)=\#\Big\{n\in\mathbb N_{\ge1}^d:|n|\le R(\lambda)\Big\},
\quad
\mathcal N_N(\ell,\lambda)=\#\Big\{n\in\mathbb N_0^d:|n|\le R(\lambda)\Big\},
\tag{1.7}
$$
where
$$
R(\lambda):=\frac{\ell}{\pi}\sqrt{\frac{\lambda}{g}}\qquad(\lambda\ge0),
\qquad R(\lambda):=0\quad(\lambda<0).
\tag{1.8}
$$

**Lemma 2 (lattice count).** There is a constant $C_d^{\rm lat}>0$, depending only on $d$, such that for all $R\ge0$,
$$
\left|\mathcal N_D(\ell,\lambda)-\frac{\ell^d}{(2\pi)^d}\,\omega_d\,
\Big(\frac{(\lambda)_+}{g}\Big)^{d/2}\right|
\le C_d^{\rm lat}\bigl(R(\lambda)+1\bigr)^{d-1},
\tag{1.9}
$$
$$
\left|\mathcal N_N(\ell,\lambda)-\frac{\ell^d}{(2\pi)^d}\,\omega_d\,
\Big(\frac{(\lambda)_+}{g}\Big)^{d/2}\right|
\le C_d^{\rm lat}\bigl(R(\lambda)+1\bigr)^{d-1}.
\tag{1.10}
$$
One may take e.g. $C_d^{\rm lat}=4d\omega_d(1+\sqrt d)^d+4\cdot 3^d$.

**Proof.** Let $B_d(R)=\#\{n\in\mathbb Z^d:|n|\le R\}$. Comparing unit cubes centred at lattice points with the ball of radius $R$ gives, for $R\ge \sqrt d/2$,
$$
\omega_d\Big(R-\frac{\sqrt d}{2}\Big)^d\le B_d(R)\le \omega_d\Big(R+\frac{\sqrt d}{2}\Big)^d,
$$
and hence $|B_d(R)-\omega_dR^d|\le C_d'(R+1)^{d-1}$ for all $R\ge0$. Now split $\mathbb Z^d$ according to the signs of the coordinates. The points with no zero coordinate split equally among the $2^d$ orthants, so
$2^d\mathcal N_D(\ell,\lambda)=B_d(R)-Z_d(R)$, where $Z_d(R)$ is the number of lattice points in the ball having at least one zero coordinate; $Z_d(R)=O_d((R+1)^{d-1})$. Also $\mathcal N_N-\mathcal N_D$ counts nonnegative lattice points with at least one zero coordinate, again $O_d((R+1)^{d-1})$. Since $\frac{\ell^d}{(2\pi)^d}\omega_d(\lambda/g)^{d/2}
=\frac{\omega_d}{2^d}\big(\frac{\ell}{\pi}\sqrt{\lambda/g}\big)^d
=\frac{\omega_d}{2^d}R(\lambda)^d$, this proves (1.9)--(1.10). $\square$

---

## 2. Small-order Riemann-sum lemma

Define
$$
F(s):=\omega_d\,g^{-d/2}(E-s)_+^{d/2}\qquad(s\in\mathbb R),
\qquad
J:=\int_{\mathbb R^d}F(V(\xi))\,d\xi .
\tag{2.1}
$$
Then $J=(2\pi)^dW_\alpha(E)$ by the computation at the end of this section. For a given $\ell>0$ set
$$
S_D(\ell):=\sum_{Q\in\mathcal Q_\ell}\ell^d F(M_Q),
\qquad
S_N(\ell):=\sum_{Q\in\mathcal Q_\ell}\ell^d F(m_Q).
\tag{2.2}
$$
By (1.9)--(1.10) and (1.7)--(1.8), the two sides of the bracketing inequality (1.6) equal $(2\pi)^{-d}S_D(\ell)$ and $(2\pi)^{-d}S_N(\ell)$ up to the lattice-point error $\sum C_d^{\rm lat}(R(E-M_Q)+1)^{d-1}$ (respectively with $m_Q$). We estimate both errors and the difference between $S_D,S_N$ and $J$ in the next lemma.

**Lemma 3 (small-order Riemann bracketing).**
Let $d\ge1$, $\kappa,g>0$, $E>0$, and $0<\alpha\le\tfrac12$. Set
$$
\gamma:=\alpha^{3/2},\qquad \delta:=\alpha^3,\qquad
\ell:=\alpha^{-(d+2)},\qquad
r_0:=\Big(\frac{\sqrt d\,\kappa\,\ell\,\alpha}{\delta}\Big)^{\frac1{1-\alpha}}
=\Big(\frac{\sqrt d\,\kappa\,\ell}{\alpha^2}\Big)^{\frac1{1-\alpha}}.
\tag{2.3}
$$
Then, as $\alpha\downarrow0$,
$$
|S_D(\ell)-J|\le C_{d,\kappa,g,E}\,J\Big(\alpha^{3/4}+\alpha^{7/4}\Big)+C_{d,\kappa,g,E}\,(r_0+\ell)^d,
\tag{2.4}
$$
and the same bound holds for $|S_N(\ell)-J|$. Moreover
$$
\left|\frac{N_\alpha(E)}{J/(2\pi)^d}-1\right|
\le C_{d,\kappa,g,E}\Big(\alpha^{3/4}+\alpha^{7/4}
+\frac{(r_0+\ell)^d}{J}+\frac{R^d}{\ell J}\Big),
\tag{2.5}
$$
where $R=(E/\kappa)^{1/\alpha}$.

**Proof.** Write $B(\xi)=V(\xi)$ and note that for $0<\alpha\le1/2$,
$$
|\nabla V(\xi)|=\kappa\alpha|\xi|^{\alpha-1}.
\tag{2.6}
$$
We split the cubes into four classes.

**(i) Cubes meeting the central ball $| \xi|\le r_0$.**
Such cubes have centres in the ball of radius $r_0+\sqrt d\ell$, and their number is at most $C_d(r_0/\ell+1)^d$. On every such cube $0\le F(m_Q)\le F(M_Q)\le F(0)=C_0E^{d/2}$, while $\int_{| \xi|\le r_0+\sqrt d\ell}F(V)\le C_0E^{d/2}(r_0+\sqrt d\ell)^d$. Their total contribution to $S_D$, $S_N$ and $J$ is therefore at most $C_{d,\kappa,g,E}(r_0+\ell)^d$, which gives the last term in (2.4).

**(ii) Cubes disjoint from the central ball.**
On these cubes $|\xi|\ge r_0$ for all $\xi\in Q$, and the diameter of $Q$ is $\sqrt d\ell$. Hence, using (2.6) and the definition of $r_0$,
$$
M_Q-m_Q
\le \sqrt d\,\ell\,\sup_{\xi\in Q}|\nabla V(\xi)|
\le \sqrt d\,\ell\,\kappa\alpha r_0^{\alpha-1}
\le \delta .
\tag{2.7}
$$
In particular every point of such a cube differs from $m_Q,M_Q$ by at most $\delta$.

**(iii) Bad cubes.**
Call a cube outside the central ball bad if it is neither contained in $\{V\le E-\gamma\}$ nor in $\{V>E+\delta\}$. By (2.7), every point of a bad cube lies in
$$
\{E-\gamma-\delta\le V\le E+2\delta\}.
\tag{2.8}
$$
Put $\eta:=\gamma+2\delta\le2\gamma$ (for $\alpha\le1/4$). Using the radial substitution $s=\kappa|\xi|^\alpha/E$,
$$
\begin{aligned}
\mathrm{Vol}\{E-\eta\le V\le E+2\delta\}
&\le \frac{d\omega_d}{\alpha}\kappa^{-d/\alpha}
\int_{E-\eta}^{E+2\delta}V^{d/\alpha-1}\,dV\\
&\le \frac{C_d}{\alpha}\kappa^{-d/\alpha}E^{d/\alpha-1}(3\gamma+\delta)
\le C_d\,\frac{\gamma}{\alpha E}\,R^d,
\end{aligned}
\tag{2.9}
$$
with $R=(E/\kappa)^{1/\alpha}$. On a bad cube, $0\le F(m_Q)\le C_{d,E,g}\gamma^{d/2}$ (because $m_Q\ge E-\gamma-\delta$ on the enlarged cube by (2.8)), and $0\le F(M_Q)\le F(m_Q)$. Therefore the total contribution of all bad cubes to $S_N$ (and hence also to $S_D$) is bounded by
$$
C_{d,E,g}\gamma^{d/2}\,\mathrm{Vol}\{E-\eta\le V\le E+2\delta\}
\le C_{d,E,g}\,\frac{\gamma^{d/2+1}}{\alpha}\,R^d .
\tag{2.10}
$$
This is $O((\gamma/\alpha)^{d/2+1}J)$ after dividing by $J$, and $\gamma/\alpha=\alpha^{1/2}$.

**(iv) Good interior cubes: $Q$ outside the central ball and $M_Q\le E-\gamma$.**
For every $\xi\in Q$ we have $m_Q\le V(\xi)\le M_Q\le E-\gamma$, so
$$
F(M_Q)\le F(V(\xi))\le F(m_Q),
\qquad\text{hence}\qquad
\ell^dF(M_Q)\le\int_Q F(V)\le\ell^dF(m_Q).
\tag{2.11}
$$
The number of cubes contributing at all is at most $C_d(R/\ell+1)^d$: indeed, if $M_Q\le E$ or $m_Q\le E$, then $Q$ meets the ball $|\xi|\le R$, so its centre lies within $R+\sqrt d\ell/2$. For small $\alpha$ we have $R\gg\ell$. Put
$$
\Delta_\ell:=\sum_{\text{good }Q}\ell^d\big(F(m_Q)-F(M_Q)\big).
\tag{2.12}
$$
By (2.11), the deviation of either $S_D$ or $S_N$ from $\int F(V)$ over the good cubes is at most $\Delta_\ell$.

If $d=1$, then $E-s\ge\gamma$ for $s\in[m_Q,M_Q]$, so $|F'(s)|\le C_{E,g}\gamma^{-1/2}$; the mean-value theorem and (2.7) give
$$
\Delta_\ell\le C_{E,g}\,\delta\gamma^{-1/2}R^d ,
\tag{2.13}
$$
whose ratio to $J$ is $O(\alpha^{7/4})$ by (2.7) and (2.17).

Now let $d\ge2$ and put $a:=d/2-1\ge0$. For a good cube $Q$ and any $\xi\in Q$, the mean-value theorem, (2.7) and $m_Q\ge V(\xi)-\delta$ yield
$$
F(m_Q)-F(M_Q)\le C_{d,E,g}\,\delta\,(E-m_Q)_+^a
\le C_{d,E,g}\,\delta\,(E-V(\xi)+\delta)_+^a
\le C'_{d,E,g}\,\delta\,(E-V(\xi))_+^a ,
\tag{2.14}
$$
because on a good cube $E-V\ge E-M_Q\ge\gamma$ and $\delta/\gamma=\alpha^{3/2}\le1$. On $Q$ we have $E-V\ge\gamma$, and $V$ varies by at most $\delta$, so $(E-V)^a$ varies inside $Q$ by a factor at most $(1+\delta/\gamma)^a\le2$ (for small $\alpha$). Hence
$\ell^d(F(m_Q)-F(M_Q))\le C_{d,E,g}\delta\int_Q(E-V(\xi))_+^a\,d\xi$, and summing over the disjoint good cubes gives
$$
\Delta_\ell\le C_{d,E,g}\,\delta\int_{\{V\le E-\gamma\}}(E-V)_+^a\,d\xi .
\tag{2.15}
$$
To estimate this integral, set $w=(E-V)/E\in[0,1]$ (so $V=E(1-w)$ and $E-V=Ew$). Then
$d\xi=\frac{d\omega_d}{\alpha}\kappa^{-d/\alpha}E^{d/\alpha}(1-w)^{d/\alpha-1}dw$, and since $w\ge0$,
$$
\int_{\{V\le E-\gamma\}}(E-V)_+^a\,d\xi
\le \frac{d\omega_d}{\alpha}R^d E^a
\int_{0}^{1}w^a(1-w)^{d/\alpha-1}\,dw
=\frac{d\omega_d}{\alpha}R^d E^a B\!\left(\frac d2,\frac d\alpha\right)
\le C_{d}\,R^d E^a\alpha^{a}
=C_d\,R^d E^{d/2-1}\alpha^{d/2-1}.
\tag{2.16}
$$
Here we used $a+1=d/2$ and the standard Beta asymptotics
$B(d/2,d/\alpha)\sim\Gamma(d/2)(\alpha/d)^{d/2}$.
Thus $\Delta_\ell\le C_{d,\kappa,g,E}\delta R^d E^{d/2-1}\alpha^{d/2-1}$. Dividing by (2.17) (the formula for $J$ below) gives
$\Delta_\ell/J=O(\delta/(\alpha E))=O(\alpha^2)$. Together with the $d=1$ bound $O(\alpha^{7/4})$, in all dimensions
$\Delta_\ell\le C_{d,\kappa,g,E}J\alpha^{7/4}$ for small $\alpha$.

Combining (2.11), this bound on $\Delta_\ell$, the bad-cube bound (2.10) and the central bound (i) gives (2.4). The estimate for $S_N$ follows identically (in (2.11) one uses the same inequality from the other side).

Finally, the lattice-point error in (1.6): each contributing cube has
$R(\lambda)\le \frac{\ell}{\pi}\sqrt{E/g}=:A_E\ell$, so for $\ell\ge1$ the error per cube is at most $C_{d,E}(\ell+1)^{d-1}\le C'_{d,E}\ell^{d-1}$. The number of contributing cubes is at most $C_d(R/\ell+1)^d$, so the total lattice error is at most $C_{d,E}R^d/\ell$. Inserting the bounds for $S_D,S_N$ into (1.6) yields (2.5). $\square$

### 2.1 Evaluation of $J$ and lower bound

Using $V(\xi)=\kappa|\xi|^\alpha$, $R=(E/\kappa)^{1/\alpha}$ and $s=(r/R)^\alpha$,
$$
\begin{aligned}
J
&=\int_{\mathbb R^d}F(V(\xi))\,d\xi
=\omega_d g^{-d/2}\int_{|\xi|\le R}(E-\kappa|\xi|^\alpha)^{d/2}\,d\xi\\
&=\frac{d\omega_d^2}{\alpha}g^{-d/2}E^{d/2}R^d
\int_0^1(1-s)^{d/2}s^{d/\alpha-1}\,ds\\
&=\frac{d\omega_d^2}{\alpha}g^{-d/2}E^{d/2}R^d\,B\!\left(\frac d\alpha,1+\frac d2\right)\\
&=\omega_d^2 g^{-d/2}E^{d/2}R^d\,
\frac{\Gamma(1+d/\alpha)\Gamma(1+d/2)}{\Gamma(1+d/\alpha+d/2)}
=(2\pi)^dW_\alpha(E).
\end{aligned}
\tag{2.17}
$$
Moreover, by the standard Gamma-ratio asymptotics
$\Gamma(1+d/\alpha)/\Gamma(1+d/\alpha+d/2)\sim(d/\alpha)^{-d/2}$,
there exist $c_{d}>0$ and $\alpha_1(d)\in(0,\tfrac14]$ such that for $0<\alpha\le\alpha_1$,
$$
J\ge c_d\,g^{-d/2}E^{d/2}R^d\,\alpha^{d/2}.
\tag{2.18}
$$

---

## 3. Proof of the main theorem and corollary

**Proof of (0.5)--(0.6).**
Let $0<\alpha\le\alpha_0$, where $\alpha_0\le\min(\alpha_1,\tfrac14)$ is chosen so that $R\gg\ell$ and $R^d$ dominates the polynomial factor $(r_0+\ell)^d\alpha^{-d/2}$; this is possible because
$R^d=(E/\kappa)^{d/\alpha}$ grows exponentially in $1/\alpha$, while $r_0$ and $\ell$ are powers of $1/\alpha$ (see (2.3)).
Divide (2.5) by $J$ and use (2.18). The last term is
$$
\frac{(r_0+\ell)^d}{J}\le
C\,\frac{(r_0+\ell)^d}{R^d\alpha^{d/2}}\longrightarrow0
\quad\text{super-polynomially in }1/\alpha,
$$
the lattice term is
$$
\frac{R^d}{\ell J}\le C\,\frac{1}{\ell\alpha^{d/2}}=C\alpha^{d+2-d/2}=C\alpha^{d/2+2},
$$
and the remaining terms are $O(\alpha^{3/4})+O(\alpha^{7/4})$. Hence
$\frac{N_\alpha(E)}{W_\alpha(E)}=1+O_{d,\kappa,g,E}(\alpha^{3/4})$, which is (0.5)--(0.6). $\square$

**Proof of (0.8)--(0.9).**
Let $0<\kappa<a<b$. By (0.5),
$N_\alpha(b)-N_\alpha(a)=W_\alpha(b)-W_\alpha(a)+o(W_\alpha(b))+o(W_\alpha(a))$.
Now
$$
\frac{W_\alpha(a)}{W_\alpha(b)}
=
\Big(\frac ab\Big)^{d/\alpha}\Big(\frac ab\Big)^{d/2}
\longrightarrow0,
$$
since $a<b$ and $\alpha\downarrow0$ (the factors involving $\kappa,g$ and the Gamma ratio cancel between $a$ and $b$). Thus $N_\alpha(b)-N_\alpha(a)=W_\alpha(b)(1+o(1))$, proving (0.8). Taking $a=E-\varepsilon$, $b=E+\varepsilon$ gives (0.9); if $E-\varepsilon\le\kappa$, use $N_\alpha(E-\varepsilon)=0$ for small $\alpha$ (or simply $N_\alpha(E-\varepsilon)\ge0$ and $N_\alpha(E+\varepsilon)\sim W_\alpha(E+\varepsilon)$). $\square$

**Remark (sharper than mere non-emptiness).** Equation (0.8) shows that for small $\alpha$ the overwhelming majority of the eigenvalues below $b$ lie above $a$: the eigenvalue counting function grows so fast with energy at fixed small $\alpha$ that the annulus $\{a\le E_n\le b\}$ carries asymptotically all states counted below $b$. In particular the eigenvalues become dense in every compact subinterval of $(\kappa,\infty)$ as $\alpha\downarrow0$.

---

## 4. Scope, limitations, and relation to archived results

1. **What is proved.** For the quadratic-confined fractional oscillator ($p=2$) in any dimension $d\ge1$, the exact phase-space Weyl formula $W_\alpha(E)$ is valid in the small-order regime $\alpha\downarrow0$ at fixed $E>\kappa$, with quantitative relative error $O(\alpha^{3/4})$. This yields accumulation of eigenvalues at every point of $(\kappa,\infty)$ and equation (0.8).
2. **What is not proved / limitations.**
   - Only $p=2$ (quadratic confinement) is treated; the cube bracketing uses locality of $-g\Delta_\xi$ in Fourier space. General $p\neq2$ would require a different localization argument.
   - The statement concerns $\alpha\downarrow0$ with $E>\kappa$ fixed. It is complementary to the archived fixed-$\alpha$, $E\to\infty$ Weyl law (volume I, (3.17)); neither implies the other.
   - The rate $O(\alpha^{3/4})$ in (0.6) is far from optimal; no sharp second-order term in $\alpha$ is claimed. The fixed-index expansion $E_n=\kappa+\kappa\frac{\alpha}{p}\log(1/\alpha)+O_n(\alpha)$ of `smy530777/m1` is not refined here.
   - For $E<\kappa$, the archived report proves $N_\alpha(E)=0$ for all sufficiently small $\alpha$; for $E=\kappa$ the bottom eigenvalue tends to $\kappa$ from above (published first-order asymptotics). These boundary cases are outside the main theorem.
   - No claim of literature priority is made.
3. **Relation to archived material.** The archived volume I Theorem 3 gives the phase-space constant and the standard fixed-$\alpha$ high-energy Weyl law. The archived volume II report `smy530777/m1`, Corollary 8, explicitly does **not** claim that eigenvalues accumulate at individual points of $(\kappa,\infty)$ ("Whether eigenvalues accumulate at each individual point of $(\kappa,\infty)$ is not claimed here."). Corollary (0.8)--(0.9) above settles exactly that point and strengthens it to the asymptotic formula (0.8).

---

## 5. Deterministic verification (`verify.py`)

`verify.py` is deterministic (no random sampling) and prints `ALL CHECKS PASSED` at the end. It checks:

1. **Phase-space formula (2.17):** for $d=1,2,3$ and several $\alpha,E,\kappa,g$, the Beta/Gamma expression $W_\alpha(E)$ agrees with direct radial quadrature of $(2\pi)^{-d}\omega_d\int_0^R(E-\kappa r^\alpha)^{d/2}dr$ to better than $10^{-9}$ relative error.
2. **Lattice count lemma (1.9)--(1.10):** exact enumeration of $\mathcal N_D,\mathcal N_N$ in $d=1,2,3$ for a range of $R$ satisfies the explicit bounds with $C_d^{\rm lat}=4d\omega_d(1+\sqrt d)^d+4\cdot3^d$.
3. **Cube bracketing (1.6):** explicit Dirichlet/Neumann counts on cubes for $d=1$, $\alpha\in\{0.5,0.3,0.2\}$, $E=2$, $\ell=10$ bracket the exact Fourier-grid eigenvalue count.
4. **Fourier-grid diagonalisation:** spectral discretisation of $H_{\alpha,1,1}$ on a periodic box (matrices of size $N=512$--$1536$, verified stable under $N,L$ refinement) gives eigenvalue counts below $E=2$ for $\alpha=0.4,0.3,0.25,0.2,0.15$ that agree with $W_\alpha(2)$ within $4\%$ and converge toward it.
5. **Corollary (0.8)--(0.9) algebra:** for sample $E=2,\varepsilon=0.2$ and small $\alpha$, the exact formula gives $W_\alpha(E+\varepsilon)-W_\alpha(E-\varepsilon)>0$ and ratio $W_\alpha(E-\varepsilon)/W_\alpha(E+\varepsilon)\to0$.
6. **Remainder bookkeeping:** the exponents in (2.5) are checked symbolically/numerically to be positive, and the Gamma-ratio lower bound (2.18) is checked over the tested $\alpha$ range.

Numerical finite-box eigenvalues are used only as corroboration of the proved theorem, never as inputs to the proof.
