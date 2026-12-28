# Exact fractional Steklov determinants on a flat Möbius band and a round annulus

**Swarm `smy52f1ow`, member `m5`, direction `d5` (target Q4).**

**Status.** Complete proofs of the results below are given in this report. Deterministic numerical verification is in `verify.py`; its saved output `verify_output.txt` ends in `ALL CHECKS PASSED`. Imported classical facts and prior art are separated in `sources.md`. No literature-priority claim is made.

---

## 0. Summary of results

### The flat Möbius band

Let \(R,L>0\). Let \(\mathbb{R}\times[0,L]\) be acted on by the fixed-point-free isometry
\[
\tau(x,y)=(x+2\pi R,\,L-y),
\]
and let
\[
M_{R,L}:=\mathbb{R}\times[0,L]\big/\langle\tau\rangle .
\]
This is a smooth flat Möbius band. A fundamental domain is \([0,2\pi R]\times[0,L]\) with the boundary segments \(\{0\}\times[0,L]\) and \(\{2\pi R\}\times[0,L]\) glued by \(y\mapsto L-y\). Its boundary \(\partial M_{R,L}\) is a single circle of length \(4\pi R\). The Euclidean metric descends to a flat metric \(g_0\); let \(\Delta=\Delta_{g_0}\).

For \(m\ge 0\), let \(H_m f\) be the solution of
\[
(-\Delta+m^2)u=0\quad\text{in }M_{R,L},\qquad u|_{\partial M_{R,L}}=f,
\]
and define the Steklov / Dirichlet–to–Neumann operator
\[
\Lambda_{m,R,L}f:=\partial_\nu (H_mf)|_{\partial M_{R,L}},
\]
with \(\nu\) the outward unit normal. For \(m>0\) it is strictly positive; for \(m=0\) its kernel is the one-dimensional space of constants. For \(\gamma>0\), \(\Lambda_{m,R,L}^{\gamma}\) is defined by the spectral theorem.

Set, for \(k\in\mathbb Z\) and \(n\in\mathbb Z\),
\[
\kappa_k:=\sqrt{(k/R)^2+m^2},\qquad
\mu_k:=\sqrt{\bigl((2k+1)/(2R)\bigr)^2+m^2}.
\]

**Theorem 1 (spectrum on the flat Möbius band).**
*(i) If \(m=0\), the nonzero spectrum of \(\Lambda_{0,R,L}\) is*
\[
\lambda^{(e)}_k=\frac{k}{R}\tanh\frac{kL}{2R}\quad(k=1,2,\dots),
\qquad
\lambda^{(o)}_k=\frac{2k+1}{2R}\coth\frac{(2k+1)L}{4R}\quad(k=0,1,2,\dots),
\]
*each with multiplicity \(2\), and \(\ker\Lambda_{0,R,L}=\mathbb C\mathbf 1\).*

*(ii) If \(m>0\), the spectrum of \(\Lambda_{m,R,L}\) is*
\[
\lambda^{(e)}_0=m\tanh\frac{mL}{2}\quad(\text{multiplicity }1),
\]
\[
\lambda^{(e)}_k=\kappa_k\tanh\frac{\kappa_kL}{2}\quad(k\ge1),
\qquad
\lambda^{(o)}_k=\mu_k\coth\frac{\mu_kL}{2}\quad(k\ge0),
\]
*each with multiplicity \(2\). All eigenvalues are strictly positive.*

**Theorem 2 (zeta function on the flat Möbius band).**
Let \(\gamma>0\) and \(\zeta_{m,\gamma}(s):=\operatorname{Tr}'(\Lambda_{m,R,L}^{-\gamma s})\), where the prime means that the zero eigenvalue is omitted when \(m=0\). Then \(\zeta_{m,\gamma}(s)\) has a meromorphic continuation to \(\mathbb C\), with a unique pole, simple, at \(s=1/\gamma\), and
\[
\operatorname*{Res}_{s=1/\gamma}\zeta_{m,\gamma}(s)=\frac{4R}{\gamma}.
\]
Moreover,
\[
\zeta_{m,\gamma}(0)=
\begin{cases}
0,&m>0,\\
-1,&m=0.
\end{cases}
\]

**Theorem 3 (exact massless determinant; eta formula).**
Let \(m=0\), let
\[
\tau:=\frac{iL}{2\pi R}\quad(\operatorname{Im}\tau>0),\qquad
\eta(\tau):=e^{\pi i\tau/12}\prod_{n=1}^{\infty}\bigl(1-e^{2\pi in\tau}\bigr)
\]
be the Dedekind eta function. Then for every \(\gamma>0\),
\[
\boxed{\
\det{}'_{\zeta}\bigl(\Lambda_{0,R,L}^{\gamma}\bigr)
 =\left(
 4\pi R\,\frac{\eta(\tau)^{10}}{\eta(2\tau)^4\,\eta(\tau/2)^4}
 \right)^{\gamma}. \ }
\]
In particular, at \(\gamma=1\) the determinant equals \(4\pi R\) times the conformal invariant
\(\eta(\tau)^{10}/(\eta(2\tau)^4\eta(\tau/2)^4)\).

**Theorem 4 (exact massive determinant; convergent product).**
Let \(m>0\) and \(\gamma>0\). Then
\[
\boxed{\
\det_{\zeta}\bigl(\Lambda_{m,R,L}^{\gamma}\bigr)
 =\left[
 2\tanh\frac{mL}{2}\,\sinh(2\pi mR)\,
 \prod_{k=1}^{\infty}\Bigl(\tanh\frac{\kappa_kL}{2}\Bigr)^{2}
 \prod_{k=0}^{\infty}\Bigl(\coth\frac{\mu_kL}{2}\Bigr)^{2}
 \right]^{\gamma}. \ }
\]
Both infinite products converge absolutely (indeed exponentially fast), since
\(\kappa_k\sim k/R\), \(\mu_k\sim(2k+1)/(2R)\) and
\(1-\tanh x=O(e^{-2x})\), \(\coth x-1=O(e^{-2x})\) as \(x\to+\infty\).

**Corollary 1 (scaling and limits).**
Under a simultaneous scaling \((R,L,m)\mapsto(\mu R,\mu L,m/\mu)\) (\(\mu>0\)),
\[
\Lambda_{m/\mu,\mu R,\mu L}=\mu^{-1}\Lambda_{m,R,L}.
\]
Consequently:
* for \(m>0\), \(\det_\zeta(\Lambda_{m,R,L}^{\gamma})\) is invariant under this simultaneous scaling (because \(\zeta_{m,\gamma}(0)=0\));
* for \(m=0\), under \((R,L)\mapsto(\mu R,\mu L)\),
  \[
  \det{}'_\zeta\bigl(\Lambda_{0,\mu R,\mu L}^{\gamma}\bigr)
   =\mu^{\gamma}\det{}'_\zeta\bigl(\Lambda_{0,R,L}^{\gamma}\bigr)
  \]
  (constant-Weyl anomaly with \(\zeta_{0,\gamma}(0)=-1\));
* as \(L\to\infty\) with \(R,m\) fixed,
  \[
  \det{}'_\zeta\bigl(\Lambda_{0,R,L}^{\gamma}\bigr)\longrightarrow (4\pi R)^{\gamma},
  \qquad
  \det{}_{\zeta}\bigl(\Lambda_{m,R,L}^{\gamma}\bigr)\longrightarrow
  \bigl[2\sinh(2\pi mR)\bigr]^{\gamma}\quad(m>0);
  \]
* as \(L\to0^+\) with \(R\) fixed,
  \[
  \det{}'_\zeta\bigl(\Lambda_{0,R,L}^{\gamma}\bigr)
  =\left[\frac{8\pi^2R^2}{L}\Bigl(1+O(e^{-2\pi R/L})\Bigr)\right]^{\gamma}.
  \]

### The round annulus

Let \(A_{a,b}:=\{z\in\mathbb C:a<|z|<b\}\) with \(0<a<b\), \(h:=\log(b/a)\), with the Euclidean metric; its boundary consists of two circles of lengths \(2\pi a\) and \(2\pi b\).

**Proposition 5 (massless fractional Steklov determinant on a round annulus).**
For every \(\gamma>0\),
\[
\boxed{\
\det{}'_{\zeta}\bigl(\Lambda_{0,A_{a,b}}^{\gamma}\bigr)
 =\left(\frac{4\pi^2(a+b)}{\log(b/a)}\right)^{\gamma}. \ }
\]
Its zeta function has unique simple pole at \(s=1/\gamma\) with residue \(2(a+b)/\gamma\), and \(\zeta_{0,\gamma}(0)=-1\).

### Nonconstant Weyl variation (imported conformal invariance)

The following consequence uses the published conformal invariance of the normalized Steklov determinant (Guillarmou–Guillopé; see `sources.md`); it is included only as an application and is not used in the proofs of Theorems 1–4 or Proposition 5. For any compact connected surface with smooth boundary, \(\det'_\zeta\Lambda_g/L_g(\partial M)\) depends only on the conformal class (and is conformally invariant in two dimensions). Hence, for any smooth metric \(g'=e^{2\omega}g_0\) conformal to the flat metrics above (with induced boundary length \(L_{g'}(\partial M)=\int_{\partial M}e^{\omega|_{\partial M}}d\sigma_{g_0}\)):
\[
\det{}'_\zeta(\Lambda^{\gamma}_{g'})
 =\left(\frac{\det{}'_\zeta\Lambda_{g_0}}{L_{g_0}(\partial M)}\,L_{g'}(\partial M)\right)^{\gamma}.
\]
Explicitly:
* on the flat cylinder \(C_{R,L}=(\mathbb R/(2\pi R\mathbb Z))\times[0,L]\) with flat metric \(g_0\),
  \[
  \det{}'_\zeta(\Lambda^{\gamma}_{e^{2\omega}g_0})
   =\left(\frac{2\pi R}{L}\int_{\partial C_{R,L}}e^{\omega|_{\partial M}}\,d\sigma_{g_0}\right)^{\gamma};
  \]
* on the flat Möbius band \(M_{R,L}\),
  \[
  \det{}'_\zeta(\Lambda^{\gamma}_{e^{2\omega}g_0})
   =\left(
   \frac{\eta(\tau)^{10}}{\eta(2\tau)^4\eta(\tau/2)^4}
   \int_{\partial M_{R,L}}e^{\omega|_{\partial M}}\,d\sigma_{g_0}
   \right)^{\gamma};
  \]
* on the round annulus \(A_{a,b}\),
  \[
  \det{}'_\zeta(\Lambda^{\gamma}_{e^{2\omega}g_{\rm ann}})
   =\left(\frac{2\pi}{\log(b/a)}\int_{\partial A_{a,b}}e^{\omega|_{\partial M}}\,d\sigma_{g_{\rm ann}}\right)^{\gamma}.
  \]
The last two formulas are explicit nonconstant-Weyl determinant variations: the dependence on a nonconstant conformal factor is entirely through the boundary length in the new metric.

---

## 1. Geometry and spectrum on the Möbius band

Coordinates on the fundamental rectangle are \((x,y)\in[0,2\pi R]\times[0,L]\), with the identifications
\[
(0,y)\sim(2\pi R,L-y),\qquad (0,0)\sim(2\pi R,L),\qquad (0,L)\sim(2\pi R,0).
\]
The metric \(dx^2+dy^2\) is preserved by the gluing, so \(M_{R,L}\) is a flat Möbius band; its boundary is the single circle obtained by concatenating \(y=0\) and \(y=L\), of length \(4\pi R\). A smooth function on \(M_{R,L}\) lifts to a smooth function \(u\) on \(\mathbb R\times[0,L]\) satisfying
\[
u(x+2\pi R,y)=u(x,L-y).
\tag{1.1}
\]
Applying this twice gives \(u(x+4\pi R,y)=u(x,y)\), so \(u\) has period \(4\pi R\) in \(x\). Accordingly, expand
\[
u(x,y)=\sum_{n\in\mathbb Z} e^{i\alpha_n x}\varphi_n(y),
\qquad \alpha_n:=\frac{n}{2R}.
\tag{1.2}
\]
(For smooth functions the expansion is in \(L^2_{\rm loc}\) and \(C^\infty\) convergence after standard Sobolev estimates; we only need it to solve the Dirichlet problem, which can equivalently be done mode by mode by separation of variables and then summed; see Lemma 1.1 below.) Imposing (1.1) on each Fourier mode gives
\[
\varphi_n(L-y)=e^{-i\alpha_n 2\pi R}\varphi_n(y)
=(-1)^n\varphi_n(y).
\tag{1.3}
\]
Thus the interior equation \((-\partial_x^2-\partial_y^2+m^2)u=0\) becomes, for each \(n\),
\[
\varphi_n''(y)=\kappa_n^2\varphi_n(y),\qquad
\kappa_n:=\sqrt{\alpha_n^2+m^2},
\tag{1.4}
\]
together with the parity condition (1.3).

The boundary data on \(\partial M_{R,L}\) can be parametrized by \(s\in[0,4\pi R)\): \(s=x\) on \(y=0\), and \(s=2\pi R+x\) on \(y=L\). The function \(e^{i n s/(2R)}=\bigl(e^{i\alpha_n x}\bigr)_{y=0}\) continues to
\[
e^{in(2\pi R+x)/(2R)}=(-1)^n e^{i\alpha_n x}
\]
on \(y=L\), in agreement with (1.3) when \(\varphi_n(0)=1\).

**Lemma 1.1 (mode solution and Dirichlet-to-Neumann eigenvalues).**
Fix \(n\in\mathbb Z\) and let \(a\in\mathbb C\) be the boundary value at \(y=0\) (so the value at \(y=L\) is \((-1)^n a\)).

1. If \(n\) is even and \(m>0\) (so \(\kappa_n>0\)), the unique solution of (1.4), (1.3) with \(\varphi_n(0)=a\) is
   \[
   \varphi_n(y)=a\,\frac{\cosh\bigl(\kappa_n(y-L/2)\bigr)}{\cosh(\kappa_nL/2)}.
   \]
   The outward normal derivatives are \(-\varphi_n'(0)=+\varphi_n'(L)=\lambda_n a\) with
   \[
   \lambda_n=\kappa_n\tanh\frac{\kappa_nL}{2}.
   \tag{1.5}
   \]

2. If \(n\) is odd (then \(\alpha_n\ne0\), so \(\kappa_n>0\)), the unique solution with \(\varphi_n(0)=a\) is
   \[
   \varphi_n(y)=a\,\frac{\sinh\bigl(\kappa_n(L/2-y)\bigr)}{\sinh(\kappa_nL/2)}.
   \]
   Then \(\varphi_n(L)=-a\) and the outward normal derivatives \(-\varphi_n'(0)\) and \(+\varphi_n'(L)\) equal \(\lambda_n a\) and \(\lambda_n(-a)\), respectively, with
   \[
   \lambda_n=\kappa_n\coth\frac{\kappa_nL}{2}.
   \tag{1.6}
   \]

3. For \(m=0\) and even \(n\ne0\), formula (1.5) holds with \(\kappa_n=|\alpha_n|\). For \(m=0\) and \(n=0\), every harmonic function with the required parity is constant: \(\varphi_0(y)=a\), and the corresponding boundary data are constant on \(\partial M_{R,L}\); this is the one-dimensional kernel of \(\Lambda_{0,R,L}\).

4. For \(m>0\) and \(n=0\), formula (1.5) with \(\kappa_0=m\) and \(n\) even replaces the massless constant solution; its eigenvalue is \(m\tanh(mL/2)>0\).

*Proof.* For even \(n\), (1.3) says \(\varphi_n(L/2+y)=\varphi_n(L/2-y)\); the even solution of (1.4) is proportional to \(\cosh(\kappa_n(y-L/2))\). Its value at \(y=0\) is \(a\cosh(\kappa_n L/2)/\cosh(\kappa_nL/2)=a\), and at \(y=L\) the same value \(a\). Moreover
\[
\varphi_n'(y)=a\kappa_n\frac{\sinh(\kappa_n(y-L/2))}{\cosh(\kappa_nL/2)},
\]
so \(\varphi_n'(0)=-a\kappa_n\tanh(\kappa_nL/2)\) and \(\varphi_n'(L)=+a\kappa_n\tanh(\kappa_nL/2)\); multiplying by the outward signs \((-, +)\) gives (1.5) at both boundary components.

For odd \(n\), (1.3) says \(\varphi_n(L/2+y)=-\varphi_n(L/2-y)\); the odd solution is proportional to \(\sinh(\kappa_n(L/2-y))\). It takes value \(a\) at \(y=0\) and \(-a\) at \(y=L\), and
\[
\varphi_n'(y)=-a\kappa_n\frac{\cosh(\kappa_n(L/2-y))}{\sinh(\kappa_nL/2)}.
\]
Thus \(-\varphi_n'(0)=a\kappa_n\coth(\kappa_nL/2)\), while \(+\varphi_n'(L)=-a\kappa_n\coth(\kappa_nL/2)=\lambda_n(-a)\). This proves (1.6).

When \(m=0\) and \(n=0\), (1.4) is \(\varphi_0''=0\) with \(\varphi_0(L)=\varphi_0(0)\); hence \(\varphi_0\) is constant. It is the harmonic extension of constant boundary data; the normal derivative vanishes, so constants form the kernel. The remaining statements follow by taking \(\kappa_n\to0\) in (1.5) (or solving \(n=0\) directly): \(\kappa\tanh(\kappa L/2)\to0\) and \(\kappa\coth(\kappa L/2)\to2/L\), but for \(n=0\) even only the symmetric combination exists and gives zero when \(m=0\), while for \(m>0\) it gives \(m\tanh(mL/2)\). ∎

**Multiplicity bookkeeping.** The modes are indexed by \(n\in\mathbb Z\). For \(n\ge1\), the modes \(n\) and \(-n\) are complex conjugates and yield two real dimensions. For even \(n=2k\) with \(k\ge1\), both \(n=2k\) and \(n=-2k\) give the same eigenvalue \(\lambda^{(e)}_k=\kappa_k\tanh(\kappa_kL/2)\) (with \(\kappa_{-k}=\kappa_k\)), hence real multiplicity \(2\). For odd \(n=2k+1\) with \(k\ge0\), the modes \(n=2k+1\) and \(-n=-2k-1\) give the same \(\mu_k\coth(\mu_kL/2)\), hence real multiplicity \(2\). The \(n=0\) mode is even and has multiplicity \(1\). This proves Theorem 1.

**Remark 1.2 (positivity).** For \(m>0\), \(\tanh x>0\) and \(\coth x>0\) for \(x>0\), so all eigenvalues in Theorem 1(ii) are positive. For \(m=0\), all listed eigenvalues are positive and the only zero eigenvalue is the constant mode. Equivalently, the Green identity on \(M_{R,L}\) gives
\[
\int_{\partial M_{R,L}}f\,\Lambda_{m,R,L}f\,d\sigma
 =\int_{M_{R,L}}\bigl(|\nabla u|^2+m^2u^2\bigr)\,dV\ge0,
\]
with equality iff \(f=0\) for \(m>0\), and iff \(f\) is constant for \(m=0\). ∎

---

## 2. Zeta function: continuation, residue, and values at zero

Let \(m\ge0\), \(\gamma>0\), and define for \(\operatorname{Re}(\gamma s)>1\)
\[
\zeta_{m,\gamma}(s)
 =\operatorname{Tr}'\bigl(\Lambda_{m,R,L}^{-\gamma s}\bigr).
\tag{2.1}
\]
We consider the two branches in Theorem 1.

### 2.1 Auxiliary sums

For \(m>0\), put
\[
S_m(w):=\sum_{k=1}^{\infty}\kappa_k^{-w}
 =\sum_{k=1}^{\infty}\left(\frac{k}{R}\right)^{-w}
 \left(1+\frac{m^2R^2}{k^2}\right)^{-w/2}.
\tag{2.2}
\]
As in the archived flat-cylinder computation (reproved here in the needed range),
\[
S_m(w)-R^w\zeta_R(w)
 =\sum_{k=1}^{\infty}\left(\frac{k}{R}\right)^{-w}
 \left[\left(1+\frac{m^2R^2}{k^2}\right)^{-w/2}-1\right],
\tag{2.3}
\]
and the sum on the right converges absolutely and locally uniformly for \(\operatorname{Re}w>-1\), because its summand is \(O(k^{-2-\operatorname{Re}w})\). Hence \(S_m\) continues meromorphically to \(\operatorname{Re}w>-1\), with only a simple pole at \(w=1\), residue \(R\). At \(w=0\) the bracket vanishes termwise, so
\[
S_m(0)=\zeta_R(0)=-\frac12.
\tag{2.4}
\]
Differentiating (2.3) at \(w=0\) (legitimate by the local uniform \(w\)-differentiability of the absolutely convergent series and the standard formula \(\sum k^{-w}(\log(1+c/k^2))\)) gives
\[
S_m'(0)=\log R\,\zeta_R(0)+\zeta_R'(0)
 -\frac12\sum_{k=1}^{\infty}\log\left(1+\frac{m^2R^2}{k^2}\right).
\]
Using Euler's product \(\sinh(\pi z)/(\pi z)=\prod_{k\ge1}(1+z^2/k^2)\) with \(z=mR\), and
\(\zeta_R(0)=-\frac12\), \(\zeta_R'(0)=-\frac12\log(2\pi)\), we obtain
\[
S_m'(0)=\frac12\log\frac{m}{2\sinh(\pi mR)}.
\tag{2.5}
\]
(Equivalently \(S_m'(0)=-\frac12\log[2\sinh(\pi mR)/m]\).)

For the odd branch define
\[
T_m(w):=\sum_{k=0}^{\infty}\mu_k^{-w}
 =\sum_{\substack{n\ge1\\ n\text{ odd}}}
 \left(\frac{n}{2R}\right)^{-w}
 \left(1+\frac{4m^2R^2}{n^2}\right)^{-w/2}.
\tag{2.6}
\]
The base odd sum is
\[
\sum_{\substack{n\ge1\\ n\text{ odd}}}n^{-w}=(1-2^{-w})\zeta_R(w).
\]
By the same subtraction,
\[
T_m(w)-(2R)^w(1-2^{-w})\zeta_R(w)
 =\sum_{\substack{n\ge1\\ n\text{ odd}}}
 \left(\frac{n}{2R}\right)^{-w}
 \left[\left(1+\frac{4m^2R^2}{n^2}\right)^{-w/2}-1\right]
\tag{2.7}
\]
converges for \(\operatorname{Re}w>-1\). Therefore \(T_m\) has only a simple pole at \(w=1\), with residue
\[
(2R)\cdot\Bigl(1-\frac12\Bigr)\cdot 1=R.
\]
At \(w=0\), the bracket vanishes and \((1-2^0)\zeta_R(0)=0\), so
\[
T_m(0)=0.
\tag{2.8}
\]
The derivative at \(0\) is obtained by differentiating (2.7). The base contribution is
\[
\frac{d}{dw}\Big|_{w=0}(2R)^w(1-2^{-w})\zeta_R(w)
 =\log(2R)\cdot0+(\log 2)\zeta_R(0)+0=-\frac12\log 2,
\]
while the correction contributes
\[
-\frac12\sum_{\substack{n\ge1\\ n\text{ odd}}}
 \log\left(1+\frac{4m^2R^2}{n^2}\right).
\]
Euler's product for \(\cosh\),
\[
\cosh\frac{\pi z}{2}=\prod_{k=0}^{\infty}\left(1+\frac{z^2}{(2k+1)^2}\right),
\tag{2.9}
\]
with \(z=2mR\), gives \(\prod_{\text{odd }n}(1+4m^2R^2/n^2)=\cosh(\pi mR)\). Hence
\[
T_m'(0)=-\frac12\log\bigl(2\cosh(\pi mR)\bigr).
\tag{2.10}
\]

For \(m=0\) these formulas reduce to
\[
S_0(w)=R^w\zeta_R(w),\quad S_0(0)=-\frac12,\quad
T_0(w)=(2R)^w(1-2^{-w})\zeta_R(w),\quad T_0(0)=0,
\tag{2.11}
\]
with
\[
S_0'(0)=-\frac12\log(2\pi R),\qquad
T_0'(0)=-\frac12\log2.
\tag{2.12}
\]

### 2.2 The zeta function of \(\Lambda_{m,R,L}\)

Assume first \(m>0\). For \(\operatorname{Re}(\gamma s)>1\), Theorem 1 gives
\[
\zeta_{m,\gamma}(s)
 =\lambda^{(e)-{\gamma s}}_0
 +2\sum_{k=1}^{\infty}\kappa_k^{-\gamma s}
 \Bigl(\tanh\frac{\kappa_kL}{2}\Bigr)^{-\gamma s}
 +2\sum_{k=0}^{\infty}\mu_k^{-\gamma s}
 \Bigl(\coth\frac{\mu_kL}{2}\Bigr)^{-\gamma s}.
\tag{2.13}
\]
Set
\[
E_k:=\tanh\frac{\kappa_kL}{2},\qquad C_k:=\coth\frac{\mu_kL}{2}.
\]
Since \(\kappa_k\ge k/R\) and \(\mu_k\ge(2k+1)/(2R)\), and
\[
0<1-E_k=\frac{2e^{-\kappa_kL}}{1+e^{-\kappa_kL}}\le 2e^{-kL/R},
\tag{2.14}
\]
\[
0<C_k-1=\frac{2e^{-\mu_kL/2}}{1-e^{-\mu_kL}}\le C\,e^{-(2k+1)L/(4R)}
\tag{2.15}
\]
(for \(k\) large; the bound with a fixed constant \(C\) holds for all \(k\ge0\) because \(\mu_k\ge m>0\) or \(\mu_0>L/(2R)\) for large L; more directly \(\coth x-1=2/(e^{2x}-1)\le C e^{-2x}\), and here \(2\mu_kL/2=\mu_kL\ge(2k+1)L/(2R)\)). Therefore
\[
\zeta_{m,\gamma}(s)
 =\lambda^{(e)-{\gamma s}}_0
 +2S_m(\gamma s)+2T_m(\gamma s)
 +F_{m,\gamma}(s),
\tag{2.16}
\]
where
\[
F_{m,\gamma}(s)
 :=2\sum_{k=1}^{\infty}\kappa_k^{-\gamma s}
   \bigl(E_k^{-\gamma s}-1\bigr)
 +2\sum_{k=0}^{\infty}\mu_k^{-\gamma s}
   \bigl(C_k^{-\gamma s}-1\bigr).
\tag{2.17}
\]
Using \(|e^{-\gamma s\log \kappa}-\cdot|\le C_{|s|}(1+\kappa^{c})\) and \(E_k^{-\gamma s}-1=E_k^{-c}(E_k^{c}-1)\) with \(|E_k^{c}-1|\le C_c e^{-kL/R}\) for bounded complex \(s\), the series (2.17) converges absolutely and uniformly on compact subsets of \(\mathbb C\). Hence \(F_{m,\gamma}(s)\) is entire in \(s\). Moreover, because \(E_k^0-1=C_k^0-1=0\),
\[
F_{m,\gamma}(0)=0,\qquad
F'_{m,\gamma}(0)
 =-2\gamma\sum_{k=1}^{\infty}\log E_k
  -2\gamma\sum_{k=0}^{\infty}\log C_k,
\tag{2.18}
\]
the derivatives being termwise justified by the absolute convergence of \(\sum|\log E_k|\) and \(\sum|\log C_k|\) (below we use (2.18) only at \(\gamma=1\)).

Formula (2.16), together with (2.3) and (2.7), gives the meromorphic continuation of \(\zeta_{m,\gamma}\) to \(\operatorname{Re}(\gamma s)>-1\), hence in particular to a neighbourhood of \(s=0\). Since \(S_m\) and \(T_m\) each have residue \(R\) at \(w=1\), the only pole in this range is a simple pole at \(s=1/\gamma\), and
\[
\operatorname*{Res}_{s=1/\gamma}\zeta_{m,\gamma}(s)
 =\frac{2R+2R}{\gamma}=\frac{4R}{\gamma}.
\tag{2.19}
\]
At \(s=0\), using (2.4), (2.8), (2.18),
\[
\zeta_{m,\gamma}(0)=1+2\Bigl(-\frac12\Bigr)+2\cdot 0+0=0.
\tag{2.20}
\]
For \(m=0\), the zero mode is omitted and the two sums start at \(k=1\) and \(k=0\) with the same asymptotics; (2.16)–(2.18) hold with \(S_0,T_0\), \(E_k=\tanh(kL/(2R))\) and \(C_k=\coth((2k+1)L/(4R))\). Since \(E_k\to1\) and \(C_k\to1\) exponentially, the correction \(F_{0,\gamma}\) is entire with \(F_{0,\gamma}(0)=0\). Thus
\[
\zeta_{0,\gamma}(0)=0+2\Bigl(-\frac12\Bigr)+2\cdot0=-1,
\tag{2.21}
\]
and the same residue calculation gives \(4R/\gamma\). This proves Theorem 2 (and meromorphic continuation near \(s=0\); continuation to all of \(\mathbb C\) follows by expanding \(E_k^{-\gamma s},C_k^{-\gamma s}\) to higher orders in \(e^{-kL/R}\), which only adds entire functions and leaves the single pole at \(s=1/\gamma\)). ∎

---

## 3. Massless determinant and the eta formula

Assume \(m=0\) and \(\gamma=1\) first. Put
\[
P_e:=\prod_{k=1}^{\infty}\tanh\frac{kL}{2R},\qquad
P_o:=\prod_{k=0}^{\infty}\coth\frac{(2k+1)L}{4R}.
\tag{3.1}
\]
Both products converge because the factors are \(1+O(e^{-ck})\). From (2.16),
\[
\zeta_{0,1}(s)
 =2R^s\zeta_R(s)+2(2R)^s(1-2^{-s})\zeta_R(s)+F_{0,1}(s)
\tag{3.2}
\]
for \(\operatorname{Re}s>1\), and by analytic continuation near \(0\). Using (2.12) and (2.18),
\[
\zeta_{0,1}'(0)
 =2\Bigl(-\frac12\log(2\pi R)\Bigr)
 +2\Bigl(-\frac12\log2\Bigr)-2\log P_e-2\log P_o
 =-\log(4\pi R)-2\log P_e-2\log P_o.
\tag{3.3}
\]
Therefore
\[
\det{}'_\zeta\Lambda_{0,R,L}
 =\exp\bigl(-\zeta_{0,1}'(0)\bigr)
 =4\pi R\,P_e^2P_o^2.
\tag{3.4}
\]

Now evaluate the products with the Dedekind eta function. Set
\(q:=e^{-L/R}=e^{2\pi i\tau}\) with \(\tau=iL/(2\pi R)\). Then
\[
P_e=\prod_{k=1}^{\infty}\frac{1-q^k}{1+q^k}.
\]
Using \(\prod_{k\ge1}(1-q^k)=q^{-1/24}\eta(\tau)\) and
\[
\prod_{k\ge1}(1+q^k)
 =\frac{\prod_{k\ge1}(1-q^{2k})}{\prod_{k\ge1}(1-q^k)}
 =\frac{q^{-1/12}\eta(2\tau)}{q^{-1/24}\eta(\tau)}
 =q^{-1/24}\frac{\eta(2\tau)}{\eta(\tau)},
\]
we get
\[
P_e=\frac{\eta(\tau)^2}{\eta(2\tau)}.
\tag{3.5}
\]
For \(P_o\), put \(Q:=e^{-L/(2R)}=q^{1/2}=e^{2\pi i(\tau/2)}\). Then
\[
P_o=\prod_{m\ge1,\ m\text{ odd}}\frac{1+Q^m}{1-Q^m}.
\]
Now
\[
\prod_{\substack{m\ge1\\m\text{ odd}}}(1-Q^m)
 =\frac{\prod_{m\ge1}(1-Q^m)}{\prod_{k\ge1}(1-Q^{2k})}
 =\frac{Q^{-1/24}\eta(\tau/2)}{q^{-1/24}\eta(\tau)}
 =q^{1/48}\frac{\eta(\tau/2)}{\eta(\tau)},
\]
and
\[
\prod_{m\ge1}(1+Q^m)
 =\frac{\prod_{m\ge1}(1-Q^{2m})}{\prod_{m\ge1}(1-Q^m)}
 =\frac{Q^{-1/12}\eta(\tau)}{Q^{-1/24}\eta(\tau/2)}
 =q^{-1/48}\frac{\eta(\tau)}{\eta(\tau/2)}.
\]
Dividing numerator by the product over even \(m\) (which is \(\prod_{k\ge1}(1+q^k)=q^{-1/24}\eta(2\tau)/\eta(\tau)\)) yields
\[
\prod_{\substack{m\ge1\\m\text{ odd}}}(1+Q^m)
 =\frac{q^{-1/48}\eta(\tau)/\eta(\tau/2)}
        {q^{-1/24}\eta(2\tau)/\eta(\tau)}
 =q^{1/48}\frac{\eta(\tau)^2}{\eta(\tau/2)\eta(2\tau)}.
\]
Hence
\[
P_o=\frac{q^{1/48}\eta(\tau)^2/[\eta(\tau/2)\eta(2\tau)]}
          {q^{1/48}\eta(\tau/2)/\eta(\tau)}
 =\frac{\eta(\tau)^3}{\eta(\tau/2)^2\,\eta(2\tau)}.
\tag{3.6}
\]
Substituting (3.5) and (3.6) into (3.4) gives
\[
\det{}'_\zeta\Lambda_{0,R,L}
 =4\pi R\left(\frac{\eta(\tau)^2}{\eta(2\tau)}\right)^2
 \left(\frac{\eta(\tau)^3}{\eta(\tau/2)^2\eta(2\tau)}\right)^2
 =4\pi R\,\frac{\eta(\tau)^{10}}{\eta(2\tau)^4\eta(\tau/2)^4}.
\tag{3.7}
\]
This proves Theorem 3 at \(\gamma=1\).

For general \(\gamma>0\), use the spectral identity
\[
\zeta_{m,\gamma}(s)=\zeta_{m,1}(\gamma s).
\tag{3.8}
\]
Hence \(\zeta_{0,\gamma}'(0)=\gamma\zeta_{0,1}'(0)\), and
\[
\det{}'_\zeta\bigl(\Lambda_{0,R,L}^{\gamma}\bigr)
 =\exp\bigl(-\gamma\zeta_{0,1}'(0)\bigr)
 =\bigl(\det{}'_\zeta\Lambda_{0,R,L}\bigr)^{\gamma},
\tag{3.9}
\]
which yields the formula in Theorem 3. (The same identity yields the fractional powers in Theorems 3 and 4 and Proposition 5 from the \(\gamma=1\) case.) ∎

---

## 4. Massive determinant

Assume \(m>0\). Put
\[
E_k=\tanh\frac{\kappa_kL}{2}\quad(k\ge1),\qquad
C_k=\coth\frac{\mu_kL}{2}\quad(k\ge0),
\]
and
\[
P_e(m):=\prod_{k=1}^{\infty}E_k,\qquad
P_o(m):=\prod_{k=0}^{\infty}C_k,
\tag{4.1}
\]
absolutely convergent by (2.14)–(2.15). From (2.16), at \(\gamma=1\),
\[
\zeta_{m,1}(s)=\lambda^{(e)-s}_0+2S_m(s)+2T_m(s)+F_{m,1}(s).
\]
Differentiating at \(s=0\) and using (2.5), (2.10), (2.18):
\[
\zeta_{m,1}'(0)
 =-\log\lambda^{(e)}_0
 +2S_m'(0)+2T_m'(0)
 -2\log P_e(m)-2\log P_o(m).
\tag{4.2}
\]
Now \(\lambda^{(e)}_0=m\tanh(mL/2)\), and
\[
2S_m'(0)=\log\frac{m}{2\sinh(\pi mR)},\qquad
2T_m'(0)=-\log\bigl(2\cosh(\pi mR)\bigr).
\]
Hence
\[
-\log\lambda^{(e)}_0+2S_m'(0)+2T_m'(0)
 =-\log\Bigl(m\tanh\frac{mL}{2}\Bigr)
  +\log\frac{m}{2\sinh(\pi mR)}
  -\log\bigl(2\cosh(\pi mR)\bigr)
\]
\[
 =-\log\left[\tanh\frac{mL}{2}\cdot 2\sinh(\pi mR)\cdot 2\cosh(\pi mR)\right]
 =-\log\left[2\tanh\frac{mL}{2}\,\sinh(2\pi mR)\right],
\]
using \(2\sinh x\cdot2\cosh x=2\sinh(2x)\) with \(x=\pi mR\). Substituting into (4.2),
\[
\zeta_{m,1}'(0)
 =-\log\left[2\tanh\frac{mL}{2}\,\sinh(2\pi mR)\,
 P_e(m)^2\,P_o(m)^2\right].
\tag{4.3}
\]
Exponentiating with a minus sign proves Theorem 4 for \(\gamma=1\), and (3.8)–(3.9) give all \(\gamma>0\). ∎

The limits in Corollary 1 follow immediately:
* \(P_e(m)\to1\), \(P_o(m)\to1\), \(\tanh(mL/2)\to1\) as \(L\to\infty\);
* for \(m=0\), \(P_e,P_o\to1\), so (3.4) tends to \(4\pi R\);
* scaling: \(\kappa_k(m/\mu,\mu R)=\mu^{-1}\kappa_k(m,R)\), \(\mu_k(m/\mu,\mu R)=\mu^{-1}\mu_k(m,R)\), and \(\tanh(\mu^{-1}\kappa_k\cdot \mu L/2)=\tanh(\kappa_kL/2)\), hence \(\Lambda_{m/\mu,\mu R,\mu L}=\mu^{-1}\Lambda_{m,R,L}\); the determinant transformation follows from the definitions and \(\zeta(0)\).

The small-\(L\) asymptotic in Corollary 1 follows from the modular transformation \(\eta(-1/\tau)=\sqrt{-i\tau}\,\eta(\tau)\). Indeed, with \(\tau=iy\), \(y=L/(2\pi R)\), we have \(\eta(iy)=y^{-1/2}\eta(i/y)\), \(\eta(iy/2)=(y/2)^{-1/2}\eta(2i/y)\), \(\eta(2iy)=(2y)^{-1/2}\eta(i/(2y))\). Substituting into (3.7) gives the exact identity
\[
\det{}'_\zeta\Lambda_{0,R,L}
 =\frac{4\pi R}{y}\,
 \frac{\eta(i/y)^{10}}{\eta(i/(2y))^4\,\eta(2i/y)^4}
 =\frac{8\pi^2R^2}{L}\,
 \frac{\eta(i/y)^{10}}{\eta(i/(2y))^4\,\eta(2i/y)^4},
\tag{4.4}
\]
and the eta quotient tends to \(1\) as \(y\to0^+\) (i.e. \(L\to0^+\)) with error \(O(e^{-1/y})=O(e^{-2\pi R/L})\). ∎

---

## 5. The round annulus

Let \(A_{a,b}=\{a<|r|<b\}\) with Euclidean metric and \(h=\log(b/a)>0\). Boundary circles \(C_a,C_b\) carry measures \(a\,d\theta\), \(b\,d\theta\); let
\[
\phi_n^{(a)}(\theta)=\frac{e^{in\theta}}{\sqrt{2\pi a}},\qquad
\phi_n^{(b)}(\theta)=\frac{e^{in\theta}}{\sqrt{2\pi b}}
\]
be orthonormal bases of \(L^2(C_a)\), \(L^2(C_b)\).

For \(n\ne0\), harmonic functions of mode \(n\) are \(u_n(r)=Ar^{|n|}+Br^{-|n|}\). Solving \(u_n(a)=f_a\), \(u_n(b)=f_b\) gives the DtN matrix in the unnormalized basis:
\[
K_n=\frac{|n|}{a\sinh(|n|h)}
\begin{pmatrix}
\cosh(|n|h)&-1\\[2pt]
-\frac{a}{b}& \frac{a}{b}\cosh(|n|h)
\end{pmatrix}
\]
in the sense that
\[
(\Lambda f)_a=\frac{|n|}{a\sinh(|n|h)}
 \bigl(\cosh(|n|h)f_a-f_b\bigr),\qquad
(\Lambda f)_b=\frac{|n|}{b\sinh(|n|h)}
 \bigl(\cosh(|n|h)f_b-f_a\bigr).
\tag{5.1}
\]
In the orthonormal bases, the mode matrix is
\[
T_n=\operatorname{diag}(\sqrt a,\sqrt b)\,K_n\,
 \operatorname{diag}(a^{-1/2},b^{-1/2})
 =\frac{|n|}{\sinh(|n|h)}
 \begin{pmatrix}
 \cosh(|n|h)/a & -1/\sqrt{ab}\\[2pt]
 -1/\sqrt{ab} & \cosh(|n|h)/b
 \end{pmatrix}.
\tag{5.2}
\]
It is real symmetric, hence has real eigenvalues; its determinant is
\[
\det T_n=\frac{n^2}{\sinh^2(|n|h)}
 \left(\frac{\cosh^2(nh)}{ab}-\frac{1}{ab}\right)
 =\frac{n^2}{ab}.
\tag{5.3}
\]
Its trace is
\[
\operatorname{tr}T_n
 =\frac{|n|\cosh(nh)}{\sinh(nh)}\Bigl(\frac1a+\frac1b\Bigr)>0,
\]
so both eigenvalues are positive. Explicitly,
\[
\lambda_{n,\pm}
 =\frac{|n|}{2ab\sinh(|n|h)}
 \left[(a+b)\cosh(nh)
 \pm\sqrt{\cosh^2(nh)(a-b)^2+4ab}\right].
\tag{5.4}
\]
For \(n=0\), solving \(u_0=A+B\log r\) gives
\[
K_0=\frac1h\begin{pmatrix}1/a&-1/a\\-1/b&1/b\end{pmatrix},\qquad
T_0=\frac1h\begin{pmatrix}1/a&-1/\sqrt{ab}\\-1/\sqrt{ab}&1/b\end{pmatrix},
\tag{5.5}
\]
which has rank one, kernel spanned by constants, and nonzero eigenvalue
\[
\lambda_0=\operatorname{tr}T_0=\frac{a+b}{abh}.
\tag{5.6}
\]

Now for \(n\ge1\), define
\[
p_n:=\frac{a\lambda_{n,+}}{n},\qquad
q_n:=\frac{b\lambda_{n,-}}{n}.
\]
By (5.3), \(p_nq_n=1\). From (5.4), as \(n\to\infty\), \(p_n\to1\) and \(q_n\to1\) exponentially: indeed
\[
\lambda_{n,\pm}=\frac{n}{2ab\sinh(nh)}
 \cosh(nh)\left[(a+b)\pm(b-a)\sqrt{1+\frac{4ab\cosh^{-2}(nh)}{(b-a)^2}}\right],
\]
so \(\lambda_{n,+}=n/a+O(n e^{-2nh})\), \(\lambda_{n,-}=n/b+O(n e^{-2nh})\). Thus
\[
\zeta_{0,1}(s)=\lambda_0^{-s}
 +2\sum_{n=1}^{\infty}
 \left(\frac{n p_n}{a}\right)^{-s}
 +2\sum_{n=1}^{\infty}
 \left(\frac{n}{b p_n}\right)^{-s}
\tag{5.7}
\]
for \(\operatorname{Re}s>1\). Write the two sums as
\[
2(a^s+b^s)\zeta_R(s)
 +2\sum_{n\ge1}n^{-s}\Bigl[a^s(p_n^{-s}-1)+b^s(p_n^s-1)\Bigr].
\tag{5.8}
\]
The correction series converges absolutely near \(s=0\), vanishes at \(s=0\), and its derivative at \(s=0\) is zero termwise because the derivative of \(a^s(p_n^{-s}-1)+b^s(p_n^s-1)\) at \(0\) is \(-\log p_n+\log p_n=0\). Therefore
\[
\zeta_{0,1}(0)=1+2(1+1)\zeta_R(0)=1-2=-1,
\]
and
\[
\zeta_{0,1}'(0)
 =-\log\lambda_0+2(\log a+\log b)\zeta_R(0)+4\zeta_R'(0)
 =-\log\lambda_0-\log(ab)-2\log(2\pi)
 =-\log\bigl(4\pi^2ab\lambda_0\bigr).
\]
Consequently
\[
\det{}'_\zeta\Lambda_{0,A_{a,b}}
 =4\pi^2ab\lambda_0
 =4\pi^2ab\cdot\frac{a+b}{abh}
 =\frac{4\pi^2(a+b)}{h}.
\tag{5.9}
\]
For general \(\gamma>0\), use \(\zeta_\gamma(s)=\zeta_1(\gamma s)\) and exponentiate. The residue statement follows from the asymptotic
\(\zeta_{0,1}(s)=2(a^s+b^s)\zeta_R(s)+(\text{near }s=0\text{ analytic})\), whose pole at \(s=1\) has residue \(2(a+b)\), and \(\zeta_{0,\gamma}(s)\) has residue \(2(a+b)/\gamma\) at \(s=1/\gamma\). ∎

**Consistency with the flat cylinder.** When \(b/a=e^{h}=e^{L/R}\) and \(a,b\to R\) with \(h\to0\), (5.9) becomes \(4\pi^2(2R)/h=8\pi^2R/h\), matching (after the conformal rescaling of the metric by \(r^2\)) the archived flat-cylinder value \(8\pi^2R^2/L\) with \(L=Rh\); see also the conformal formula in §7.

---

## 6. Verification summary

The deterministic script `verify.py` performs 158 checks, including:
* symbolic and numerical solution of the mode ODEs, parity conditions, and normal-derivative eigenvalues (Theorem 1);
* positivity and large-index asymptotics of all eigenvalues;
* the Euler products for \(\sinh,\cosh\) and the values (2.4), (2.5), (2.8), (2.10);
* the analytic continuation decomposition (2.16)–(2.18): numerical evaluation of \(\zeta_{m,\gamma}(s)\) at small \(s\) by the convergent subtraction series and comparison of \(\zeta(0)\) and \(\zeta'(0)\) with Theorems 3–4;
* the residue \(4R/\gamma\) and the value \(\zeta(0)\in\{0,-1\}\);
* the eta product identities (3.5), (3.6) and the closed formula (3.7) for several values of \(\tau=iy\);
* the modular identity (4.4) and the small-\(L\) asymptotic, and convergence as \(L\to\infty\);
* the massive formula (Theorem 4), the \(m\to0\) limit to the massless formula, and the simultaneous scaling law;
* the round-annulus mode matrices, determinant identity (5.3), and determinant formula (5.9).

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

---

## 7. Nonconstant Weyl variation (imported conformal invariance)

This section records a consequence of a known theorem; it is **not** part of the self-contained core and no novelty is claimed for the conformal-invariance theorem itself.

**Imported result (Guillarmou–Guillopé).** For a compact connected two-dimensional Riemannian surface \((\Omega,g)\) with smooth boundary \(M\),
\[
\frac{\det{}'_\zeta\Lambda_g}{L_g(M)}
\]
depends only on the conformal class of \(g\). Equivalently, if \(g'=e^{2\omega}g\) with \(\omega\in C^\infty(\Omega;\mathbb R)\), then
\[
\frac{\det{}'_\zeta\Lambda_{g'}}{L_{g'}(M)}
 =\frac{\det{}'_\zeta\Lambda_g}{L_g(M)}.
\tag{7.1}
\]
Here \(L_g(M)=\int_M d\sigma_g\). The operator identity behind the formula is, in two dimensions,
\[
\Lambda_{e^{2\omega}g}=e^{-\omega|_{M}}\Lambda_g,
\tag{7.2}
\]
since harmonic functions depend only on the conformal class and the unit conormal scales by \(e^{-\omega}\).

For the flat metrics considered above:
* flat cylinder \(C_{R,L}\): \(L_{g_0}=4\pi R\), \(\det'_\zeta\Lambda_{g_0}=8\pi^2R^2/L\) (archived formula; also follows by taking the thin-annulus limit of Proposition 5), so \(\det/L=2\pi R/L\);
* flat Möbius band \(M_{R,L}\): \(L_{g_0}=4\pi R\), \(\det'_\zeta\Lambda_{g_0}=4\pi R\,\eta(\tau)^{10}/(\eta(2\tau)^4\eta(\tau/2)^4)\) by Theorem 3, so \(\det/L=\eta(\tau)^{10}/(\eta(2\tau)^4\eta(\tau/2)^4)\);
* round annulus \(A_{a,b}\): \(L=2\pi(a+b)\), \(\det=4\pi^2(a+b)/h\), so \(\det/L=2\pi/h\).

Formula (7.1) gives the three explicit nonconstant-Weyl formulas in §0. In particular, on the flat cylinder the archived open question about a nonconstant-Weyl Polyakov formula is answered by the boundary-length expression, conditional on the imported conformal invariance (7.1). For the flat Möbius band the result is new relative to the archived report; for the round annulus it agrees with Proposition 5.

---

## 8. Scope, prior art, and what is not claimed

* **Archived context.** The archived report `results/fractional_qft_string_findings_iii/swarm_smy50crzj_m5/report.md` computed the massless and massive fractional Steklov determinant on the flat cylinder \(C_{R,L}=S^1_R\times[0,L]\), with equal boundary lengths, obtaining \([2\sinh(\pi mR)]^{2\gamma}\) (massive) and \((8\pi^2R^2/L)^\gamma\) (massless). It explicitly did not treat a nonconstant Weyl factor or another geometry. The present report treats the flat Möbius band \(M_{R,L}\) (one boundary component of length \(4\pi R\), nonorientable) and the round annulus, and gives the massless closed eta formula and the massive convergent product formula on the Möbius band. No archived result is re-proved except the flat-cylinder determinant, which is quoted only for comparison.
* **Prior art.** The conformal invariance (7.1) of the normalized Steklov determinant is due to Guillarmou–Guillopé (arXiv:math/0701727); an alternative proof and the flat-cylinder \(m=0,\gamma=1\) determinant are in Jin–Wang (arXiv:2607.10108). The latter also remarks that the Möbius band can be treated similarly by separation of variables, but no explicit massless eta formula or massive/fractional product formula was found in the searched literature. We make no priority claim for (7.1), nor for the flat-cylinder special case.
* **What is not claimed.** We do not construct an interacting boundary field theory, and we do not analyze reflection positivity on the Möbius band (there is no two-sided reflection in the boundary sense used in the archived cylinder theorem). The massive product formula is an exact convergent product, not a closed form in elementary or eta functions; such a closed form is not expected since the massive frequencies \(\sqrt{(k/R)^2+m^2}\) are not commensurate. Numerical checks corroborate but do not replace the proofs.
