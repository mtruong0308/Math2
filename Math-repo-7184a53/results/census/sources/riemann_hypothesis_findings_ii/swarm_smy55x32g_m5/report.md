# Exact inverse-Mellin branch-cut expansion of the fractional Riesz prime-counting mean near zeta zeros

**Member:** `m5` (swarm `smy55x32g`)  
**Direction:** `d12`, P6 inverse-Mellin edge (Part VI of the RH findings volume).  
**Status:** self-contained theorem on the local branch-point contribution of `J_alpha`. RH is never used and never proved.

---

## Abstract

Let
\[
J_\alpha(x)=\sum_{p^k\le x}\frac1k\left(1-\frac{p^k}{x}\right)^\alpha ,
\qquad \alpha>0,
\]
be the fractional Riesz mean of the Riemann prime-counting function. Its Mellin transform, established in the archived Part VI report, is
\[
\int_1^\infty J_\alpha(x)x^{-s-1}\,dx
   =B(s,\alpha+1)\log\zeta(s),\qquad \Re s>1,
\tag{0.1}
\]
where \(B(s,\alpha+1)=\Gamma(s)\Gamma(\alpha+1)/\Gamma(s+\alpha+1)\). The archived report left open the detailed inverse-Mellin behaviour beyond the leading singularity at \(s=1\), because \(\log\zeta\) has logarithmic branch points at the zeros of \(\zeta\). We settle the _local_ branch-point problem exactly.

For every point \(s_0\) with \(\Re s_0>0\) at which
\[
\log\zeta(s)=c_0\log(s-s_0)+h_{s_0}(s),\qquad h_{s_0}\ \text{holomorphic near }s_0,
\tag{0.2}
\]
we give an exact, absolutely convergent Laplace-integral representation of the branch-cut contribution to the inverse Mellin transform, and an all-order asymptotic expansion in inverse powers of \(\log x\). The two instances are:
- \(s_0=\rho\), a nontrivial zero of \(\zeta\) of multiplicity \(m_\rho\), with \(c_0=m_\rho\);
- \(s_0=1\), where \(\log\zeta(s)=-\log(s-1)+O(s-1)\), i.e. \(c_0=-1\).

For a zero \(\rho=\beta+i\gamma\) of multiplicity \(m=m_\rho\),
\[
\mathcal B_{\rho,\alpha}(x;m)
= -m\,\frac{B(\rho,\alpha+1)}{\log x}\,x^\rho
  +m\,\frac{B(\rho,\alpha+1)\bigl(\psi(\rho)-\psi(\rho+\alpha+1)\bigr)}{(\log x)^2}\,x^\rho
  +O_{\alpha,\rho}\!\left(\frac{x^\beta}{(\log x)^3}\right),
\tag{0.3}
\]
and more generally, for every \(N\ge1\),
\[
\mathcal B_{\rho,\alpha}(x;m)
= m\,x^\rho\sum_{j=0}^{N-1}(-1)^{j+1}
   \frac{\partial_s^j B(\rho,\alpha+1)}{(\log x)^{j+1}}
   +R_{\rho,N}(x),
\tag{0.4}
\]
with an explicit remainder integral and the bound
\[
|R_{\rho,N}(x)|\le
 \frac{m\,N\,M_{\rho,N}}{(\cos\theta)^{N+1}}\,
 \frac{x^\beta}{(\log x)^{N+1}},
\tag{0.5}
\]
where \(M_{\rho,N}=M_N(\rho,\theta_\rho)\) is the finite supremum in (3.3) below and \(\theta_\rho=-\operatorname{sgn}(\gamma)\pi/4\). Equation (0.3) shows explicitly that a zero does **not** contribute a monomial \(C x^\rho\); it contributes \(x^\rho\) times an asymptotic series in \(1/\log x\), with sign \(-\,m B(\rho,\alpha+1)\) in the leading term and with the oscillation \(x^{i\gamma}=e^{i\gamma\log x}\).

At \(s_0=1\),
\[
\mathcal B_{1,\alpha}(x)
= x\left[
 \frac{1}{(\alpha+1)\log x}
 -\frac{\psi(1)-\psi(\alpha+2)}{(\alpha+1)(\log x)^2}
 +\cdots\right],
\tag{0.6}
\]
and for every \(N\ge1\),
\[
\mathcal B_{1,\alpha}(x)
=x\sum_{j=0}^{N-1}(-1)^j
  \frac{\partial_s^j B(1,\alpha+1)}{(\log x)^{j+1}}
  +O_{\alpha,N}\!\left(\frac{x}{(\log x)^{N+1}}\right).
\tag{0.7}
\]
Thus the singularity at \(s=1\) of \(B(s,\alpha+1)\log\zeta(s)\) is a logarithmic branch point whose inverse Mellin is a full logarithmic-integral type expansion, not a pole term \(x/(\alpha+1)\). The classical calibration \(\alpha=0\) recovers the familiar main term \(\operatorname{Li}(x)\) (up to the explicit branch constant \(i\pi\) under our canonical cut) and the classical zero term \(-\operatorname{Li}(x^\rho)\) at leading logarithmic order.

The local branch coefficients also identify exactly what data a zero carries: the multiplicity \(m_\rho\) is the coefficient \(c_0\), the real part \(\beta\) gives the exponential size \(x^\beta\), and the imaginary part \(\gamma\) gives the oscillatory factor \(e^{i\gamma\log x}\). The result settles the local branch-cut form of open point 4 of the archived Part VI report; the summation of all zero branch contributions into a single global formula for \(J_\alpha\) is not proved here and is stated explicitly as a limitation.

---

## 1. Definitions and an input identity

We use the notation of the archived report `.ultramath/smy3fiw8o/m8/report.md`, Section 7. For \(\alpha>0\) and \(x\ge1\),
\[
J_\alpha(x)=\sum_{p^k\le x}\frac1k\left(1-\frac{p^k}{x}\right)^\alpha .
\tag{1.1}
\]
For \(s\in\mathbb C\) with \(\Re s>0\) and \(\alpha>0\), the Beta function is
\[
B(s,\alpha+1)=\int_0^1 u^{s-1}(1-u)^\alpha\,du
=\frac{\Gamma(s)\Gamma(\alpha+1)}{\Gamma(s+\alpha+1)}.
\tag{1.2}
\]
It is holomorphic on \(\Re s>0\), with meromorphic continuation whose poles are simple and located at \(s=0,-1,-2,\dots\). For every \(j\ge0\) and \(\Re s>0\), differentiation under the integral gives
\[
\partial_s^j B(s,\alpha+1)
 =\int_0^1 u^{s-1}(1-u)^\alpha(\log u)^j\,du,
\tag{1.3}
\]
and in particular
\[
\partial_s B(s,\alpha+1)
 =B(s,\alpha+1)\bigl(\psi(s)-\psi(s+\alpha+1)\bigr),
\tag{1.4}
\]
where \(\psi=\Gamma'/\Gamma\) is the digamma function.

The Mellin identity (0.1) is proved in the archived Part VI report, Lemma 5.1. For completeness, it follows by inserting (1.1), interchanging for \(\Re s>1\), and using
\[
\int_{p^k}^{\infty}\left(1-\frac{p^k}{x}\right)^\alpha x^{-s-1}dx
 =(p^k)^{-s}B(s,\alpha+1),
\qquad
\sum_{p,k\ge1}\frac1k p^{-ks}=\log\zeta(s).
\tag{1.5}
\]
Only (1.1), (1.2), and (0.1) are taken from the archive; all results in Sections 2--4 are proved here.

---

## 2. The ray-cut inversion lemma

For \(s_0\in\mathbb C\) with \(\Re s_0>0\) and \(\theta\in(-\pi/2,\pi/2)\), write
\[
\Gamma(s_0,\theta):=\{\,s_0-e^{i\theta}u:\ u\ge0\,\}.
\tag{2.1}
\]
We choose \(\theta\) so that \(\Gamma(s_0,\theta)\) contains no pole of \(B(\cdot,\alpha+1)\). The relevant canonical choice is
\[
\theta=\theta(s_0):=
\begin{cases}
-\pi/4,&\Im s_0>0,\\
+\pi/4,&\Im s_0\le0.
\end{cases}
\tag{2.2}
\]
Thus \(\theta=+\pi/4\) at \(s_0=1\) and at lower-half-plane zeros.

On \(\mathbb C\setminus\Gamma(s_0,\theta)\) there is a single-valued branch of \(\log(s-s_0)\) which is real and positive for \(s>s_0\) along directions asymptotic to the positive real axis; it is obtained by continuing the principal logarithm across the ray. Denote it by \(\log_\theta(s-s_0)\).

**Lemma 2.1 (ray-cut branch contribution).**  
Let \(\alpha\ge0\), \(\Re s_0>0\), and let \(\theta\in(-\pi/2,\pi/2)\) be such that \(\Gamma(s_0,\theta)\) avoids the poles \(0,-1,-2,\dots\) of \(B(\cdot,\alpha+1)\). For \(x>1\) put \(t=\log x>0\). Then the branch-cut part of the inverse Mellin transform of \(B(s,\alpha+1)\log_\theta(s-s_0)\) is
\[
\mathcal B_{\alpha}(s_0,\theta;c;x)
 :=-c\,e^{i\theta}x^{s_0}
   \int_0^\infty B(s_0-e^{i\theta}u,\alpha+1)
      e^{-e^{i\theta}u\,t}\,du ,
\tag{2.3}
\]
where \(c\in\mathbb C\) is the coefficient multiplying the logarithm, i.e. the branch contribution of \(c\,B(s,\alpha+1)\log(s-s_0)\) is (2.3). The integral converges absolutely. For \(\theta_1,\theta_2\) in the same connected component of admissible directions (i.e. both \(>0\), or both \(<0\)), the value (2.3) is independent of \(\theta\). In particular (2.2) gives a well-defined canonical value.

**Proof.**  
For the canonical choices (2.2), the ray stays in the open half-plane \(\Im s>0\) when \(\Im s_0>0\), and in the open half-plane \(\Im s<0\) when \(\Im s_0<0\); when \(s_0=1\) and \(\theta=\pi/4\), it lies in \(\Im s<0\) for all \(u>0\). Hence it avoids all poles of \(B\), which lie on \(\mathbb R_{\le0}\). Also \(e^{i\theta}\) has positive real part \(\cos\theta>0\), and
\[
\bigl|e^{-e^{i\theta}u t}\bigr|=e^{-u t\cos\theta},
\tag{2.4}
\]
which is integrable at infinity against \(B\). Stirling's formula gives, for \(s\to\infty\) away from \(\mathbb R_{\le0}\),
\[
B(s,\alpha+1)=\Gamma(\alpha+1)s^{-\alpha-1}\bigl(1+O(|s|^{-1})\bigr),
\tag{2.5}
\]
so the integral in (2.3) converges absolutely for all \(\alpha\ge0\).

To see the contour interpretation, first suppose \(\alpha>0\) and set \(F(s)=B(s,\alpha+1)\log_\theta(s-s_0)\). The function \(F(s)x^s\) has no singularity in \(\mathbb C\setminus(\Gamma(s_0,\theta)\cup\mathbb Z_{\le0})\). Take a rectangle with right side \(\Re s=c_0>\Re s_0\), top and bottom \(\Im s=\pm M\), and left side \(\Re s=-R\); remove small disks around the finitely many poles \(-n\in[-R,0]\) of \(B\), and let the contour wrap around the slit \(\Gamma(s_0,\theta)\).

Because \(|B(s,\alpha+1)|=O(|s|^{-\alpha-1})\) and \(|\log_\theta(s-s_0)|=O(\log|s|)\), the horizontal segments tend to zero if \(M\to\infty\) first, and the vertical segment at \(\Re s=-R\) tends to zero as \(R\to\infty\) (for fixed \(M\), \(x^{-R}\) decays and \(B\) is bounded in the imaginary direction). In the limit, the Bromwich integral equals the sum of the residues at the poles of \(B\) (which are analytic in \(s_0\), since \(-n\ne s_0\) for \(\Re s_0>0\)) minus the contribution of the two sides of the slit.

We compute the slit contribution. Along the ray \(s=s_0-e^{i\theta}u\), \(u\ge0\), let \(F_+\) and \(F_-\) denote the boundary values of \(F(s)x^s\) on the two sides of the slit, chosen so that \(F_+-F_-=2\pi i\,B(s,\alpha+1)x^s\) (the jump of the logarithm is \(2\pi i\)). With the counterclockwise orientation of the boundary of the slit rectangle described above, the upper side is traversed from the left boundary toward \(s_0\) (so \(u\) runs from \(\infty\) to \(0\)) and the lower side from \(s_0\) toward the left boundary (so \(u\) runs from \(0\) to \(\infty\)). Since \(ds=-e^{i\theta}du\), the two side integrals add to
\[
e^{i\theta}\int_0^\infty (F_+-F_-)\,du
=2\pi i\,e^{i\theta}x^{s_0}
 \int_0^\infty B(s_0-e^{i\theta}u,\alpha+1)e^{-e^{i\theta}u t}\,du.
\]
Dividing by \(2\pi i\) and subtracting this from the residue sum gives the branch contribution
\[
-c\,e^{i\theta}x^{s_0}
 \int_0^\infty B(s_0-e^{i\theta}u,\alpha+1)e^{-e^{i\theta}ut}\,du,
\]
which is (2.3). As a check of the sign, taking \(B\equiv1\), \(c=1\), \(\theta=0\) reduces (2.3) to \(-x^{s_0}\int_0^\infty e^{-ut}du=-x^{s_0}/t\), in agreement with the inverse Laplace identity
\[
\frac{1}{2\pi i}\int_{\kappa-i\infty}^{\kappa+i\infty}
 \log(s-s_0)e^{st}\,ds=-\frac{e^{s_0t}}{t}
 \qquad(\kappa>\Re s_0,\ t>0).
\tag{2.6}
\]
(Equivalently, (2.6) itself follows from the same keyhole computation with \(B\equiv1\).)

If \(\theta_1,\theta_2\) are both positive or both negative, rotating the cut from \(\theta_1\) to \(\theta_2\) sweeps a sector that remains in the same open half-plane relative to \(s_0\) and therefore contains no poles of \(B\); Cauchy's theorem gives equality of the two cut integrals. \(\square\)

**Remark 2.2 (relation to the full inverse Mellin transform).**  
For the actual function \(B(s,\alpha+1)\log\zeta(s)\), the local decomposition (0.2) gives
\[
B(s,\alpha+1)\log\zeta(s)
=c_0 B(s,\alpha+1)\log(s-s_0)
  +B(s,\alpha+1)h_{s_0}(s).
\]
The second term is holomorphic at \(s_0\) and has no branch point there. Lemma 2.1 therefore identifies exactly the local branch contribution associated with \(s_0\). We do not claim that the sum of these local contributions over all zeros equals \(J_\alpha\) without an additional global contour theorem; see Section 5.

---

## 3. All-order logarithmic asymptotic expansion

We now expand the convergent integral (2.3) as \(x\to\infty\), i.e. \(t=\log x\to+\infty\).

**Theorem 3.1 (exact branch-point asymptotic).**  
Let \(\alpha>0\), \(\Re s_0>0\), and let \(\theta\in(0,\pi/2)\) if \(\Im s_0\le0\), or \(\theta\in(-\pi/2,0)\) if \(\Im s_0>0\), with \(\Gamma(s_0,\theta)\) avoiding the poles of \(B(\cdot,\alpha+1)\). For \(c\in\mathbb C\), every integer \(N\ge1\), and \(x>1\), with \(t=\log x\),
\[
\mathcal B_\alpha(s_0,\theta;c;x)
 =c\,x^{s_0}\sum_{j=0}^{N-1}(-1)^{j+1}
   \frac{\partial_s^j B(s_0,\alpha+1)}{t^{\,j+1}}
   +R_N(x),
\tag{3.1}
\]
where
\[
R_N(x)=
 -\frac{c\,e^{i\theta}x^{s_0}(-e^{i\theta})^N}{(N-1)!}
 \int_0^\infty u^N e^{-e^{i\theta}ut}
 \left(\int_0^1(1-r)^{N-1}
   \partial_s^N B(s_0-r e^{i\theta}u,\alpha+1)\,dr\right)du .
\tag{3.2}
\]
Moreover, if
\[
M_N(s_0,\theta):=
 \sup_{\substack{u\ge0\\0\le r\le1}}
 \left|\partial_s^N B(s_0-r e^{i\theta}u,\alpha+1)\right|,
\tag{3.3}
\]
then \(M_N(s_0,\theta)<\infty\) and
\[
|R_N(x)|\le
 \frac{|c|\,N\,M_N(s_0,\theta)}{(\cos\theta)^{N+1}}\,
 \frac{x^{\Re s_0}}{(\log x)^{N+1}} .
\tag{3.4}
\]
In particular the series \(\sum_{j\ge0}(-1)^{j+1}\partial_s^j B(s_0,\alpha+1)t^{-j-1}\) is an asymptotic expansion for \(\mathcal B_\alpha/(c x^{s_0})\) as \(t\to\infty\). The series need not converge; already in the case \(\alpha=0\), \(s_0=1\), it is \(\sum_{j\ge0}j!/t^{j+1}\), the classical divergent asymptotic series of the logarithmic integral.

**Proof.**  
By the Taylor formula with integral remainder,
\[
B(s_0-e^{i\theta}u,\alpha+1)
 =\sum_{j=0}^{N-1}\frac{\partial_s^jB(s_0,\alpha+1)}{j!}
   (-e^{i\theta}u)^j
 +\frac{(-e^{i\theta}u)^N}{(N-1)!}
   \int_0^1(1-r)^{N-1}
   \partial_s^N B(s_0-r e^{i\theta}u,\alpha+1)\,dr .
\tag{3.5}
\]
Insert (3.5) into (2.3). For \(t>0\) and \(|\theta|<\pi/2\),
\[
\int_0^\infty u^j e^{-e^{i\theta}ut}\,du
 =\frac{j!}{(e^{i\theta}t)^{j+1}}.
\tag{3.6}
\]
The contribution of the \(j\)-th Taylor term is therefore
\[
-c\,e^{i\theta}x^{s_0}\frac{\partial_s^jB(s_0)}{j!}
   (-e^{i\theta})^j\frac{j!}{(e^{i\theta}t)^{j+1}}
 =c\,x^{s_0}(-1)^{j+1}\frac{\partial_s^jB(s_0)}{t^{j+1}},
\]
which gives the sum in (3.1). The remaining terms give (3.2).

For the bound, use \(|x^{s_0}|=x^{\Re s_0}\), \(|e^{i\theta}|=1\), and \(|e^{-e^{i\theta}ut}|=e^{-ut\cos\theta}\). Then
\[
|R_N(x)|\le
 \frac{|c|x^{\Re s_0}}{(N-1)!}
 \int_0^\infty u^N e^{-ut\cos\theta}M_N(s_0,\theta)\,du
 =\frac{|c|N M_N(s_0,\theta)}{(\cos\theta)^{N+1}}
 \frac{x^{\Re s_0}}{t^{N+1}},
\]
using \(\int_0^\infty u^Ne^{-au}du=N!/a^{N+1}\). This proves (3.4).

It remains to check \(M_N<\infty\). For the canonical choices (2.2):
- if \(\Im s_0>0\) and \(\theta=-\pi/4\), then for \(r\ge0,u\ge0\),
  \(\Im(s_0-r e^{i\theta}u)=\Im s_0+r u/\sqrt2>0\), so the whole cone stays in the upper half-plane and avoids all poles of \(B\);
- if \(\Im s_0<0\) and \(\theta=+\pi/4\), the cone stays in \(\Im s<0\);
- if \(s_0=1\) and \(\theta=+\pi/4\), then for \(r>0,u>0\), \(\Im(1-r e^{i\theta}u)=-ru/\sqrt2<0\), and at \(r=0\) the point is \(1\), where \(B\) is holomorphic; again the closed cone avoids the nonpositive integers.

On the remaining compact part of the cone, \(B^{(N)}\) is continuous; as \(|s|\to\infty\) in a sector bounded away from the negative real axis, Stirling's formula yields
\[
\partial_s^N B(s,\alpha+1)=O(|s|^{-\alpha-1-N}),
\]
so the supremum is finite. \(\square\)

**Remark 3.2 (optimal truncation and scales).**  
Because the coefficients \(\partial_s^jB(s_0,\alpha+1)\) are given by the convergent moment integrals (1.3), they grow at most factorially in \(j\). They may — and for \(\alpha=0\) do — grow faster than \(t^j\), so the expansion (3.1) is asymptotic rather than convergent. For each fixed \(N\), (3.4) is an honest \(O_{N}\)-statement. The size of the \(j=0\) term is
\[
|c|\,x^{\Re s_0}\,\frac{|B(s_0,\alpha+1)|}{\log x},
\]
with the factor \(1/\log x\) reflecting the logarithmic branch point; at \(s_0=1\) and \(s_0=\rho\) this is respectively \(x/((\alpha+1)\log x)\) and \(|B(\rho,\alpha+1)|x^\beta/\log x\) (up to the coefficient \(c=-1\) or \(m_\rho\)).

---

## 4. Application to zeta zeros, \(s=1\), and recoverability

### 4.1 Nontrivial zeros

Let \(\rho=\beta+i\gamma\) (\(\gamma\ne0\), \(0<\beta<1\)) be a nontrivial zero of \(\zeta\) of multiplicity \(m_\rho\ge1\). Near \(\rho\),
\[
\zeta(s)=(s-\rho)^{m_\rho}g_\rho(s),\qquad g_\rho(\rho)\ne0,
\]
so
\[
\log\zeta(s)=m_\rho\log(s-\rho)+h_\rho(s),
\tag{4.1}
\]
with \(h_\rho\) holomorphic in a neighborhood of \(\rho\). Lemma 2.1 applies with \(s_0=\rho\), \(c=m_\rho\). The exact branch contribution is
\[
\mathcal B_{\rho,\alpha}(x)
 :=-m_\rho e^{i\theta_\rho}x^\rho
 \int_0^\infty B(\rho-e^{i\theta_\rho}u,\alpha+1)
 e^{-e^{i\theta_\rho}u\log x}\,du,
 \qquad
 \theta_\rho=
 \begin{cases}-\pi/4,&\gamma>0,\\ +\pi/4,&\gamma<0.\end{cases}
\tag{4.2}
\]
By Theorem 3.1, for every \(N\ge1\),
\[
\mathcal B_{\rho,\alpha}(x)
 =m_\rho x^\rho\sum_{j=0}^{N-1}(-1)^{j+1}
   \frac{\partial_s^j B(\rho,\alpha+1)}{(\log x)^{j+1}}
   +R_{\rho,N}(x),
\tag{4.3}
\]
with
\[
|R_{\rho,N}(x)|\le
 \frac{m_\rho N M_N(\rho,\theta_\rho)}{(\cos\theta_\rho)^{N+1}}
 \frac{x^\beta}{(\log x)^{N+1}}.
\tag{4.4}
\]
In the first three terms,
\[
\begin{aligned}
\mathcal B_{\rho,\alpha}(x)
={}&-m_\rho\,\frac{B(\rho,\alpha+1)}{\log x}\,x^\rho\\
&+m_\rho\,\frac{B(\rho,\alpha+1)\bigl(\psi(\rho)-\psi(\rho+\alpha+1)\bigr)}
 {(\log x)^2}\,x^\rho\\
&-m_\rho\,\frac{B(\rho,\alpha+1)
 \left[\bigl(\psi(\rho)-\psi(\rho+\alpha+1)\bigr)^2
 +\psi_1(\rho)-\psi_1(\rho+\alpha+1)\right]}
 {(\log x)^3}\,x^\rho
 +O_{\alpha,\rho}\!\left(\frac{x^\beta}{(\log x)^4}\right),
\end{aligned}
\tag{4.5}
\]
where \(\psi_1=\psi'\) is the trigamma function. This is obtained by substituting (1.4) and its derivative into (4.3). Formula (4.5) is a signed, oscillatory expansion: writing \(x^\rho=x^\beta e^{i\gamma\log x}\),
\[
\mathcal B_{\rho,\alpha}(x)
 =-m_\rho x^\beta\frac{B(\rho,\alpha+1)e^{i\gamma\log x}}{\log x}
 \left(1-\frac{\psi(\rho)-\psi(\rho+\alpha+1)}{\log x}
 +\frac{[(\psi(\rho)-\psi(\rho+\alpha+1))^2+\psi_1(\rho)-\psi_1(\rho+\alpha+1)]}{(\log x)^2}
 -\cdots\right).
\tag{4.6}
\]
For a conjugate pair \(\rho,\bar\rho\) (with equal multiplicities), the canonical choices (2.2) give \(\mathcal B_{\bar\rho,\alpha}=\overline{\mathcal B_{\rho,\alpha}}\), since \(x>0\), \(\alpha\in\mathbb R\), and \(B(\bar s,\alpha+1)=\overline{B(s,\alpha+1)}\). Hence the pair contribution is
\[
\mathcal B_{\rho,\alpha}(x)+\mathcal B_{\bar\rho,\alpha}(x)
 =2\Re\mathcal B_{\rho,\alpha}(x),
\tag{4.7}
\]
an explicit real oscillation in \(\gamma\log x\).

### 4.2 The branch point at \(s=1\)

At \(s=1\),
\[
\zeta(s)=\frac1{s-1}+\gamma_1+O(s-1)
 =\frac1{s-1}\bigl(1+\gamma_1(s-1)+O((s-1)^2)\bigr),
\]
so
\[
\log\zeta(s)=-\log(s-1)+h_1(s),
\tag{4.8}
\]
where \(h_1\) is holomorphic near \(1\). Lemma 2.1 gives, with \(c=-1\) and \(\theta=+\pi/4\),
\[
\mathcal B_{1,\alpha}(x)
 =e^{i\pi/4}x
 \int_0^\infty B(1-e^{i\pi/4}u,\alpha+1)
 e^{-e^{i\pi/4}u\log x}\,du .
\tag{4.9}
\]
By Theorem 3.1, for every \(N\ge1\),
\[
\mathcal B_{1,\alpha}(x)
 =x\sum_{j=0}^{N-1}(-1)^j
 \frac{\partial_s^j B(1,\alpha+1)}{(\log x)^{j+1}}
 +R_{1,N}(x),
\tag{4.10}
\]
with
\[
|R_{1,N}(x)|\le
 \frac{N M_N(1,\pi/4)}{(\cos(\pi/4))^{N+1}}
 \frac{x}{(\log x)^{N+1}}.
\tag{4.11}
\]
The first two terms are
\[
\mathcal B_{1,\alpha}(x)
 =\frac{x}{(\alpha+1)\log x}
  -\frac{\psi(1)-\psi(\alpha+2)}{(\alpha+1)}
   \frac{x}{(\log x)^2}
  +O_\alpha\!\left(\frac{x}{(\log x)^3}\right),
\tag{4.12}
\]
because \(B(1,\alpha+1)=1/(\alpha+1)\) and
\(\partial_sB(1,\alpha+1)=B(1,\alpha+1)(\psi(1)-\psi(\alpha+2))\).
Thus the \(s=1\) branch yields the logarithmic-integral main term and an infinite expansion in \(1/\log x\). In particular, there is no single pole contribution of the form \(Cx\); this is the precise fractional-prime-counting analogue of the statement in Proposition 7.3 of the archived report that \(\log\zeta\) has a logarithmic branch point at \(s=1\).

### 4.3 Classical calibration at \(\alpha=0\)

The formulas extend to \(\alpha=0\) by continuity: \(B(s,1)=1/s\), and (2.3) remains absolutely convergent along the canonical rays.

**(a) Main term at \(s=1\).**  
For \(\alpha=0\), \(s_0=1\), \(c=-1\), \(\theta=\pi/4\), (4.9) becomes
\[
\mathcal B_{1,0}(x)
 =e^{i\pi/4}x\int_0^\infty \frac{e^{-e^{i\pi/4}u\log x}}{1-e^{i\pi/4}u}\,du.
\tag{4.13}
\]
Rotating the \(u\)-ray to the positive real \(u\)-axis (the pole \(u=e^{-i\pi/4}\) is not in the swept sector), then setting \(v=e^{i\pi/4}u\) and deforming the resulting ray in the \(v\)-plane to the positive real axis with the standard indentation at the simple pole \(v=1\) (which contributes the half-residue \(i\pi\)), gives
\[
\mathcal B_{1,0}(x)=\operatorname{Li}(x)+i\pi ,
\tag{4.14}
\]
where \(\operatorname{Li}(x)=\operatorname{PV}\int_0^x du/\log u\). The additive \(i\pi\) is the explicit branch constant of the chosen cut \(\theta=\pi/4\). The asymptotic series (4.10) becomes
\[
\mathcal B_{1,0}(x)\sim x\sum_{j=0}^\infty\frac{j!}{(\log x)^{j+1}},
\tag{4.15}
\]
which is the classical asymptotic expansion of \(\operatorname{Li}(x)\). This verifies that our general sign and coefficient conventions match the classical explicit formula at the calibration value \(\alpha=0\).

**(b) Zero terms.**  
For \(\alpha=0\), \(B(s,1)=1/s\) and \(\partial_s^jB(s,1)=(-1)^jj!s^{-j-1}\). Hence (4.3) becomes
\[
\mathcal B_{\rho,0}(x)
 =-m_\rho x^\rho\sum_{j=0}^{N-1}
   \frac{j!}{\bigl(\rho\log x\bigr)^{j+1}}
   +R_{\rho,N}(x).
\tag{4.16}
\]
The leading term is \(-m_\rho x^\rho/(\rho\log x)\), which is precisely the leading asymptotic of the classical zero term \(-m_\rho\operatorname{Li}(x^\rho)\) in Riemann's explicit formula. Thus the branch expansion is the natural fractional-prime-counting analogue of the logarithmic-integral zero terms; the full exact branch integral (4.2) differs from \(-\operatorname{Li}(x^\rho)\) at most by the branch constant fixed in (4.14).

### 4.4 What zero data are carried by the branch expansion

Equations (4.1)--(4.6) answer the recoverability question at the local level.

1. **Multiplicity.** The coefficient \(c_0=m_\rho\) is exactly the order of the zero; equivalently, it is the residue of \(\zeta'/\zeta\) at \(\rho\) and the monodromy jump of \(\log\zeta\) around \(\rho\) divided by \(2\pi i\). Every term in (4.3) is linear in \(m_\rho\). In the Mellin domain, \(m_\rho\) is therefore recovered exactly from the analytic continuation of \(B(s,\alpha+1)\log\zeta(s)\), independently of \(\alpha\).
2. **Real part \(\beta=\Re\rho\).** The exponential factor is \(x^\rho=x^\beta e^{i\gamma\log x}\), so the leading amplitude of the branch contribution is
   \[
   \frac{m_\rho |B(\rho,\alpha+1)|}{\log x}\,x^\beta .
   \]
   Thus \(\beta\) is the exponent in the amplitude as a function of \(x\); it is not shifted by the fractional order \(\alpha\).
3. **Imaginary part \(\gamma=\Im\rho\).** The oscillation frequency in \(\log x\) is \(\gamma\); the conjugate-pair formula (4.7) gives a real oscillation \(2\Re(\cdots e^{i\gamma\log x})\).
4. **No monomial term.** The expansion (4.3) contains all inverse powers of \(\log x\). A zero does not contribute \(C x^\rho\) with \(C\) independent of \(x\); it contributes \(x^\rho\) times a function of \(\log x\) of size \(1/\log x\). Consequently, no finite-term residue calculus in the \(x\)-variable can isolate zeros from \(J_\alpha\) alone.
5. **Dependence on \(\alpha\).** The multiplicity \(m_\rho\), \(\beta\), and \(\gamma\) are independent of \(\alpha>0\), while the leading scalar coefficient
   \[
   B(\rho,\alpha+1)=\frac{\Gamma(\rho)\Gamma(\alpha+1)}{\Gamma(\rho+\alpha+1)}
   \]
   is finite and nonzero for every \(\alpha>0\) (all Gamma factors are nonzero and finite because \(\Re\rho>0\)). Individual higher derivatives \(\partial_s^jB(\rho,\alpha+1)\) may vanish at special parameter values, but the logarithmic coefficient \(m_\rho\) does not depend on \(\alpha\) and the branch point cannot disappear under fractional smoothing. Thus fractional smoothing changes the amplitudes and their \(\alpha\)-dependence but cannot remove the branch point or change \(\beta,\gamma,m_\rho\).

---

## 5. Scope and limitations

1. **Local theorem, not a global summation theorem.** We have proved the exact form of the branch-cut contribution attached to any single point \(s_0\) where \(\log\zeta\) has a logarithmic singularity, and in particular to every nontrivial zero and to \(s=1\). We have **not** proved that \(J_\alpha(x)\) equals the sum of \(\mathcal B_{1,\alpha}(x)\) and \(\mathcal B_{\rho,\alpha}(x)\) over all nontrivial zeros plus a remainder. A global summation would require a full contour decomposition with cuts for infinitely many zeros, handling possible shared ordinates, the trivial zeros at \(s=-2n\), the poles of \(B\) at \(s=0,-1,-2,\dots\), and growth estimates for \(\log\zeta\) on the far left. That is beyond the narrow result proved here and is left open.
2. **No new zero information beyond the local representation.** The result does not give a zero-free region, does not prove RH, and does not identify a new zero from numerical values of \(J_\alpha\). It explains rigorously the local logarithmic type of every zero contribution and the exact constants in its asymptotic series.
3. **Multiplicity generality.** The formulas hold for arbitrary multiplicity \(m_\rho\ge1\); no simplicity assumption on zeros is made.
4. **Trivial zeros and poles of \(B\).** Points \(s_0=-2n\) (trivial zeros) are outside the scope because \(B(s,\alpha+1)\) has a pole there as well, so the local singularity is a product of a pole and a logarithm; this mixed case is not treated here. The point \(s=1\) is included because \(B(\cdot,\alpha+1)\) is holomorphic there.
5. **Numerical verification is corroborative.** The symbolic identities are proved in the text; `verify.py` only checks them numerically to high precision on sample parameters and on the first nontrivial zero.
6. **No literature-priority claim.** The existence of logarithmic branch points at zeros is classical (Riemann--von Mangoldt explicit formula); the archive's Proposition 7.3 states the obstruction qualitatively. The exact local ray-cut inversion, all-order expansion, explicit remainder bound, and error constants are proved here.

---

## 6. Verification

The deterministic script `verify.py` checks:

1. The derivative identity (1.3) for \(\partial_s^2 B(s,\alpha+1)\) against the convergent moment integral to 20+ digits.
2. Formula (1.4), \(\partial_sB=B(\psi(s)-\psi(s+\alpha+1))\), against a numerical derivative.
3. The ray-cut inversion lemma (2.3): the exact integral is independent of \(\theta\) inside the admissible half-sector to 25+ digits (e.g. \(\theta=-\pi/4\) vs \(-\pi/6\) for an upper-half-plane sample \(s_0\)).
4. The all-order asymptotic expansion (3.1) and the exact remainder formula (3.2): for \(\alpha=1/3\), \(s_0=0.6+2i\), \(t=8\), and \(N=1,2,3,4\), the errors \(|R_N|\) decrease as predicted; the exact formula (3.2) for \(R_1\) matches the difference between the exact integral and the \(N=1\) sum to 25+ digits.
5. Conjugate symmetry \(\mathcal B_{\bar s_0,\alpha}=\overline{\mathcal B_{s_0,\alpha}}\) and the pair formula (4.7).
6. The \(s=1\) expansion (4.10) at sample \(\alpha\), plus the exact calibration (4.14) \(\mathcal B_{1,0}(x)=\operatorname{Li}(x)+i\pi\) at two values of \(x\).
7. The classical zero-term asymptotic (4.16) at the first nontrivial zeta zero \(\rho_1=0.5+14.134725\ldots i\): the exact branch integral and the \(N\)-term sums agree with the predicted rate, and the \(N=1\) leading term matches \(-x^\rho/(\rho\log x)\) within the stated relative error.
8. The first three terms (4.5) are checked against the general series with polygamma/tetragamma derivatives.

---

## References

See `sources.md`.
