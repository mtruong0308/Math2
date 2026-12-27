# Global metricity of the spectral fractional Green resistance on the round two-sphere for \(1<s\le 3/2\)

**Member:** `m1` — **swarm:** `smy53zv3c` — **direction:** `d1` (DG1 / Part VII metricity boundary).  
**Status:** complete, self-contained theorem and proof with explicit kernel representations. Deterministic verification is in `verify.py` (saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made; classical, archived, and new material are separated in `sources.md`.

---

## 0. Result in one page

Let \(S^2\subset\mathbb R^3\) be the unit round sphere with geodesic distance \(d_{S^2}\), Laplace–Beltrami operator \(\Delta_{S^2}\le0\), nonnegative operator \(L=-\Delta_{S^2}\), eigenvalues \(\lambda_l=l(l+1)\) (\(l\ge1\)) and dimensions \(2l+1\). For \(s>1\) the archived Part VII spectral fractional Green resistance is, for \(\gamma=d_{S^2}(x,y)\in[0,\pi]\),
\[
R_s(\gamma)
 =G_s(x,x)+G_s(y,y)-2G_s(x,y)
 =\frac{1}{2\pi}\sum_{l=1}^{\infty}
   \frac{2l+1}{[\,l(l+1)\,]^s}\bigl(1-P_l(\cos\gamma)\bigr),
 \tag{0.1}
\]
where \(P_l\) is the Legendre polynomial. Here \(s>1=n/2\) is exactly the range in which \(R_s(x,y)\) is finite for \(x\ne y\). The archived parts prove that \(R_s\) fails the triangle inequality for every \(s>3/2=(n+1)/2\), and the accepted report `smy52qsdd_m5` left the interval \(1<s\le3/2\) open on \(S^2\).

**Theorem (exact metric range on the round \(2\)-sphere).**
\[
\boxed{\ \ R_s\text{ is a metric on }S^2\quad\Longleftrightarrow\quad 1<s\le\frac32\ .\ }
\tag{0.2}
\]
Equivalently, for every \(s\in(1,3/2]\) the function \(R_s\circ d_{S^2}\) is symmetric, finite, positive off the diagonal, vanishes on the diagonal and satisfies the triangle inequality; at the boundary \(s=3/2\) it is a metric. The endpoint \(s=3/2\) is new, as is the positive half \(1<s<3/2\).

The proof rests on two exact integral representations and a monotonicity property of a Bessel density. Put
\[
\nu:=s-\frac32\in\left(-\frac12,\frac12\right],\qquad
w_s(t):=t^{s-1/2}I_\nu(t/2)
       =t^{\nu+1}I_\nu(t/2)\qquad(t>0),
\tag{0.3}
\]
where \(I_\nu\) is the modified Bessel function of the first kind. For every \(s>1\) and \(0<\gamma<\pi\), with \(x=\cos\gamma\),
\[
\boxed{\
R_s'(\gamma)
 =\frac{\sin\gamma}{2^{5/2}\sqrt{\pi}\,\Gamma(s)}
   \int_0^\infty
   \frac{w_s(t)}{(\cosh t-\cos\gamma)^{3/2}}\,dt,
\ }
\tag{0.4}
\]
and, by integration from \(0\) to \(\gamma\),
\[
\boxed{\
R_s(\gamma)
 =\frac{1}{2^{3/2}\sqrt{\pi}\,\Gamma(s)}
   \int_0^\infty w_s(t)\left[
     \frac{1}{\sqrt{\cosh t-1}}
    -\frac{1}{\sqrt{\cosh t-\cos\gamma}}
   \right]dt.
\ }
\tag{0.5}
\]
Differentiating (0.4) gives, for \(0<\gamma<\pi\),
\[
\boxed{\
R_s''(\gamma)
 =\frac{1}{2^{5/2}\sqrt{\pi}\,\Gamma(s)}
  \left[
    xJ_s(\tfrac32;x)-\frac32(1-x^2)J_s(\tfrac52;x)
  \right],
\ }
\qquad
J_s(p;x):=\int_0^\infty w_s(t)(\cosh t-x)^{-p}\,dt.
\tag{0.6}
\]

The decisive estimate is the following.

**Lemma A (Bessel density is decreasing).** For every \(s\in(1,3/2]\), the function
\[
\sigma_s(t):=\frac{w_s(t)}{\sinh t}
 =\frac{t^{s-1/2}I_{s-3/2}(t/2)}{\sinh t}
 \qquad(t>0)
\tag{0.7}
\]
is strictly decreasing on \((0,\infty)\).

**Lemma B (Riesz-potential ratio).** Let \(\phi:(0,\infty)\to(0,\infty)\) be continuous and nonincreasing, with \(\phi(u)\to0\) as \(u\to\infty\), and let
\[
M_q(d):=\int_0^\infty\phi(u)(u+d)^{-q}\,du\qquad(d>0).
\tag{0.8}
\]
Then for \(q=3/2,5/2\),
\[
\boxed{\ \frac{M_{5/2}(d)}{M_{3/2}(d)}\ge \frac1{3d}\ .\ }
\tag{0.9}
\]
(The proof uses only \(\phi(v)=\int_v^\infty(-\phi'(r))\,dr\) and a one-variable algebraic inequality.)

After the change of variable \(u=\cosh t-1\), the density in (0.8) is precisely \(\phi_s(u):=\sigma_s(\operatorname{arcosh}(1+u))\), because \(dt=du/\sqrt{u(u+2)}\) and \(\sqrt{u(u+2)}=\sinh t\). Hence Lemma B gives \(J_s(5/2;x)/J_s(3/2;x)\ge 1/(3d)\), where \(d=1-x>0\). The identity
\[
x^2-3+2x\cosh t=2x(\cosh t-x)-3(1-x^2)
\tag{0.10}
\]
then yields, for \(x\in(0,1)\),
\[
\begin{aligned}
2xJ_s(\tfrac32;x)-3(1-x^2)J_s(\tfrac52;x)
&\le
\left[2x-\frac{1-x^2}{1-x}\right]J_s(\tfrac32;x)\\
&=\bigl(2x-(1+x)\bigr)J_s(\tfrac32;x)
=-(1-x)J_s(\tfrac32;x)<0.
\end{aligned}
\tag{0.11}
\]
For \(-1\le x\le0\), the numerator \(x^2-3+2x\cosh t\le 1-3=-2<0\) pointwise, so no ratio estimate is needed. Thus \(R_s''(\gamma)<0\) for every \(0<\gamma<\pi\) and every \(s\in(1,3/2]\). Together with (0.4), which gives \(R_s'(\gamma)>0\), this says \(R_s\) is strictly increasing and strictly concave on \([0,\pi]\). Concavity with \(R_s(0)=0\) gives subadditivity on \([0,\pi]\), and monotonicity together with subadditivity gives the triangle inequality on the whole sphere (Section 5). This proves (0.2).

---

## 1. Archived inputs and notation

We use the following already archived results from Part VII (`smy3n6sgg/m3`) and the accepted follow-up `smy52qsdd_m5`.

1. **Spectrum and addition theorem.** On the unit round \(S^2\),
   \[
   L\,Y_{lm}=l(l+1)\,Y_{lm},\qquad l=0,1,2,\dots,\quad m=1,\dots,2l+1,
   \]
   and for \(x,y\in S^2\) at geodesic distance \(\gamma\),
   \[
   \sum_{m=1}^{2l+1}Y_{lm}(x)Y_{lm}(y)=\frac{2l+1}{4\pi}P_l(\cos\gamma).
   \tag{1.1}
   \]
   Consequently, with \(G_s(x,x)\) constant by homogeneity,
   \[
   R_s(\gamma)=2\bigl(G_s(0)-G_s(\gamma)\bigr)
   =\frac{1}{2\pi}\sum_{l=1}^{\infty}\frac{2l+1}{[l(l+1)]^s}\bigl(1-P_l(\cos\gamma)\bigr).
   \tag{1.2}
   \]
   The series converges absolutely and uniformly on \([0,\pi]\) for every \(s>1\), since
   \(|1-P_l(\cos\gamma)|\le2\) and \(\sum_{l\ge1}(2l+1)[l(l+1)]^{-s}<\infty\) for \(s>1\). Hence \(R_s\) is continuous on \([0,\pi]\), and \(R_s(0)=0\).

2. **Finiteness and off-diagonal positivity.** Archived Part VII Theorem 1 gives finiteness for \(x\ne y\) exactly when \(s>n/2=1\), and identifies \(R_s(x,y)=\|u_x-u_y\|_{L^2}^2\) for suitable \(u_x\), so \(R_s(x,y)\ge0\) and \(R_s(x,y)=0\iff x=y\) for \(s>1\).

3. **Archived failure above the critical value.** Archived Part VII Theorem 3 proves that for every closed \(n\)-manifold and every \(s>(n+1)/2\), a geodesic triple \(x,\exp_x(\varepsilon v),\exp_x(2\varepsilon v)\) violates the triangle inequality for small \(\varepsilon>0\). On \(S^2\) this is \(s>3/2\). Thus, together with the theorem proved below, the exact metric range is \(1<s\le3/2\).

4. **What was left open.** The 2026 report `smy52qsdd_m5` (Part VII follow-up) explicitly did not prove global metricity of \(R_s\) on \(S^2\) in \(1<s\le3/2\). Neither did it treat the critical boundary \(s=3/2\). The present report fills exactly that gap.

No result from another part is used as a black box except the classical facts listed in Section 7 and the archived identities above.

---

## 2. The Bessel–Abel integral representation

The purpose of this section is to prove (0.4)–(0.5) and the second-derivative formula (0.6), with full justification of the differentiation.

### 2.1 The coefficients as a Laplace moment

Put \(a_l=(2l+1)[l(l+1)]^{-s}\). For \(n\ge0\), set \(l=n+1\) and \(m=n+3/2\), so \(l(l+1)=m^2-\frac14\). Since \(s>0\) and \(4m^2>1\) for \(n\ge0\),
\[
(m^2-\tfrac14)^{-s}
=m^{-2s}\left(1-\frac{1}{4m^2}\right)^{-s}
=\sum_{k=0}^{\infty}\frac{(s)_k}{4^k k!}\,m^{-2s-2k},
\tag{2.1}
\]
where \((s)_k=\Gamma(s+k)/\Gamma(s)\) and the binomial series converges absolutely because \(1/(4m^2)\le1/9<1\). Therefore
\[
a_{n+1}=2\sum_{k=0}^{\infty}\frac{(s)_k}{4^k k!}\,(n+\tfrac32)^{-(2s+2k-1)}.
\tag{2.2}
\]
Using \((n+\frac32)^{-p}=\Gamma(p)^{-1}\int_0^\infty e^{-(n+3/2)t}t^{p-1}\,dt\) and Tonelli (all terms are positive), we obtain
\[
a_{n+1}=\int_0^\infty e^{-nt}\nu_s(t)\,dt,
\tag{2.3}
\]
where
\[
\nu_s(t):=2e^{-3t/2}\sum_{k=0}^{\infty}
 \frac{(s)_k}{4^k k!\,\Gamma(2s+2k-1)}\,t^{2s+2k-2}>0.
\tag{2.4}
\]
We now sum this series in closed form. The Legendre duplication formula gives
\[
\Gamma(2s+2k-1)
 =\frac{2^{2s+2k-2}}{\sqrt{\pi}}\,
   \Gamma\!\left(s+k-\frac12\right)\Gamma(s+k).
\tag{2.5}
\]
Inserting \((s)_k=\Gamma(s+k)/\Gamma(s)\), the \(\Gamma(s+k)\) factors cancel:
\[
\frac{(s)_k}{4^k k!\,\Gamma(2s+2k-1)}
 =\frac{\sqrt{\pi}}{\Gamma(s)\,2^{2s+4k-2}\,
   k!\,\Gamma(s+k-\frac12)}.
\tag{2.6}
\]
Let \(\nu=s-\frac32\). Since
\[
I_\nu(t/2)
 =\sum_{k=0}^{\infty}\frac{(t/4)^{2k+\nu}}
   {k!\,\Gamma(k+\nu+1)}
 =\sum_{k=0}^{\infty}\frac{t^{2k+s-3/2}}
   {16^k\,4^{s-3/2}\,k!\,\Gamma(k+s-\frac12)},
\tag{2.7}
\]
we get
\[
\sum_{k=0}^{\infty}\frac{t^{2s+2k-2}}
 {16^k\,k!\,\Gamma(k+s-\frac12)}
 =4^{s-3/2}\,t^{s-1/2}I_{s-3/2}(t/2).
\tag{2.8}
\]
Combining (2.4), (2.6), (2.8) and simplifying the powers of \(2\) gives
\[
\boxed{\
\nu_s(t)
 =\frac{\sqrt{\pi}}{\Gamma(s)}\,e^{-3t/2}\,
   t^{s-1/2}I_{s-3/2}(t/2)
 =\frac{\sqrt{\pi}}{\Gamma(s)}\,e^{-3t/2}w_s(t).
\ }
\tag{2.9}
\]
Near \(t=0\), the leading term of the Bessel series gives \(\nu_s(t)\asymp t^{2s-2}\); near \(t=\infty\), \(I_\nu(t/2)\sim e^{t/2}/\sqrt{\pi t}\), so \(\nu_s(t)\asymp t^{s-1}e^{-t}\). Because \(s>1\), \(\nu_s\in L^1(0,\infty)\).

### 2.2 Abel regularization and justification of differentiation

For \(0<\rho<1\) define the Abel-regularized resistance
\[
R_{s,\rho}(\gamma):=
 \frac{1}{2\pi}\sum_{l=1}^{\infty}a_l\rho^l\bigl(1-P_l(\cos\gamma)\bigr).
\tag{2.10}
\]
Because \(|P_l|\le1\) and \(\sum a_l<\infty\), \(R_{s,\rho}\to R_s\) uniformly on \([0,\pi]\) as \(\rho\uparrow1\). Differentiation under the sum is justified by the uniform bound \(|P_l'(\cos\gamma)|\le |P_l'(1)|=l(l+1)/2\) and \(\rho^l\) exponential decay:
\[
R_{s,\rho}'(\gamma)
 =\frac{\sin\gamma}{2\pi}\sum_{l=1}^{\infty}a_l\rho^l P_l'(\cos\gamma).
\tag{2.11}
\]
The generating function of Legendre polynomials,
\[
(1-2xr+r^2)^{-1/2}=\sum_{l=0}^{\infty}P_l(x)r^l,
\tag{2.12}
\]
differentiated in \(x\), gives
\[
P_l'(x)=C_{l-1}^{3/2}(x)\quad(l\ge1),
\qquad
(1-2xr+r^2)^{-3/2}=\sum_{n=0}^{\infty}C_n^{3/2}(x)r^n,
\tag{2.13}
\]
where \(C_n^{3/2}\) is the Gegenbauer polynomial. Setting \(n=l-1\) and \(x=\cos\gamma\), (2.11) becomes
\[
R_{s,\rho}'(\gamma)=\frac{\rho\sin\gamma}{2\pi}\,S_\rho(x),
\qquad
S_\rho(x):=\sum_{n=0}^{\infty}a_{n+1}\rho^n C_n^{3/2}(x).
\tag{2.14}
\]
The Gegenbauer bound \(|C_n^{3/2}(x)|\le C_n^{3/2}(1)=(n+1)(n+2)/2\) and \(a_{n+1}=O(n^{1-2s})\) imply that the series defining \(S_\rho\) converges absolutely for every \(\rho<1\). Inserting (2.3) and applying Fubini–Tonelli with
\[
\sum_{n=0}^{\infty}|C_n^{3/2}(x)|\,a_{n+1}\rho^n
 \le C\sum_{n=0}^{\infty}(n+1)(n+2)\rho^n<\infty
\]
(since \(a_{n+1}\rho^n\) decays exponentially and \(a_{n+1}\) is bounded), we obtain
\[
\begin{aligned}
S_\rho(x)
 &=\int_0^\infty\nu_s(t)
   \sum_{n=0}^{\infty}C_n^{3/2}(x)(\rho e^{-t})^n\,dt\\
 &=\int_0^\infty\nu_s(t)\,
   \bigl(1-2x\rho e^{-t}+\rho^2e^{-2t}\bigr)^{-3/2}\,dt.
\end{aligned}
\tag{2.15}
\]
Now let \(\rho\uparrow1\). Fix a compact set \(K\subset(-1,1)\), say \(|x|\le c<1\). For \(r\in(0,1)\),
\[
D(r,x):=1-2xr+r^2=(r-x)^2+1-x^2\ge1-c^2>0.
\tag{2.16}
\]
Hence the integrands in (2.15) are dominated uniformly over \(x\in K\) and \(\rho\le1\) by \((1-c^2)^{-3/2}\nu_s(t)\), which is integrable. Dominated convergence gives
\[
\lim_{\rho\uparrow1}S_\rho(x)=S(x):=
 \int_0^\infty\nu_s(t)\,
 \bigl(1-2x e^{-t}+e^{-2t}\bigr)^{-3/2}\,dt.
\tag{2.17}
\]
Moreover, the \(x\)-derivative of the integrand is
\[
\frac{\partial}{\partial x}
 \bigl(1-2xr+r^2\bigr)^{-3/2}
 =3r\bigl(1-2xr+r^2\bigr)^{-5/2},
\tag{2.18}
\]
which is bounded by \(3(1-c^2)^{-5/2}\) uniformly in \(\rho\le1\) and \(x\in K\). Thus the family \(\{S_\rho:\rho<1\}\) is uniformly equicontinuous on \(K\). Together with pointwise convergence to the continuous function \(S\), this implies uniform convergence \(S_\rho\to S\) on every compact \(K\subset(-1,1)\): given \(\varepsilon>0\), cover \(K\) by finitely many nearby points and use equicontinuity.

Since \(R_{s,\rho}\to R_s\) pointwise and \(R_{s,\rho}'\to(\sin\gamma/2\pi)S(\cos\gamma)\) uniformly on compact subsets of \(\{0<\gamma<\pi\}\), the standard differentiation theorem for a pointwise convergent sequence (integrate the uniformly convergent derivative sequence from a fixed interior point) yields \(R_s\in C^1(0,\pi)\) and
\[
R_s'(\gamma)=\frac{\sin\gamma}{2\pi}S(\cos\gamma).
\tag{2.19}
\]
Finally,
\[
1-2x e^{-t}+e^{-2t}
 =2e^{-t}(\cosh t-x),
\tag{2.20}
\]
so
\[
\bigl(1-2x e^{-t}+e^{-2t}\bigr)^{-3/2}
 =2^{-3/2}e^{3t/2}(\cosh t-x)^{-3/2}.
\tag{2.21}
\]
Substituting (2.9) and (2.21) into (2.17) cancels \(e^{-3t/2}\) and gives
\[
S(x)=\frac{\sqrt{\pi}}{2^{3/2}\Gamma(s)}
 \int_0^\infty \frac{w_s(t)}{(\cosh t-x)^{3/2}}\,dt.
\tag{2.22}
\]
Thus (2.19) becomes
\[
R_s'(\gamma)
 =\frac{\sin\gamma}{2^{5/2}\sqrt{\pi}\,\Gamma(s)}
   \int_0^\infty
   \frac{w_s(t)}{(\cosh t-\cos\gamma)^{3/2}}\,dt,
\tag{2.23}
\]
which is (0.4). This proves the first representation.

### 2.3 The resistance itself and its second derivative

For \(0<\gamma<\pi\), the integral on the right of (2.23) is smooth in \(\gamma\): \(z(t)=\cosh t-\cos\gamma\) satisfies \(z(t)\ge1-\cos\gamma>0\), and as \(t\to\infty\),
\[
w_s(t)\sim \frac{t^{s-1/2}}{\sqrt{\pi t}}\,e^{t/2}
 =\frac{1}{\sqrt{\pi}}\,t^{s-1}e^{t/2}
 =O(t^{s-1}e^{t/2}),
\tag{2.24}
\]
while \((\cosh t-\cos\gamma)^{-5/2}=O(e^{-5t/2})\); hence the dominated tail is \(O(t^{s-1}e^{-2t})\). Near \(t=0\), \(w_s(t)=O(t^{2s-2})\) and \(z(0)=1-\cos\gamma>0\). Therefore differentiation under the integral is justified:
\[
R_s''(\gamma)
 =C_s\left[
   \cos\gamma\int_0^\infty\frac{w_s(t)}{z^{3/2}}\,dt
   -\frac32\sin^2\gamma\int_0^\infty\frac{w_s(t)}{z^{5/2}}\,dt
  \right],
\tag{2.25}
\]
where \(C_s=1/(2^{5/2}\sqrt{\pi}\Gamma(s))\). Formula (0.6) follows with \(x=\cos\gamma\).

Integrating \(R_s'\) from \(0\) to \(\gamma\) and using
\[
\frac{d}{d\theta}\left[2(\cosh t-\cos\theta)^{-1/2}\right]
 =\sin\theta\,(\cosh t-\cos\theta)^{-3/2}
\tag{2.26}
\]
gives
\[
R_s(\gamma)
 =\frac{1}{2^{3/2}\sqrt{\pi}\,\Gamma(s)}
 \int_0^\infty w_s(t)\left[
   \frac{1}{\sqrt{\cosh t-1}}
  -\frac{1}{\sqrt{\cosh t-\cos\gamma}}
 \right]dt,
\tag{2.27}
\]
which is (0.5). (Near \(t=0\), the bracket is \(\sqrt2/t+O(1)\), while \(w_s(t)=O(t^{2s-2})\); the integral converges precisely for \(s>1\).) This completes the proof of the integral identities.

---

## 3. Monotonicity of the Bessel density

Recall \(s\in(1,3/2]\), \(\nu=s-3/2\in(-1/2,0]\), and
\[
w_s(t)=t^{\nu+1}I_\nu(t/2),\qquad
\sigma_s(t)=\frac{w_s(t)}{\sinh t}.
\tag{3.1}
\]
The modified Bessel function has the absolutely convergent series (for \(z>0\) and \(\nu>-1\))
\[
I_\nu(z)=\sum_{k=0}^{\infty}
 \frac{(z/2)^{2k+\nu}}{k!\,\Gamma(k+\nu+1)}>0.
\tag{3.2}
\]
We use the standard recurrences, obtained by termwise differentiation of (3.2),
\[
I_\nu'(z)=I_{\nu+1}(z)+\frac{\nu}{z}I_\nu(z),
\qquad
I_{\mu}'(z)=I_{\mu-1}(z)-\frac{\mu}{z}I_\mu(z).
\tag{3.3}
\]
In particular,
\[
\frac{\sigma_s'(t)}{\sigma_s(t)}
 =\frac{\nu+1}{t}+\frac12\frac{I_\nu'(t/2)}{I_\nu(t/2)}-\coth t
 =\frac{2\nu+1}{t}+\frac12 R_\nu(t/2)-\coth t,
\tag{3.4}
\]
where
\[
R_\nu(z):=\frac{I_{\nu+1}(z)}{I_\nu(z)}.
\tag{3.5}
\]
Put \(a:=2\nu+1\in(0,1]\). We claim:

### Lemma 3.1 (bounds for the Bessel ratio)

For \(\nu\in(-1/2,0]\), \(a=2\nu+1\in(0,1]\) and \(z>0\),
\[
R_\nu(z)\le \frac{z}{2(\nu+1)}=\frac{z}{a+1},
\tag{3.6}
\]
and if \(z\ge1\), then
\[
R_\nu(z)<1.
\tag{3.7}
\]

**Proof.** Let \(c_k=(z/2)^{2k}/[k!\,\Gamma(k+\nu+1)]>0\). From (3.2),
\[
I_\nu(z)=(z/2)^\nu\sum_{k=0}^{\infty}c_k,\qquad
I_{\nu+1}(z)=(z/2)^{\nu+1}\sum_{k=0}^{\infty}\frac{c_k}{k+\nu+1}.
\tag{3.8}
\]
Since \(k+\nu+1\ge\nu+1>0\),
\[
R_\nu(z)
 =\frac z2\,\frac{\sum_{k\ge0}c_k/(k+\nu+1)}{\sum_{k\ge0}c_k}
 \le \frac z2\,\frac{1}{\nu+1}=\frac{z}{a+1}.
\tag{3.9}
\]
This proves (3.6). At \(z=1\), (3.9) gives \(R_\nu(1)\le1/(a+1)<1\). To propagate this bound, differentiate \(R_\nu=I_{\nu+1}/I_\nu\) using (3.3):
\[
\begin{aligned}
R_\nu'(z)
 &=\frac{(I_\nu-(\nu+1)z^{-1}I_{\nu+1})I_\nu
        -I_{\nu+1}(I_{\nu+1}+\nu z^{-1}I_\nu)}{I_\nu^2}\\
 &=1-R_\nu(z)^2-\frac{2\nu+1}{z}\,R_\nu(z)
 =1-R_\nu^2-\frac az R_\nu .
\end{aligned}
\tag{3.10}
\]
At any point where \(R_\nu(z)=1\), the right-hand side equals \(-a/z<0\). Since \(R_\nu\) is continuous and \(R_\nu(1)<1\), it cannot first reach the level \(1\) at any \(z>1\); otherwise its derivative there would be nonnegative. Hence \(R_\nu(z)<1\) for all \(z\ge1\), proving (3.7). ∎

### Proof of Lemma A

From (3.4) and Lemma 3.1, the sign of \(\sigma_s'(t)\) is controlled by \(a/t+\tfrac12R_\nu(t/2)-\coth t\). We consider two ranges.

**Range \(0<t\le2\).** Here \(z=t/2\le1\), so (3.6) gives
\[
\frac12R_\nu(t/2)\le\frac{t}{4(a+1)}.
\tag{3.11}
\]
Now
\[
\frac1t+\frac t8-\left(\frac at+\frac{t}{4(a+1)}\right)
 =(1-a)\left(\frac1t-\frac{t}{8(a+1)}\right)\ge0,
\tag{3.12}
\]
because \(a\le1\) and \(t\le2\) imply \(1/t\ge t/4\ge t/(8(a+1))\). We also have, for \(0<t\le2\),
\[
\coth t\ge\frac1t+\frac t8.
\tag{3.13}
\]
Indeed,
\[
t\cosh t-\sinh t
 =\sum_{m=1}^{\infty}\left(\frac1{(2m)!}-\frac1{(2m+1)!}\right)t^{2m+1}
 \ge\frac{t^3}{3},
\tag{3.14}
\]
and hence
\[
\coth t-\frac1t
 =\frac{t\cosh t-\sinh t}{t\sinh t}
 \ge\frac{t^2}{3\sinh t}.
\tag{3.15}
\]
For \(0<t\le2\), \(\sinh t/t\) is increasing (its power series has positive coefficients in \(t^2\)), so \(\sinh t/t\le\sinh2/2<e^2/4<9/4<8/3\). Thus \(3\sinh t<8t\), and (3.15) gives \(\coth t-1/t>t/8\), proving (3.13). Combining (3.11)–(3.13),
\[
\frac at+\frac12R_\nu(t/2)-\coth t\le0.
\tag{3.16}
\]

**Range \(t\ge2\).** Here \(t/2\ge1\), so \(R_\nu(t/2)<1\) by (3.7). Also \(a\le1\) and \(t\ge2\) give \(a/t\le1/2\). Therefore
\[
\frac at+\frac12R_\nu(t/2)-\coth t
 < \frac12+\frac12-\coth t=1-\coth t<0
\tag{3.17}
\]
because \(\coth t>1\) for \(t>0\). Combining (3.16)–(3.17), \(\sigma_s'(t)<0\) (with possibly equality only at an isolated artificial bound; in fact the inequalities are strict for \(t>0\) because (3.14) and Bessel ratio bounds are strict). Thus \(\sigma_s\) is strictly decreasing on \((0,\infty)\). ∎

---

## 4. A Riesz-potential ratio lemma and the sign of the second derivative

### 4.1 Proof of Lemma B

Let \(\phi:(0,\infty)\to(0,\infty)\) be continuous and nonincreasing, with \(\phi(u)\to0\) as \(u\to\infty\). For \(v>0\),
\[
\phi(v)=\int_v^\infty\bigl(-\phi'(r)\bigr)\,dr.
\tag{4.1}
\]
Inserting this into \(M_q(d)\), and using Tonelli (the integrand is nonnegative), we get
\[
M_q(d)=\int_0^\infty\bigl(-\phi'(r)\bigr)
 \left[\int_0^r(v+d)^{-q}\,dv\right]dr.
\tag{4.2}
\]
Justification of Tonelli is immediate here: for the densities occurring below, near \(r=0\) the inner integral is \(O(r)\), while \(-\phi'(r)=O(r^{s-5/2})\), giving \(O(r^{s-3/2})\), which is integrable for \(s>1/2\); at infinity the inner integral is bounded and \(-\phi'\in L^1\). More generally, (4.2) is valid whenever the left side is finite, by monotone convergence applied to truncated integrals.

For \(q\ne1\),
\[
\int_0^r(v+d)^{-q}\,dv
 =\frac{d^{1-q}-(r+d)^{1-q}}{q-1}.
\tag{4.3}
\]
Thus
\[
A_{5/2}(r,d)
 :=\int_0^r(v+d)^{-5/2}\,dv
 =\frac23\left(d^{-3/2}-(r+d)^{-3/2}\right),
\tag{4.4}
\]
\[
A_{3/2}(r,d)
 =\int_0^r(v+d)^{-3/2}\,dv
 =2\left(d^{-1/2}-(r+d)^{-1/2}\right).\tag{4.5}
\]
Put \(y=(1+r/d)^{-1/2}\in(0,1)\). Then \(1+r/d=y^{-2}\), so
\[
\frac{A_{5/2}(r,d)}{A_{3/2}(r,d)}
 =\frac1{3d}\,
  \frac{1-y^3}{1-y}
 =\frac1{3d}\left(1+y+y^2\right)\ge\frac1{3d}.
\tag{4.6}
\]
Now (4.2) expresses \(M_{5/2}/M_{3/2}\) as a weighted average of the numbers \(A_{5/2}(r,d)/A_{3/2}(r,d)\) with positive weights \((-\phi'(r))A_{3/2}(r,d)\,dr\). Hence (4.6) gives \(M_{5/2}(d)/M_{3/2}(d)\ge1/(3d)\). This proves Lemma B. ∎

### 4.2 Application to the spherical problem

For fixed \(x\in(-1,1)\) and \(p>1/2\), write
\[
J_s(p;x):=\int_0^\infty w_s(t)(\cosh t-x)^{-p}\,dt.
\tag{4.7}
\]
Change variables \(u=\cosh t-1\in(0,\infty)\). Then \(a=1+u\), \(dt=du/\sinh t=du/\sqrt{u(u+2)}\), and
\[
J_s(p;x)=\int_0^\infty \phi_s(u)\,(u+1-x)^{-p}\,du,
\tag{4.8}
\]
where
\[
\phi_s(u):=
 \frac{w_s(\operatorname{arcosh}(1+u))}{\sqrt{u(u+2)}}.
\tag{4.9}
\]
Since \(\sqrt{u(u+2)}=\sinh t\), \(\phi_s(u)=\sigma_s(t)=\sigma_s(\operatorname{arcosh}(1+u))\). By Lemma A, \(\phi_s\) is positive, continuous and strictly decreasing in \(u\). It tends to \(0\) at infinity. Therefore Lemma B applies with \(d=1-x>0\) (when \(x<1\)) and yields
\[
\frac{J_s(\tfrac52;x)}{J_s(\tfrac32;x)}
 \ge\frac{1}{3(1-x)}\qquad (-1<x<1).
\tag{4.10}
\]

Now recall from (0.6):
\[
R_s''(\gamma)=\frac12\,C_s\,K_s(x),\qquad
K_s(x):=2xJ_s(\tfrac32;x)-3(1-x^2)J_s(\tfrac52;x),
\tag{4.11}
\]
with \(C_s=2^{-5/2}\pi^{-1/2}\Gamma(s)^{-1}>0\) and \(x=\cos\gamma\).

* If \(x\in(0,1)\), let \(d=1-x>0\). Since \(1-x^2=d(1+x)\), (4.10) gives
  \[
  \begin{aligned}
  K_s(x)
  &=2xJ_s(\tfrac32;x)-3(1-x^2)J_s(\tfrac52;x)\\
  &\le 2xJ_s(\tfrac32;x)
       -3(1-x^2)\frac{1}{3(1-x)}J_s(\tfrac32;x)\\
  &=\bigl[2x-(1+x)\bigr]J_s(\tfrac32;x)
   =-(1-x)J_s(\tfrac32;x)<0.
  \end{aligned}
  \tag{4.12}
  \]
* If \(-1\le x\le0\), then since \(\cosh t\ge1\),
  \[
  x^2-3+2x\cosh t\le 1-3+0=-2<0,
  \tag{4.13}
  \]
  and, using (0.10),
  \[
  K_s(x)=\int_0^\infty w_s(t)\,
    \bigl[x^2-3+2x\cosh t\bigr](\cosh t-x)^{-5/2}\,dt<0.
  \tag{4.14}
  \]

Since \(J_s(3/2;x)>0\) and \(w_s(t)>0\), we conclude:
\[
\boxed{\ R_s''(\gamma)<0\qquad\text{for every }0<\gamma<\pi,\quad 1<s\le\frac32.\ }
\tag{4.15}
\]
Moreover, from (0.4),
\[
R_s'(\gamma)>0\qquad\text{for }0<\gamma<\pi,
\tag{4.16}
\]
because \(\sin\gamma>0\), \(w_s(t)>0\), and \((\cosh t-\cos\gamma)^{-3/2}>0\).

---

## 5. From concavity to the triangle inequality on \(S^2\)

Let \(f(\gamma):=R_s(\gamma)\) for \(s\in(1,3/2]\). We have proved:

1. \(f\in C([0,\pi])\cap C^2(0,\pi)\), \(f(0)=0\);
2. \(f'(\gamma)>0\) for \(0<\gamma<\pi\);
3. \(f''(\gamma)<0\) for \(0<\gamma<\pi\).

Consequences:

### 5.1 Strict increase and strict subadditivity on \([0,\pi]\)

From (2), \(f\) is strictly increasing on \([0,\pi]\), and \(f(\gamma)>0\) for \(\gamma>0\).

From (3), \(f'\) is strictly decreasing on \((0,\pi)\). For \(0<t<\pi\),
\[
f(t)=\int_0^t f'(u)\,du>t\,f'(t).
\tag{5.1}
\]
Thus \(g(t):=f(t)/t\) satisfies
\[
g'(t)=\frac{t f'(t)-f(t)}{t^2}<0\qquad(0<t<\pi),
\tag{5.2}
\]
so \(g\) is strictly decreasing on \((0,\pi)\).

Now let \(a,b\in(0,\pi]\) with \(a+b\le\pi\). Then \(g(a+b)\le g(a)\) and \(g(a+b)\le g(b)\), so
\[
f(a+b)=(a+b)g(a+b)=a\,g(a+b)+b\,g(a+b)
 \le a\,g(a)+b\,g(b)=f(a)+f(b).
\tag{5.3}
\]
If one of \(a,b\) is zero, (5.3) is trivial. Therefore
\[
f(a+b)\le f(a)+f(b)\qquad(a,b\ge0,\ a+b\le\pi).
\tag{5.4}
\]

### 5.2 Global triangle inequality on the sphere

Take arbitrary \(X,Y,Z\in S^2\) and set
\[
\alpha=d_{S^2}(X,Z),\quad
\beta=d_{S^2}(Z,Y),\quad
\gamma=d_{S^2}(X,Y)\in[0,\pi].
\]
By the spherical triangle inequality, \(\gamma\le\alpha+\beta\).

* If \(\alpha+\beta\le\pi\), then by monotonicity and (5.4),
  \[
  f(\gamma)\le f(\alpha+\beta)\le f(\alpha)+f(\beta).
  \tag{5.5}
  \]
* If \(\alpha+\beta>\pi\), assume without loss of generality that \(\alpha\le\beta\). Then \(\beta>\pi-\alpha\), and monotonicity gives \(f(\beta)\ge f(\pi-\alpha)\). Since \(\gamma\le\pi\), monotonicity and (5.4) give
  \[
  f(\gamma)\le f(\pi)\le f(\alpha)+f(\pi-\alpha)\le f(\alpha)+f(\beta).
  \tag{5.6}
  \]

Thus \(R_s(X,Y)\le R_s(X,Z)+R_s(Z,Y)\) for all \(X,Y,Z\in S^2\).

Together with the symmetry \(R_s(X,Y)=R_s(Y,X)\), the identity \(R_s(X,X)=0\), finiteness for \(s>1\), and positivity for \(X\ne Y\), this proves that \(R_s\) is a metric on \(S^2\) for every \(1<s\le3/2\). ∎

---

## 6. Sharpness and relation to the archived thresholds

The theorem gives the positive half of the exact metric range. Sharpness follows from the archived results:

* For \(s\le1=n/2\), archived Part VII Theorem 1 gives \(R_s(X,Y)=+\infty\) for every \(X\ne Y\), so \(R_s\) is not a finite metric.
* For \(s>3/2=(n+1)/2\), archived Part VII Theorem 3 gives, for unit \(v\in T_XS^2\) and \(Y_\varepsilon=\exp_X(\varepsilon v)\), \(Z_\varepsilon=\exp_X(2\varepsilon v)\),
  \[
  R_s(X,Z_\varepsilon)>R_s(X,Y_\varepsilon)+R_s(Y_\varepsilon,Z_\varepsilon)
  \tag{6.1}
  \]
  for all sufficiently small \(\varepsilon>0\). At \(s=2\), the explicit finite-angle witness \(R_2(\pi/2)>2R_2(\pi/4)\) is recorded in `smy52qsdd_m5`.

Therefore (0.2) is exact. The boundary value \(s=3/2\) is genuinely included: Lemma A holds with \(\nu=0\), and the ratio estimate (4.10) gives strict negativity of \(R_s''\) for every \(x<1\).

**Scope and what is not claimed.** This report treats only the spectral fractional Green resistance on the round unit \(S^2\). It does not treat \(T^2\), general closed surfaces, non-spectral fractional Laplacians, manifolds with boundary, or higher-dimensional spheres. It also does not reprove the archived failure for \(s>3/2\). No literature-priority claim is made.

---

## 7. Classical inputs used

The following standard facts are used as background; none is claimed as new.

1. Spectral decomposition of \(-\Delta_{S^2}\), the addition theorem for spherical harmonics, and the resulting archived formula (0.1).
2. Legendre polynomials \(P_l\): \(|P_l(x)|\le1\), \(|P_l'(x)|\le|P_l'(1)|=l(l+1)/2\), the generating function \((1-2xr+r^2)^{-1/2}=\sum P_l(x)r^l\), and the definition \(C_n^\lambda\) via \((1-2xr+r^2)^{-\lambda}=\sum C_n^\lambda(x)r^n\), which gives \(P_{n+1}'=C_n^{3/2}\).
3. Modified Bessel function \(I_\nu\): its positive power series (3.2), the recurrences (3.3), and the asymptotics \(I_\nu(z)=O(e^z/\sqrt z)\) as \(z\to\infty\), \(I_\nu(z)\sim(z/2)^\nu/\Gamma(\nu+1)\) as \(z\to0\).
4. Gamma duplication formula (2.5), Tonelli/Fubini, dominated convergence, and the elementary fact that a nonincreasing continuous \(\phi\) with \(\phi(\infty)=0\) admits the layer-cake representation (4.1).
5. Elementary trigonometric/hyperbolic inequalities: \(t\cosh t-\sinh t\ge t^3/3\), and \(\sinh t/t\) increasing.

---

## 8. Deterministic verification

The script `verify.py` (run with `python3`) uses only Python 3 with `mpmath` and `sympy` and checks:

1. The algebraic identities (2.13), (0.10), (4.6), and the second-derivative sign reduction.
2. The Bessel coefficient identity (2.4)\(\leftrightarrow\)(2.9) by high-precision summation for several \(s\) and \(t\).
3. Formula (0.4) and formula (0.5) against the archived exact closed form at \(s=2\) in terms of \(\operatorname{Li}_2\) (to \(<10^{-25}\)).
4. Strict monotonicity of \(\sigma_s(t)\) for several \(s\in(1,3/2]\) and \(t>0\), using the exact log-derivative (3.4).
5. Strict negativity of \(R_s''(\gamma)\) for a grid of \(s\in(1,3/2]\) and \(0<\gamma<\pi\) using (0.6).
6. The triangle inequality \(R_s(\gamma)\le R_s(\alpha)+R_s(\beta)\) for deterministic spherical triples, including small collinear triples, boundary \(s=3/2\), and the regime \(\alpha+\beta>\pi\).
7. Sharpness: failure \(R_s(2\varepsilon)>2R_s(\varepsilon)\) for \(s>3/2\) on a small collinear triple (archived phenomenon), as a consistency check.

The saved run output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
