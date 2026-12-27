# Exact scaling, finite extinction and explicit two-sided bounds for Caputo-fractional primordial-black-hole evaporation

**Member:** `m6` (swarm `smy57uud3`, direction `d7`)  
**Status:** self-contained theorem with complete proof and deterministic checks (`verify.py`, output in `verify_output.txt`). No literature-priority claim is made.

---

## 0. Scope and relation to prior material

This report studies a narrow primordial-cosmology model: the Hawking mass loss of a Schwarzschild primordial black hole (PBH) is replaced by the Caputo time-fractional relaxation law

\[
{}^C D_{0+}^{\alpha}M(t)=-A\,M(t)^{-2},\qquad t>0,\qquad M(0)=M_0>0,
\tag{0.1}
\]

with \(0<\alpha\le 1\) and \(A>0\). For \(\alpha=1\), (0.1) is the standard ideal Stefan–Boltzmann law \(dM/dt=-A/M^2\) (whose physical normalization is recalled in Section 1). For \(0<\alpha<1\), (0.1) is a phenomenological memory deformation: the rate at time \(t\) depends on the whole prior mass history through a weakly singular kernel. We do **not** derive (0.1) from a fractional gravitational action and make no claim that it is the true microscopic evaporation law.

The archived volumes contain fractional FLRW background solutions, fractional Raychaudhuri focusing, horizon thermodynamics with area-only entropy, fractional lensing, gravitational-wave memory, and minisuperspace results, but they contain no treatment of PBH evaporation or of the nonlinear Caputo problem (0.1). The only archived inputs used here are the standard Caputo conventions (Part II, Definition 1.1 of `results/fractional_general_relativity_findings.tex`) and the general context of black-hole horizon thermodynamics (Part V of the same volume, where area-only entropy is forced to \(S=A/4\) by the Hawking first law). No theorem of the archived volumes is re-proved.

The new result is a complete analysis of (0.1): well-posedness, strict monotonicity, finite-time extinction, exact scaling of the lifetime with \(M_0\) and \(A\), the exact \(\alpha=1\) lifetime, and explicit parameter-dependent two-sided bounds for the universal extinction constant. The proof uses a Caputo barrier and a fractional chain-rule inequality for \(M^3\); the crucial coefficient inequality is proved analytically.

---

## 1. Definitions, model, and physical normalization

For \(0<\alpha<1\) the Caputo derivative of an absolutely continuous function \(f\) is
\[
{}^C D_{0+}^{\alpha}f(t)
=\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-s)^{-\alpha}f'(s)\,ds,
\qquad t>0,
\tag{1.1}
\]
and for \(\alpha=1\) it is the ordinary derivative. The fractional integral is
\[
I_{0+}^{\alpha}g(t)=\frac{1}{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}g(s)\,ds,
\qquad 0<\alpha<1,
\tag{1.2}
\]
with \(I_{0+}^{1}g(t)=\int_0^t g(s)\,ds\). The fundamental identity
\[
I_{0+}^{\alpha}\,{}^C D_{0+}^{\alpha}f=f-f(0)
\tag{1.3}
\]
holds for \(f\in AC[0,T]\).

The physical meaning of (0.1) at \(\alpha=1\) is as follows. For a Schwarzschild black hole of mass \(M\), the horizon area and Hawking temperature are
\[
\mathcal A=16\pi \frac{G^2M^2}{c^4},
\qquad
T_H=\frac{\hbar c^3}{8\pi G M k_B}.
\]
The ideal Stefan–Boltzmann luminosity \(L=\sigma \mathcal A T_H^4\), with \(\sigma=\pi^2k_B^4/(60\hbar^3c^2)\), gives \(L/c^2=\hbar c^4/(15360\pi G^2 M^2)\). Thus
\[
A_1=\frac{\hbar c^4}{15360\pi G^2},
\qquad
\frac{dM}{dt}=-\frac{A_1}{M^2}
\quad\Longrightarrow\quad
t_{\rm ev}=\frac{M_0^3}{3A_1}
=\frac{5120\pi G^2 M_0^3}{\hbar c^4}.
\tag{1.4}
\]
For \(0<\alpha<1\), \(A=A_\alpha\) is treated as a positive phenomenological constant whose dimension is \(M^3T^{-\alpha}\); no numerical value of \(A_\alpha\) is assumed. All mathematical results hold for every \(A>0\).

---

## 2. Main results

### Theorem 2.1 (Caputo-fractional PBH evaporation)

Fix \(\alpha\in(0,1]\), \(A>0\), and \(M_0>0\). The initial-value problem
\[
{}^C D_{0+}^{\alpha}M(t)=-A\,M(t)^{-2}\quad(t>0),
\qquad M(0)=M_0,
\tag{2.1}
\]
has a unique maximal positive solution: there is a finite \(T_*=T_*(\alpha,A,M_0)\in(0,\infty)\) and a continuous function \(M\in C[0,T_*]\) with \(M(t)>0\) for \(0\le t<T_*\), \(M(T_*)=0\), \(M\in AC[0,T]\) for every \(T<T_*\), and \(M\) is strictly decreasing on \([0,T_*]\). No positive solution can be continued past \(T_*\). Moreover:

1. **Exact scaling.** There is a universal constant \(s_*(\alpha)\in(0,\infty)\), the extinction time of the normalized problem
   \[
   {}^C D_{0+}^{\alpha}m=-m^{-2},\qquad m(0)=1,
   \tag{2.2}
   \]
   such that
   \[
   \boxed{\;T_*(\alpha,A,M_0)=s_*(\alpha)\left(\frac{M_0^3}{A}\right)^{1/\alpha}.\;}
   \tag{2.3}
   \]

2. **Exact integer-order case.** For \(\alpha=1\),
   \[
   s_*(1)=\frac13,
   \qquad
   T_*(1,A,M_0)=\frac{M_0^3}{3A},
   \qquad
   m(s)=(1-3s)^{1/3}.
   \tag{2.4}
   \]

3. **Explicit two-sided bounds for \(0<\alpha<1\).**
   \[
   \boxed{\;
   \left(\frac{\alpha^{\alpha+1}}{3\,\Gamma(2-\alpha)}\right)^{1/\alpha}
   \ \le\ s_*(\alpha)\ \le\
   \left(\frac{\Gamma(1+\alpha)}{3}\right)^{1/\alpha}.
   \;}
   \tag{2.5}
   \]
   The upper and lower bounds coincide at \(\alpha=1\) and equal \(1/3\); the lower barrier is exact at \(\alpha=1\).

### Corollary 2.2 (PBH mass–lifetime relation and critical mass)

Let \(t_{\rm ev}>0\) be a prescribed lifetime and let \(A_\alpha>0\). Under (2.1) the initial mass whose lifetime equals \(t_{\rm ev}\) is
\[
\boxed{\;
M_0(t_{\rm ev})=\left(\frac{A_\alpha\,t_{\rm ev}}{s_*(\alpha)}\right)^{\alpha/3}.
\;}
\tag{2.6}
\]
Consequently, for \(0<\alpha<1\),
\[
\left(\frac{A_\alpha t_{\rm ev}}{s_+(\alpha)}\right)^{\alpha/3}
\le M_0(t_{\rm ev})\le
\left(\frac{A_\alpha t_{\rm ev}}{s_-(\alpha)}\right)^{\alpha/3},
\tag{2.7}
\]
where \(s_\pm(\alpha)\) are the two sides of (2.5). In particular, the mass–lifetime power law is
\[
t_{\rm ev}\propto M_0^{3/\alpha},
\tag{2.8}
\]
rather than the integer-order \(M_0^3\). At \(\alpha=1\), (2.6) gives \(M_0=(3A_1t_{\rm ev})^{1/3}\), equivalent to (1.4). For a given cosmic age \(t_0\), \(M_0(t_0)\) is the critical initial PBH mass: an isolated PBH with \(M_0<M_0(t_0)\) has evaporated by \(t_0\), while one with \(M_0>M_0(t_0)\) survives to \(t_0\) (within this model).

### Remark 2.3 (Ordering of the bounds)

For \(0<\alpha<1\),
\[
\frac{s_-(\alpha)^\alpha}{s_+(\alpha)^\alpha}
=\frac{\alpha^\alpha\sin(\pi\alpha)}{\pi(1-\alpha)}
=\alpha^\alpha\,\frac{\sin(\pi(1-\alpha))}{\pi(1-\alpha)}
\le \alpha^\alpha<1,
\tag{2.9}
\]
using \(\sin x\le x\) for \(x>0\). Thus the interval in (2.5) is nonempty. At \(\alpha\downarrow1\) both bounds tend to \(1/3\).

---

## 3. Proof of Theorem 2.1

### 3.1 Scaling reduction

Suppose \(M(t)=M_0\,m(t/T)\) with \(T>0\). The Caputo derivative satisfies the scaling identity
\[
{}^C D_{0+}^{\alpha}M(t)
=M_0 T^{-\alpha}\,
\bigl({}^C D_{0+}^{\alpha}m\bigr)(t/T),
\]
as follows by the substitution \(s=Tr\) in (1.1) (for \(\alpha=1\) it is the ordinary chain rule). Substituting into (2.1) gives
\[
{}^C D_{0+}^{\alpha}m(s)
=-\frac{A T^\alpha}{M_0^3}\,m(s)^{-2},
\qquad s=\frac{t}{T}.
\]
Choose
\[
T=\left(\frac{M_0^3}{A}\right)^{1/\alpha};
\]
then \(m\) solves the normalized problem (2.2), and \(T_*=T\,s_*(\alpha)\). This proves (2.3) as soon as the normalized problem is shown to have a unique finite extinction time \(s_*(\alpha)\).

Henceforth \(A=M_0=1\).

---

### 3.2 Local existence, continuation, monotonicity and regularity

For \(0<\alpha<1\), (2.2) is equivalent to the Volterra integral equation
\[
m(t)=1-\Phi_\alpha[m^{-2}](t),
\qquad
\Phi_\alpha g(t):=\frac{1}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}g(s)\,ds.
\tag{3.1}
\]
For \(\alpha=1\), \(\Phi_1g(t)=\int_0^t g(s)\,ds\).

**Lemma 3.1 (local existence and uniqueness).** There is \(\tau>0\) such that (3.1) has a unique solution \(m\in C[0,\tau]\) with \(1/2\le m\le1\).

*Proof.* On \(X_\tau=\{u\in C[0,\tau]:\frac12\le u\le1\}\) define
\[
\mathcal Tu=1-\Phi_\alpha[u^{-2}].
\]
If \(u\in X_\tau\), then \(1\le u^{-2}\le4\), so \(0\le\Phi_\alpha[u^{-2}](t)\le 4t^\alpha/\Gamma(\alpha+1)\le 4\tau^\alpha/\Gamma(\alpha+1)\). Thus \(\mathcal T\) maps \(X_\tau\) into itself if \(4\tau^\alpha/\Gamma(\alpha+1)\le1/2\). For \(u,v\in X_\tau\),
\[
|u^{-2}-v^{-2}|\le 16|u-v|,
\qquad
\|\Phi_\alpha(u^{-2}-v^{-2})\|_\infty
\le \frac{16\tau^\alpha}{\Gamma(\alpha+1)}\|u-v\|_\infty.
\]
Choosing \(\tau\) so that \(16\tau^\alpha/\Gamma(\alpha+1)<1\), \(\mathcal T\) is a contraction of the complete metric space \(X_\tau\), so it has a unique fixed point. The case \(\alpha=1\) is identical with \(\Gamma(2)=1\). ∎

**Lemma 3.2 (continuation).** The solution has a maximal interval of positivity \([0,T_{\max})\), where either \(T_{\max}=+\infty\) or \(T_{\max}<\infty\) and \(\lim_{t\uparrow T_{\max}}m(t)=0\).

*Proof.* If a solution exists on \([0,T]\) with \(m(T)=d>0\), then \(m\ge d/2\) on \([0,T]\). On a short interval \([T,T+\delta]\), writing (3.1) as
\[
u(t)=F_T(t)-\frac{1}{\Gamma(\alpha)}\int_T^t(t-s)^{\alpha-1}u(s)^{-2}\,ds,
\]
where \(F_T\) is the known contribution of \([0,T]\), the same contraction argument as in Lemma 3.1 gives a unique continuous extension remaining positive on \([T,T+\delta]\). Thus the maximal positive solution can stop only when its lower limit is \(0\). Since (3.1) implies \(m(t)\le1\) and the solution is positive, a bounded positive solution cannot blow up. Together with the local uniqueness in Lemma 3.1 this also gives uniqueness of the maximal positive solution: two positive solutions agree on a common interval and, by continuity, cannot separate at a finite endpoint where one reaches \(0\). ∎

**Lemma 3.3 (monotonicity and regularity).** On any interval \([0,T]\) with \(m>0\):
1. \(m\) is strictly decreasing;
2. \(m\in C^1((0,T])\cap AC[0,T]\) and \(m'\le0\) almost everywhere.

*Proof.* (1) Since \(m^{-2}>0\) is continuous, \(t\mapsto\int_0^t(t-s)^{\alpha-1}m(s)^{-2}\,ds\) is strictly increasing: for \(t_2>t_1\),
\[
\int_0^{t_2}(t_2-s)^{\alpha-1}g(s)\,ds-\int_0^{t_1}(t_1-s)^{\alpha-1}g(s)\,ds
=\int_{t_1}^{t_2}(t_2-s)^{\alpha-1}g(s)\,ds
+\int_0^{t_1}\bigl[(t_2-s)^{\alpha-1}-(t_1-s)^{\alpha-1}\bigr]g(s)\,ds>0
\]
because \(\alpha-1<0\) and \(g(s)>0\). Hence \(m=1-\Phi_\alpha[m^{-2}]\) is strictly decreasing. The case \(\alpha=1\) is immediate from \(m'=-m^{-2}<0\).

(2) For \(\alpha=1\), \(m'=-m^{-2}\) is continuous and negative. For \(0<\alpha<1\), on \([0,T]\) we have \(0<m\le1\) and \(m\ge\delta>0\), so \(g=m^{-2}\) is continuous and bounded. From (3.1), \(\Phi_\alpha g\) is Hölder continuous of order \(\alpha\), so \(m\in C^\alpha[0,T]\). We use the standard fractional-integration smoothing fact: if \(g\in C^\lambda[0,T]\), \(0<\lambda\le1\), then \(\Phi_\alpha g\in C^{\lambda+\alpha}[0,T]\) when \(\lambda+\alpha<1\), while \(\Phi_\alpha g\in C^1((0,T])\) when \(\lambda+\alpha>1\) (proved by subtracting the local value and splitting the integral at distance \(2h\) from the singular endpoint). Repeating this bootstrap with a starting exponent \(\lambda<\alpha\) chosen so that no finite step hits \(1\) ( \(g=m^{-2}\) inherits the same Hölder exponent from \(m\) on \([0,T]\)) yields \(m\in C^1((0,T])\). Since \(m\) is decreasing, \(m'\le0\); moreover
\[
\int_\varepsilon^T |m'(t)|\,dt=m(\varepsilon)-m(T)\le1,
\]
so \(m'\in L^1(0,T)\). Therefore \(m\in AC[0,T]\). ∎

---

### 3.3 Upper bound: the \(m^3\) chain-rule inequality

Assume \(0<\alpha<1\) and work on \([0,T]\) before extinction. By Lemma 3.3, \(m^3\in AC[0,T]\). For almost every \(t\in(0,T)\),
\[
{}^C D_{0+}^{\alpha}(m^3)(t)
=\frac{3}{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}m(s)^2m'(s)\,ds,
\]
while
\[
3m(t)^2\,{}^C D_{0+}^{\alpha}m(t)
=\frac{3m(t)^2}{\Gamma(1-\alpha)}\int_0^t(t-s)^{-\alpha}m'(s)\,ds
=-3,
\]
because \({}^C D_{0+}^{\alpha}m=-m^{-2}\). Subtracting,
\[
{}^C D_{0+}^{\alpha}(m^3)(t)-3m(t)^2\,{}^C D_{0+}^{\alpha}m(t)
=\frac{3}{\Gamma(1-\alpha)}
\int_0^t(t-s)^{-\alpha}
\bigl[m(s)^2-m(t)^2\bigr]m'(s)\,ds\le0.
\tag{3.2}
\]
Indeed, for \(0<s<t\), strict monotonicity gives \(m(s)>m(t)\), hence \(m(s)^2-m(t)^2>0\), and \(m'(s)\le0\) a.e. Therefore
\[
{}^C D_{0+}^{\alpha}(m^3)(t)\le -3.
\tag{3.3}
\]
Applying \(I_{0+}^{\alpha}\) and using (1.3),
\[
m(t)^3=1+I_{0+}^{\alpha}\bigl[{}^C D_{0+}^{\alpha}(m^3)\bigr](t)
\le 1-\frac{3t^\alpha}{\Gamma(1+\alpha)}.
\tag{3.4}
\]
The right side vanishes at
\[
U_\alpha=\left(\frac{\Gamma(1+\alpha)}{3}\right)^{1/\alpha}.
\tag{3.5}
\]
As long as \(m>0\), the left side is positive, so \(T_{\max}\le U_\alpha\). By Lemma 3.2, \(T_{\max}<\infty\) and \(\lim_{t\uparrow T_{\max}}m(t)=0\). Hence, writing \(s_*(\alpha)=T_{\max}\),
\[
s_*(\alpha)\le U_\alpha.
\tag{3.6}
\]
This proves the upper bound in (2.5).

For \(\alpha=1\), (2.2) integrates immediately:
\[
\frac{d}{ds}m^3=-3,\qquad m(0)=1
\quad\Longrightarrow\quad
m(s)=(1-3s)^{1/3},\qquad s_*(1)=\frac13.
\tag{3.7}
\]

---

### 3.4 Lower bound: an explicit Caputo barrier

Let \(0<\alpha<1\), put
\[
\beta:=\frac{\alpha}{3},
\qquad
S_\alpha:=\left(\frac{\alpha^{\alpha+1}}{3\Gamma(2-\alpha)}\right)^{1/\alpha},
\tag{3.8}
\]
and define, for \(0\le s\le S_\alpha\),
\[
v(s):=\left(1-\left(\frac{s}{S_\alpha}\right)^\alpha\right)^\beta,
\qquad
v(S_\alpha):=0.
\tag{3.9}
\]
Then \(v(0)=1\), \(v>0\) on \([0,S_\alpha)\), and \(v\in AC[0,S_\alpha]\) (its derivative is integrable at both endpoints).

**Lemma 3.4 (barrier inequality).** For every \(s\in(0,S_\alpha)\),
\[
{}^C D_{0+}^{\alpha}v(s)\le -v(s)^{-2}.
\tag{3.10}
\]

*Proof.* Put \(X:=S_\alpha^\alpha=\alpha^\alpha\beta/\Gamma(2-\alpha)\) and \(y:=(s/S_\alpha)^\alpha\in(0,1)\). Since
\[
v'(u)=-\alpha\beta S_\alpha^{-\alpha}u^{\alpha-1}
\left(1-(u/S_\alpha)^\alpha\right)^{\beta-1},
\]
the definition (1.1) gives, after the substitution \(u=sr\),
\[
{}^C D_{0+}^{\alpha}v(s)
=-\frac{\alpha\beta}{X\,\Gamma(1-\alpha)}\,I(y),
\qquad
I(y):=\int_0^1(1-r)^{-\alpha}r^{\alpha-1}(1-yr^\alpha)^{\beta-1}\,dr.
\tag{3.11}
\]
Now substitute \(t=r^\alpha\) (\(r=t^{1/\alpha}\)):
\[
I(y)=\frac1\alpha\int_0^1(1-t^{1/\alpha})^{-\alpha}(1-yt)^{\beta-1}\,dt.
\tag{3.12}
\]
For \(t\in(0,1)\), the mean-value theorem applied to \(t^{1/\alpha}\) gives
\[
1-t^{1/\alpha}\le \frac1\alpha(1-t),
\]
hence
\[
(1-t^{1/\alpha})^{-\alpha}\ge \alpha^\alpha(1-t)^{-\alpha}.
\]
Therefore
\[
I(y)\ge \alpha^{\alpha-1}K(y),
\qquad
K(y):=\int_0^1(1-t)^{-\alpha}(1-yt)^{\beta-1}\,dt.
\tag{3.13}
\]
We claim that, for all \(0\le y<1\),
\[
K(y)\ge \frac{1}{1-\alpha}(1-y)^{-2\beta}.
\tag{3.14}
\]
To prove (3.14), expand both sides in power series. With the Pochhammer symbol \((a)_n=\Gamma(a+n)/\Gamma(a)\),
\[
(1-yt)^{\beta-1}=\sum_{n=0}^\infty \frac{(1-\beta)_n}{n!}(yt)^n,
\]
and \(\int_0^1t^n(1-t)^{-\alpha}\,dt=B(n+1,1-\alpha)\); hence
\[
K(y)=\Gamma(1-\alpha)\sum_{n=0}^\infty
\frac{(1-\beta)_n}{\Gamma(n+2-\alpha)}\,y^n.
\tag{3.15}
\]
On the other hand,
\[
\frac{1}{1-\alpha}(1-y)^{-2\beta}
=\frac{1}{1-\alpha}\sum_{n=0}^\infty \frac{(2\beta)_n}{n!}\,y^n.
\tag{3.16}
\]
The ratio of the coefficient of \(y^n\) in (3.15) to the corresponding coefficient in (3.16) is
\[
R_n=\frac{\Gamma(2-\alpha)\,(1-\beta)_n\,n!}
{\Gamma(n+2-\alpha)\,(2\beta)_n},
\qquad R_0=1.
\]
Using \((a)_{n+1}=(a+n)(a)_n\), we get
\[
\frac{R_{n+1}}{R_n}
=\frac{(n+1-\beta)(n+1)}{(n+2-\alpha)(n+2\beta)}
=1+\frac{(1-\alpha)(3-2\alpha)}
{3(n+2-\alpha)(n+2\beta)}\ge1,
\tag{3.17}
\]
because \(\beta=\alpha/3\) and
\[
(n+1-\beta)(n+1)-(n+2-\alpha)(n+2\beta)
=\frac{(1-\alpha)(3-2\alpha)}{3}>0.
\]
Thus \(R_n\ge R_0=1\) for all \(n\ge0\), and (3.14) follows by summing the nonnegative coefficient differences. Combining (3.11), (3.13), and (3.14),
\[
-{}^C D_{0+}^{\alpha}v(s)
\ge
\frac{\alpha\beta}{X\Gamma(1-\alpha)}
\cdot\frac{\alpha^{\alpha-1}}{1-\alpha}(1-y)^{-2\beta}
=
\frac{\alpha^\alpha\beta}{X\Gamma(2-\alpha)}(1-y)^{-2\beta}
=(1-y)^{-2\beta}
=v(s)^{-2},
\]
where in the last step we used \(X=\alpha^\alpha\beta/\Gamma(2-\alpha)\). This is (3.10). ∎

**Lemma 3.5 (comparison).** Let \(0<\alpha\le1\), \(f\in C((0,\infty))\) be locally Lipschitz and nondecreasing. Suppose \(u,v\in C[0,T]\cap AC_{\rm loc}\) are positive, \(u(0)=v(0)\), and
\[
{}^C D_{0+}^{\alpha}u=f(u),\qquad
{}^C D_{0+}^{\alpha}v\le f(v)
\quad\text{a.e. on }(0,T).
\]
Then \(v\le u\) on \([0,T]\).

*Proof.* Let \(z=v-u\). Then \(z(0)=0\) and
\[
{}^C D_{0+}^{\alpha}z\le f(v)-f(u)=K(t)z,
\]
where \(K(t)\ge0\) because \(f\) is nondecreasing; \(K\) is bounded on compact subsets of \((0,\infty)\). Applying \(I_{0+}^{\alpha}\) gives
\[
z(t)\le I_{0+}^{\alpha}[Kz](t).
\]
Let \(z_+(t)=\max\{z(t),0\}\). Since \(z\le z_+\), we obtain \(z_+\le L\,I_{0+}^{\alpha}z_+\) with \(L=\sup|K|\). Iterating and using \(I_{0+}^{\alpha}I_{0+}^{\alpha}=I_{0+}^{2\alpha}\),
\[
z_+(t)\le L^n I_{0+}^{n\alpha}z_+(t)
\le L^n\frac{t^{n\alpha}}{\Gamma(n\alpha+1)}\|z_+\|_\infty
\longrightarrow 0\qquad(n\to\infty).
\]
Thus \(z_+=0\), i.e. \(v\le u\). ∎

Apply Lemma 3.5 with \(f(x)=-x^{-2}\) (which is locally Lipschitz and increasing on \((0,\infty)\)), \(u=m\), and \(v\) the barrier (3.9). On any compact subinterval of \([0,S_\alpha)\), both functions stay in a compact subset of \((0,\infty)\), so the lemma applies. Hence \(m(s)\ge v(s)\) for all \(s\in[0,S_\alpha)\). If the maximal positive solution ended at some \(T_{\max}<S_\alpha\), then \(m(T_{\max})=0<v(T_{\max})\), contradicting the continuity of the inequality on \([0,T_{\max}]\). Therefore
\[
s_*(\alpha)=T_{\max}\ge S_\alpha,
\tag{3.18}
\]
which is the lower bound in (2.5).

Together, (3.6) and (3.18) prove Theorem 2.1 for \(0<\alpha<1\); the endpoint \(\alpha=1\) is given by (3.7), and both bounds tend to \(1/3\). ∎

---

## 4. Numerical illustration (not part of the theorem)

For checking and illustration we record the formal power-series expansion of the normalized solution in the variable \(x=s^\alpha\). Write \(m(s)=F(x)\). Using \({}^C D_{0+}^{\alpha}s^{\alpha n}=\frac{\Gamma(\alpha n+1)}{\Gamma(\alpha(n-1)+1)}s^{\alpha(n-1)}\) for \(n\ge1\), equation (2.2) becomes
\[
\sum_{n\ge1}a_nc_nx^{n-1}
=-\left(\sum_{n\ge0}a_nx^n\right)^{-2},
\qquad
c_n=\frac{\Gamma(\alpha n+1)}{\Gamma(\alpha(n-1)+1)}.
\]
If \(F^{-2}=\sum_{n\ge0}d_nx^n\) and \(F^2=\sum_{n\ge0}b_nx^n\), then \(a_0=d_0=b_0=1\), and recursively
\[
b_k=\sum_{j=0}^k a_ja_{k-j},\qquad
d_k=-\sum_{j=1}^k b_jd_{k-j},\qquad
a_{k+1}=-\frac{d_k}{c_{k+1}}.
\tag{4.1}
\]
The first coefficients are
\[
a_1=-\frac1{\Gamma(1+\alpha)},\qquad
a_2=-\frac{2}{\Gamma(2\alpha+1)}.
\]
(For \(\alpha=1\) these give \(1-x-x^2-\cdots=(1-3x)^{1/3}\).) The recurrence (4.1) is the one used in verification. Truncating (4.1) and locating the first positive zero of \(\sum_{n=0}^N a_nx^n\) gives an upper estimate of \(x_*=s_*(\alpha)^\alpha\) that decreases to \(x_*\) as \(N\) grows. For example, at \(\alpha=0.5\), \(N=400,800,1200\) give \(x_*\approx0.19692,0.19633,0.19613\), hence \(s_*(0.5)\approx0.0384\), inside the rigorous interval
\[
\left[\left(\frac{0.5^{1.5}}{3\Gamma(1.5)}\right)^2,\,
\left(\frac{\Gamma(1.5)}{3}\right)^2\right]
=[0.017684,\ 0.087266].
\]
The power-series computation is a diagnostic only; the proof of Theorem 2.1 does not rely on it. `verify.py` reproduces these series checks and the exact bounds.

---

## 5. Scope, limitations, and what is not claimed

- **Model scope.** Equation (2.1) is a phenomenological Caputo deformation of the ideal Stefan–Boltzmann PBH mass-loss law. It is not derived from a fractional Einstein–Hilbert action or from a microscopic theory of Hawking evaporation. The constant \(A_\alpha\) for \(\alpha\ne1\) is left free.
- **Order range.** Only \(0<\alpha\le1\) is treated. The higher-order Caputo range \(1<\alpha\le2\), negative masses, non-monotone mass histories, and spin/charge/accretion effects are not considered.
- **Physical PBH applications.** The corollary gives the exact mass–lifetime scaling once \(A_\alpha\) is specified. At \(\alpha=1\) the ideal Stefan–Boltzmann normalization (1.4) is exact for a massless single-species blackbody without greybody factors; no attempt is made to include Page greybody factors, the Standard Model particle content, or observational PBH abundance constraints. No numerical bound on \(\alpha\) from PBH data is claimed.
- **Sharpness.** The two bounds (2.5) are exact at \(\alpha=1\); for \(0<\alpha<1\) they are rigorous explicit bounds, not claimed to be optimal. The true constant is bracketed and can be estimated numerically by the recurrence (4.1).
- **Prior work.** No archived theorem is re-proved; no comparison with fractional FLRW cosmology beyond the shared Caputo conventions is asserted. No literature-priority claim is made.

---

## 6. Verification record

`verify.py` performs deterministic symbolic and high-precision checks of:

1. the exact \(\alpha=1\) solution and lifetime \(s_*(1)=1/3\);
2. the scaling identity \({}^C D_{0+}^{\alpha}[m(t/T)](t)=T^{-\alpha}({}^C D_{0+}^{\alpha}m)(t/T)\) on power-function tests for fractional orders and \(\alpha=1\);
3. the coefficient inequality \(R_n\ge1\) and its exact recurrence (3.17) for a grid of \(\alpha\) and \(n\);
4. the barrier inequality through its exact series representation for representative \((\alpha,y)\);
5. the \(m^3\) differential inequality (3.2) and the endpoint estimates;
6. the ordering of bounds (2.9), the series-root bracket for \(\alpha=0.5\), and the ideal Stefan–Boltzmann \(\alpha=1\) normalization.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.
