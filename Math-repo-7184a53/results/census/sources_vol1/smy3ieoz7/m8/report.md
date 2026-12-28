# Fractional spatial order thresholds: Coulomb semiboundedness at $\alpha=1$ and exact scaling of fractional oscillators

## Scope, status, and non-claims

This report studies **stationary** (spectral) fractional Schrödinger operators on $\mathbb{R}^d$ ($d\ge 2$),
$$
T_\alpha:=(-\Delta)^{\alpha/2},\qquad
H_{\mathrm C}(\alpha;\kappa,\lambda)= \kappa\,T_\alpha-\frac{\lambda}{|x|},
\qquad
H_{\mathrm O}(\alpha,p;\kappa,g)= \kappa\,T_\alpha+g\,|x|^p ,
$$
with $\alpha,p,\kappa,g,\lambda>0$. It does not discuss fractional time derivatives or path-integral measures; those are separate directions. The purpose is to locate an exact **order threshold** for the Coulomb potential and to derive exact scaling, virial, variational and spectral-gap statements for homogeneous fractional oscillators.

The report uses three classical inputs, all identified in `references.md`: (i) the sharp fractional Hardy inequality of Herbst and Bogdan–Dyda, (ii) the KLMN form-boundedness theorem and the min–max principle, and (iii) the Weyl law for confining pseudo-differential forms. Everything else stated as a theorem, proposition, corollary or lemma below is proved here. No claim of priority or of a physical replacement for standard quantum mechanics is made; the operators are nonlocal when $\alpha\notin 2\mathbb{N}$ and are treated as mathematical self-adjoint spectral problems.

## 1. Definitions, conventions, branch choices, dimensions

We use the unitary Fourier transform
$$
\widehat f(\xi)=(2\pi)^{-d/2}\int_{\mathbb R^d}e^{-i\xi\cdot x}f(x)\,dx,
\qquad
\|f\|_2^2=\int_{\mathbb R^d}|\widehat f(\xi)|^2\,d\xi .
$$
For $\alpha>0$, the fractional Laplacian is defined by the nonnegative real Fourier multiplier
$$
\widehat{T_\alpha f}(\xi)=|\xi|^{\alpha}\widehat f(\xi),
\qquad
D(T_\alpha)=H^{\alpha}(\mathbb R^d).
$$
Since $\alpha$ is real and positive and $|\xi|^\alpha\ge 0$, there is no branch ambiguity in the symbol. The associated closed quadratic form is
$$
K_\alpha(f):=\langle f,T_\alpha f\rangle
=\int_{\mathbb R^d}|\xi|^\alpha |\widehat f(\xi)|^2\,d\xi,
\qquad f\in H^{\alpha/2}(\mathbb R^d).
$$
For $0<s<d$ define the homogeneous potential form
$$
V_s(f):=\int_{\mathbb R^d}\frac{|f(x)|^2}{|x|^s}\,dx,
\qquad
q_{\alpha,s;\kappa,\lambda}(f):=\kappa K_\alpha(f)-\lambda V_s(f).
$$
Initially the form is considered on $C_c^\infty(\mathbb R^d\setminus\{0\})$, where all integrals are finite; when it is bounded below it extends to a closed form on a suitable domain. For $p>0$,
$$
V^{(p)}(f):=\int_{\mathbb R^d}|x|^p|f(x)|^2\,dx,
\qquad
q^{\mathrm O}_{\alpha,p;\kappa,g}(f):=\kappa K_\alpha(f)+g V^{(p)}(f).
$$

**Dimensional bookkeeping.** Let $[L]$ denote length and $[E]$ energy. Then $[T_\alpha]=[L]^{-\alpha}$. To make $\kappa T_\alpha$ an energy operator, $[\kappa]=[E][L]^\alpha$; this covers the standard case $\alpha=2$, $\kappa=\hbar^2/(2m)$. The potential coefficient $\lambda$ in $-\lambda/|x|$ has $[\lambda]=[E][L]$, while $[g]=[E][L]^{-p}$ in $g|x|^p$. The fractional Hardy constant $C_{d,\alpha}$ is dimensionless because $|x|^{-\alpha}$ has the same homogeneity as $T_\alpha$. The oscillation scale
$$
c(\kappa,g):=\kappa^{p/(\alpha+p)}g^{\alpha/(\alpha+p)}
$$
has dimension $[E]$ (check: $[E]^{\frac{p+\alpha}{\alpha+p}}[L]^{\frac{\alpha p}{\alpha+p}-\frac{\alpha p}{\alpha+p}}=[E]$). In the body we keep $\kappa$ displayed where it matters and set $\kappa=1$ only where no scale is hidden.

## 2. Elementary lemmas

### Lemma 1 (dilation covariance)

For $\varepsilon>0$ define the unitary dilation
$$
(U_\varepsilon f)(x)=\varepsilon^{d/2}f(\varepsilon x).
$$
In the sense of forms on $C_c^\infty(\mathbb R^d\setminus\{0\})$,
$$
U_\varepsilon^{-1}T_\alpha U_\varepsilon=\varepsilon^\alpha T_\alpha,
\qquad
U_\varepsilon^{-1}|x|^{-s}U_\varepsilon=\varepsilon^s|x|^{-s}\quad(s>0),
\qquad
U_\varepsilon^{-1}|x|^p U_\varepsilon=\varepsilon^{-p}|x|^p\quad(p>0).
$$
Consequently, for every admissible $f$,
$$
q_{\alpha,s;\kappa,\lambda}(U_\varepsilon f)
=\kappa\varepsilon^\alpha K_\alpha(f)-\lambda\varepsilon^s V_s(f),
\tag{2.1}
$$
$$
q^{\mathrm O}_{\alpha,p;\kappa,g}(U_\varepsilon f)
=\kappa\varepsilon^\alpha K_\alpha(f)+g\varepsilon^{-p}V^{(p)}(f).
\tag{2.2}
$$

**Proof.** Since $U_\varepsilon$ is unitary and $\widehat{U_\varepsilon f}(\xi)=\varepsilon^{-d/2}\widehat f(\xi/\varepsilon)$,
$$
\widehat{T_\alpha U_\varepsilon f}(\xi)
=|\xi|^\alpha\varepsilon^{-d/2}\widehat f(\xi/\varepsilon)
=\varepsilon^\alpha \varepsilon^{-d/2}\widehat{T_\alpha f}(\xi/\varepsilon)
=\varepsilon^\alpha\widehat{U_\varepsilon T_\alpha f}(\xi).
$$
Thus $T_\alpha U_\varepsilon=\varepsilon^\alpha U_\varepsilon T_\alpha$ and $U_\varepsilon^{-1}T_\alpha U_\varepsilon=\varepsilon^\alpha T_\alpha$. For a multiplication operator,
$$
\langle U_\varepsilon f,|x|^q U_\varepsilon f\rangle
=\int_{\mathbb R^d}|f(y)|^2\,\varepsilon^{-q}|y|^q\,dy
=\varepsilon^{-q}\langle f,|x|^q f\rangle,
$$
where $y=\varepsilon x$ was used; taking $q=-s$ gives the second identity and $q=p$ the third. Substitution gives (2.1)–(2.2). $\square$

### Lemma 2 (Gaussian expectations)

For $\varepsilon>0$ let
$$
g_\varepsilon(x)=(\pi\varepsilon^2)^{-d/4}\exp\!\left(-\frac{|x|^2}{2\varepsilon^2}\right),
\qquad \|g_\varepsilon\|_2=1.
$$
For every $\alpha>0$ and every $q>-d$,
$$
K_\alpha(g_\varepsilon)=c_{d,\alpha}\,\varepsilon^{-\alpha},
\qquad c_{d,\alpha}:=\frac{\Gamma\!\left(\frac{d+\alpha}{2}\right)}{\Gamma\!\left(\frac d2\right)},
\tag{2.3}
$$
$$
\int_{\mathbb R^d}|x|^q|g_\varepsilon(x)|^2\,dx
=v_{d,q}\,\varepsilon^{q},
\qquad
v_{d,q}:=\frac{\Gamma\!\left(\frac{d+q}{2}\right)}{\Gamma\!\left(\frac d2\right)}.
\tag{2.4}
$$
In particular, with $v_d:=v_{d,-1}=\Gamma((d-1)/2)/\Gamma(d/2)$ for $d\ge2$,
$$
K_\alpha(g_\varepsilon)=c_{d,\alpha}\varepsilon^{-\alpha},
\qquad
V_1(g_\varepsilon)=v_d\,\varepsilon^{-1},
\qquad
V^{(p)}(g_\varepsilon)=v_{d,p}\,\varepsilon^p.
\tag{2.5}
$$

**Proof.** Plancherel and the Gaussian Fourier transform give
$|\widehat g_\varepsilon(\xi)|^2=(\varepsilon^2/\pi)^{d/2}e^{-\varepsilon^2|\xi|^2}$. Passing to spherical coordinates, with $\omega_d=\pi^{d/2}/\Gamma(d/2+1)$ the volume of the unit ball and $d\omega_d$ the surface area of the unit sphere,
$$
K_\alpha(g_\varepsilon)
=\frac{\varepsilon^d}{\pi^{d/2}}\,d\omega_d
\int_0^\infty r^{\alpha+d-1}e^{-\varepsilon^2r^2}\,dr
=\frac{\varepsilon^d}{\pi^{d/2}}\frac{d\omega_d}{2\varepsilon^{\alpha+d}}\Gamma\!\left(\frac{d+\alpha}{2}\right).
$$
Since $d\omega_d=2\pi^{d/2}/\Gamma(d/2)$, (2.3) follows. The same radial calculation for the position density $|g_\varepsilon(x)|^2=(\pi\varepsilon^2)^{-d/2}e^{-|x|^2/\varepsilon^2}$ gives
$$
\int |x|^q|g_\varepsilon|^2\,dx
=\frac{\varepsilon^d}{\pi^{d/2}}\,d\omega_d
\int_0^\infty r^{q+d-1}e^{-\varepsilon^2r^2}\,dr
=\frac{d\omega_d}{2\pi^{d/2}}\Gamma\!\left(\frac{d+q}{2}\right)\varepsilon^q,
$$
which is (2.4). $\square$

### Lemma 3 (classical fractional Hardy inequality and an algebraic majorant)

**(a)** For $d\ge2$ and $0<\alpha<d$, every $f\in H^{\alpha/2}(\mathbb R^d)$ satisfies
$$
K_\alpha(f)\ge C_{d,\alpha}\int_{\mathbb R^d}\frac{|f(x)|^2}{|x|^\alpha}\,dx,
\qquad
C_{d,\alpha}
:=2^\alpha\frac{\Gamma\!\left(\frac{d+\alpha}{4}\right)^2}
{\Gamma\!\left(\frac{d-\alpha}{4}\right)^2}.
\tag{2.6}
$$
The constant is sharp:
$$
C_{d,\alpha}=\inf_{0\ne f\in C_c^\infty(\mathbb R^d\setminus\{0\})}\frac{K_\alpha(f)}{V_\alpha(f)},
\tag{2.7}
$$
and for $0<\alpha<d$ the infimum is not attained by a nonzero function in $H^{\alpha/2}(\mathbb R^d)$. For $\alpha=2$, $d\ge3$, (2.6) reduces to the classical Hardy inequality with constant $((d-2)/2)^2$; for $d=3,\alpha=1$, $C_{3,1}=2/\pi$.

**(b)** If $0<s<\alpha$ and $q:=-s$, then for every $\delta>0$ and every $x\in\mathbb R^d\setminus\{0\}$,
$$
|x|^{-s}\le \delta |x|^{-\alpha}+c_{\delta,s,\alpha},
\qquad
c_{\delta,s,\alpha}
:=\frac{\alpha-s}{\alpha}\left(\frac{s}{\alpha\delta}\right)^{\frac{s}{\alpha-s}}.
\tag{2.8}
$$
**Proof of (b).** With $y=|x|^{-1}>0$ the assertion is $y^s\le \delta y^\alpha+c$. The difference $y^s-\delta y^\alpha$ tends to $-\infty$ as $y\to\infty$ (because $\alpha>s$) and to $0$ as $y\to0$; its maximum is at $y=(\frac{s}{\alpha\delta})^{1/(\alpha-s)}$. Evaluating gives the stated constant. $\square$

Part (a) is the classical theorem; a derivation via the Caffarelli–Silvestre extension and the Mellin transform is in Herbst (1977) and Bogdan–Dyda (2011); see `references.md`. We do not reprove that classical theorem here.

## 3. Main results

### Theorem 1 (scaling trichotomy for homogeneous attractive potentials)

Let $d\ge2$, $0<s<d$, $\kappa>0$, $\lambda>0$. Consider $q_{\alpha,s;\kappa,\lambda}$ on $C_c^\infty(\mathbb R^d\setminus\{0\})$.

1. **Super-critical singularity $s>\alpha$.** For every $\lambda>0$, $q_{\alpha,s;\kappa,\lambda}$ is unbounded below. Consequently there is no self-adjoint operator bounded below associated with the form $\kappa(-\Delta)^{\alpha/2}-\lambda |x|^{-s}$.

2. **Critical homogeneity $s=\alpha$** (so necessarily $0<\alpha<d$). Let $C_{d,\alpha}$ be the sharp Hardy constant (2.6). Then
   $$
   q_{\alpha,\alpha;\kappa,\lambda}(f)\ge(\kappa C_{d,\alpha}-\lambda)V_\alpha(f)\ge0
   \quad\text{if }\lambda\le\kappa C_{d,\alpha}.
   \tag{3.1}
   $$
   If $\lambda<\kappa C_{d,\alpha}$, then $q(f)>0$ for every $f\ne0$. If $\lambda>\kappa C_{d,\alpha}$, the form is unbounded below. At $\lambda=\kappa C_{d,\alpha}$, $\inf q=0$ and the infimum is not attained by any nonzero $f$; in particular there is no negative spectral value and no zero eigenvalue.

3. **Sub-critical singularity $0<s<\alpha$**, and assume in addition $\alpha<d$. For every $\lambda>0$ the form is bounded below and admits a closed extension; its self-adjoint operator has a negative Rayleigh quotient. More precisely, along the normalized Gaussians $U_\varepsilon g_1$,
   $$
   q_{\alpha,s;\kappa,\lambda}(U_\varepsilon g_1)
   =\kappa c_{d,\alpha}\varepsilon^\alpha-\lambda v_{d,-s}\varepsilon^s,
   \tag{3.2}
   $$
   whose unique minimum on $(0,\infty)$ is negative and equals
   $$
   m_{d,\alpha,s}(\kappa,\lambda)
   :=-\frac{\alpha-s}{\alpha}\,\lambda v_{d,-s}
   \left(\frac{s\lambda v_{d,-s}}{\alpha\kappa c_{d,\alpha}}\right)^{\frac{s}{\alpha-s}}<0,
   \tag{3.3}
   $$
   attained at $\varepsilon_*=\bigl(s\lambda v_{d,-s}/(\alpha\kappa c_{d,\alpha})\bigr)^{1/(\alpha-s)}$.

**Proof.**

Formula (2.1) applied to any $f\in C_c^\infty(\mathbb R^d\setminus\{0\})$ with $K_\alpha(f)V_s(f)>0$ (for example $f=g_1$) gives
$$
q_{\alpha,s;\kappa,\lambda}(U_\varepsilon f)
=\kappa K_\alpha(f)\varepsilon^\alpha-\lambda V_s(f)\varepsilon^s.
\tag{3.4}
$$
If $s>\alpha$, then as $\varepsilon\to\infty$ the negative term $-\varepsilon^s$ dominates $+\varepsilon^\alpha$, so (3.4) tends to $-\infty$; this is assertion 1.

If $s=\alpha$, (3.4) factors as $\varepsilon^\alpha(\kappa K_\alpha(f)-\lambda V_\alpha(f))$. By (2.6), $\kappa K_\alpha(f)-\lambda V_\alpha(f)\ge(\kappa C_{d,\alpha}-\lambda)V_\alpha(f)$, proving (3.1). For $\lambda<\kappa C_{d,\alpha}$ and $f\ne0$, $V_\alpha(f)>0$, so $q(f)>0$. Conversely, if $\lambda>\kappa C_{d,\alpha}$, sharpness (2.7) supplies $f$ with $\kappa K_\alpha(f)-\lambda V_\alpha(f)<0$; then (3.4) tends to $-\infty$ as $\varepsilon\to\infty$. At $\lambda=\kappa C_{d,\alpha}$, (3.1) gives nonnegativity; taking a minimizing sequence $K_\alpha(f_n)/V_\alpha(f_n)\to C_{d,\alpha}$ shows $\inf q=0$. Equality would require equality in the Hardy inequality, which is excluded by the non-attainment assertion of Lemma 3(a). This proves assertion 2.

If $0<s<\alpha<d$, inequality (2.8) with an arbitrary small $\delta>0$ gives, after integrating against $|f|^2$,
$$
V_s(f)\le \delta V_\alpha(f)+c_{\delta,s,\alpha}\|f\|_2^2
\le \frac{\delta}{C_{d,\alpha}}K_\alpha(f)+c_{\delta,s,\alpha}\|f\|_2^2.
\tag{3.5}
$$
Choose $\delta$ such that $\lambda\delta/C_{d,\alpha}\le\kappa/2$. Then
$$
q_{\alpha,s;\kappa,\lambda}(f)\ge \frac{\kappa}{2}K_\alpha(f)-\lambda c_{\delta,s,\alpha}\|f\|_2^2
\ge -\lambda c_{\delta,s,\alpha}\|f\|_2^2,
$$
so the form is bounded below. It is closed on the intersection domain of the two forms by the standard sum theorem (or by KLMN after form-boundedness with relative bound $<1$; see Reed–Simon II, Theorem X.17). Formula (3.2) follows from (2.1) and Lemma 2, and elementary differentiation gives (3.3). $\square$

### Theorem 2 (sharp spatial order threshold for the Coulomb operator)

Let $d\ge2$, $\kappa>0$, $\lambda>0$, and
$$
q_{\alpha;\kappa,\lambda}(f):=\kappa K_\alpha(f)-\lambda\int_{\mathbb R^d}\frac{|f(x)|^2}{|x|}\,dx .
$$

1. **$0<\alpha<1$ (collapse).** For every $\lambda>0$ the form is unbounded below. No semibounded self-adjoint Coulomb Hamiltonian with kinetic order $\alpha<1$ exists via this quadratic form. The Gaussian family realizes the divergence explicitly:
   $$
   q_{\alpha;\kappa,\lambda}(U_\varepsilon g_1)
   =\kappa c_{d,\alpha}\varepsilon^\alpha-\lambda v_{d,-1}\varepsilon
   \longrightarrow-\infty\qquad(\varepsilon\to\infty).
   \tag{3.6}
   $$

2. **$\alpha=1$ (critical, scale invariant).** The sharp threshold is
   $$
   \lambda_c(\kappa):=\kappa C_{d,1}
   =\kappa\,2\,\frac{\Gamma\!\left(\frac{d+1}{4}\right)^2}
   {\Gamma\!\left(\frac{d-1}{4}\right)^2}.
   \tag{3.7}
   $$
   For $0<\lambda\le\lambda_c(\kappa)$ the form is nonnegative; for $0<\lambda<\lambda_c(\kappa)$ it is strictly positive on nonzero functions; for $\lambda>\lambda_c(\kappa)$ it is unbounded below. At $\lambda=\lambda_c(\kappa)$ one has $\inf q=0$, with no nonzero minimizer and no zero eigenvalue; hence the spectrum is nonnegative and $0$ is not an eigenvalue. Since the ratio $\lambda/\kappa$ is dimensionless, the phase boundary depends only on $\lambda/\kappa$.

3. **$1<\alpha<d$ (semibounded with binding).** For every $\lambda>0$ the form $q_{\alpha;\kappa,\lambda}$ is bounded below and closed; let $H_{\mathrm C}(\alpha;\kappa,\lambda)$ be its self-adjoint operator. Then:
   - $\inf q_{\alpha;\kappa,\lambda}<0$ for every $\lambda>0$, so $H_{\mathrm C}$ has at least one negative eigenvalue;
   - the essential spectrum is $[0,\infty)$, and the spectrum in $(-\infty,0)$ consists of discrete eigenvalues of finite multiplicity;
   - the Gaussian trial functions give the explicit rigorous upper bound
     $$
     E_0(\alpha;\kappa,\lambda)
     \le
     -(\alpha-1)\kappa c_{d,\alpha}
     \left(\frac{\lambda v_{d,-1}}{\alpha\kappa c_{d,\alpha}}\right)^{\frac{\alpha}{\alpha-1}}<0.
     \tag{3.8}
     $$
   - **Exact dilation scaling.** With $\varepsilon_*=(\lambda/\kappa)^{1/(\alpha-1)}$,
     $$
     U_{\varepsilon_*}^{-1}H_{\mathrm C}(\alpha;\kappa,\lambda)U_{\varepsilon_*}
     =\kappa\Bigl(\frac{\lambda}{\kappa}\Bigr)^{\frac{\alpha}{\alpha-1}}
     \left[T_\alpha-\frac{1}{|x|}\right].
     \tag{3.9}
     $$
     Hence every eigenvalue satisfies
     $$
     E_n(\alpha;\kappa,\lambda)
     =\kappa^{-\frac{1}{\alpha-1}}\lambda^{\frac{\alpha}{\alpha-1}}
     \,E_n(\alpha;1,1).
     \tag{3.10}
     $$
   In particular, at $d=3,\alpha=2,\kappa=1$ the exact hydrogen ground state is $E_0=-1/4$ in these units, while (3.8) gives $-2/(3\pi)$; the ratio is $8/(3\pi)\approx0.849$.

**Proof.**

Assertion 1 is Theorem 1(1) with $s=1$ because $s=1>\alpha$. Assertion 2 is Theorem 1(2) with $s=\alpha=1$; here $d\ge2$ ensures $0<\alpha<d$ and $C_{d,1}$ is given by (2.6). The scale invariance follows from (2.1) with $s=\alpha=1$: $q(U_\varepsilon f)=\varepsilon(\kappa K_1(f)-\lambda V_1(f))$.

For assertion 3, take $0<s=1<\alpha<d$. Formula (3.5) with $s=1$ and $V_1$ gives form-boundedness with relative bound arbitrarily small; KLMN (or the monotone form-sum theorem in the form version) gives a lower-semibounded closed form and a self-adjoint operator. Formula (3.2) with $s=1$ is exact:
$$
q_{\alpha;\kappa,\lambda}(U_\varepsilon g_1)=\kappa c_{d,\alpha}\varepsilon^\alpha-\lambda v_{d,-1}\varepsilon,
$$
and its minimum over $\varepsilon>0$ is at $\varepsilon_*=(\lambda v_{d,-1}/(\alpha\kappa c_{d,\alpha}))^{1/(\alpha-1)}$ with value (3.8). Since this value is negative, $\inf q<0$. The essential spectrum is $[0,\infty)$. First, $[0,\infty)\subset\sigma_{\mathrm{ess}}(H_{\mathrm C})$ by the Weyl criterion: for any $E>0$, translate a fixed smooth wave packet with kinetic energy $E$ to infinity (or use a Weyl sequence of $T_\alpha$ supported in balls escaping to infinity); since $\lambda/|x|\to0$ uniformly on those balls, the translated sequence is a singular sequence for $H_{\mathrm C}$ at $E$. Conversely, $V=\lambda/|x|$ is $T_\alpha$-form compact for $\alpha>1$ and $\alpha<d$: choose $p$ with $2d/\alpha<p<2d$ and set $q=(1/2-1/p)^{-1}$ (then $q<2d/(d-\alpha)$ because $\alpha>1$); since $p<2d$, $|x|^{-1/2}\in L^p_{\mathrm{loc}}$, and the local Sobolev embedding $H^{\alpha/2}(B_R)\hookrightarrow L^q(B_R)$ is compact. By Hölder, multiplication by $|x|^{-1/2}$ is bounded from $L^q(B_R)$ to $L^2(B_R)$, so the localized form $f\mapsto\int_{B_R}|f|^2/|x|$ is compact on $H^{\alpha/2}$, while on $|x|>R$ it is bounded by $R^{-1}\|f\|_2^2$. Standard form-compact perturbation theory (Reed–Simon IV) then gives $\sigma_{\mathrm{ess}}(H_{\mathrm C})=\sigma_{\mathrm{ess}}(T_\alpha)=[0,\infty)$. Therefore the spectrum below $0$ is discrete; $\inf q<0$ and the min–max principle yield at least one negative eigenvalue. The dilation formula (3.9) follows by inserting $\varepsilon_*=(\lambda/\kappa)^{1/(\alpha-1)}$ in the two coefficients of (2.1):
$\kappa\varepsilon_*^\alpha=\lambda\varepsilon_*=:\kappa(\lambda/\kappa)^{\alpha/(\alpha-1)}$. Formula (3.10) follows from unitary equivalence. $\square$

### Theorem 3 (fractional oscillator: exact scaling, virial, variational and Weyl laws)

Let $d\ge1$, $\alpha>0$, $p>0$, $\kappa>0$, $g>0$. Consider
$$
q^{\mathrm O}_{\alpha,p;\kappa,g}(f)
=\kappa K_\alpha(f)+g\int_{\mathbb R^d}|x|^p|f(x)|^2\,dx,
\qquad
f\in H^{\alpha/2}(\mathbb R^d)\cap L^2(\mathbb R^d,|x|^p dx).
$$
The form is closed, bounded below, coercive, and has compact resolvent; hence the associated self-adjoint operator $H_{\mathrm O}(\alpha,p;\kappa,g)$ has purely discrete spectrum
$$
0<E_0(\kappa,g)\le E_1(\kappa,g)\le\cdots,\qquad E_n(\kappa,g)\to\infty,
$$
with the Courant–Fischer min–max characterization
$$
E_n(\kappa,g)
=\min_{\substack{M\subset\mathcal D,\ \dim M=n+1}}
\max_{0\ne f\in M}\frac{q^{\mathrm O}(f)}{\|f\|_2^2}.
\tag{3.11}
$$
Then:

1. **Exact scaling.** Set $c:=\kappa^{p/(\alpha+p)}g^{\alpha/(\alpha+p)}$ and
   $\varepsilon:=(g/\kappa)^{1/(\alpha+p)}$. Then
   $$
   U_\varepsilon^{-1}H_{\mathrm O}(\alpha,p;\kappa,g)U_\varepsilon
   =c\,H_{\mathrm O}(\alpha,p;1,1),
   \tag{3.12}
   $$
   and consequently
   $$
   E_n(\alpha,p;\kappa,g)=c\,E_n(\alpha,p;1,1),\qquad n=0,1,\ldots
   \tag{3.13}
   $$
   Every spectral gap scales with the same $c$, so all gap ratios are independent of $\kappa$ and $g$.

2. **Virial identity.** If $H_{\mathrm O}\psi=E\psi$ with $\|\psi\|_2=1$, then, writing $T_\kappa:=\kappa\langle\psi,T_\alpha\psi\rangle$ and $V_g:=g\int |x|^p|\psi|^2$,
   $$
   \alpha T_\kappa=pV_g,
   \qquad
   T_\kappa=\frac{p}{\alpha+p}E,
   \qquad
   V_g=\frac{\alpha}{\alpha+p}E.
   \tag{3.14}
   $$

3. **Gaussian variational bound.** Put $A:=\kappa c_{d,\alpha}$ and $B:=g v_{d,p}$. Then
   $$
   E_0(\kappa,g)
   \le \min_{\varepsilon>0}\bigl(A\varepsilon^\alpha+B\varepsilon^{-p}\bigr)
   =\frac{\alpha+p}{p}
   A\left(\frac{pB}{\alpha A}\right)^{\frac{\alpha}{\alpha+p}}
   =(\alpha+p)\alpha^{-\frac{\alpha}{\alpha+p}}p^{-\frac{p}{\alpha+p}}
   A^{\frac{p}{\alpha+p}}B^{\frac{\alpha}{\alpha+p}}.
   \tag{3.15}
   $$
   For $\alpha=p=2$ this bound is exact and gives $E_0(\kappa,g)=\sqrt{\kappa g}$ in $d=1$; more generally for $\alpha=p=2$ in $d$ dimensions,
   $$
   E_n(\kappa,g)=\sqrt{\kappa g}\sum_{j=1}^d(2n_j+1),
   \qquad (n_1,\ldots,n_d)\in\mathbb N_0^d.
   \tag{3.16}
   $$

4. **Weyl asymptotics with exact constant.** Let $N_{\kappa,g}(E):=\#\{n:E_n(\kappa,g)\le E\}$ and
   $$
   \omega_d:=\frac{\pi^{d/2}}{\Gamma(d/2+1)},\qquad
   I_{d,\alpha,p}:=\omega_d^2\,
   \frac{\Gamma\!\left(1+\frac d\alpha\right)\Gamma\!\left(1+\frac dp\right)}
   {\Gamma\!\left(1+\frac d\alpha+\frac dp\right)}.
   $$
   Then
   $$
   N_{\kappa,g}(E)\sim
   \frac{I_{d,\alpha,p}}{(2\pi)^d}\,
   \left(\frac{E}{\kappa}\right)^{d/\alpha}
   \left(\frac{E}{g}\right)^{d/p}
   \qquad(E\to\infty).
   \tag{3.17}
   $$
   Equivalently, if $\mu_n$ are the eigenvalues for $\kappa=g=1$, then $\mu_n\sim
   \bigl(n(2\pi)^d/I_{d,\alpha,p}\bigr)^{\frac{\alpha p}{d(\alpha+p)}}$.

5. **Continuity in order and the standard limit.** On $\alpha\in(0,\infty)$ with fixed $p,\kappa,g>0$, each eigenvalue $E_n(\alpha,p;\kappa,g)$ is continuous in $\alpha$. At $\alpha=2$ and $p=2$ the operator is the ordinary Schrödinger harmonic oscillator, and (3.16) is the standard spectrum. In particular, for $d=1$,
   $$
   \lim_{\alpha\to2^-}E_n(\alpha,2;\kappa,g)=\sqrt{\kappa g}(2n+1).
   \tag{3.18}
   $$

**Proof.**

The closedness and compactness follow because $q^{\mathrm O}$ is the sum of the closed form $K_\alpha$ and the nonnegative form of a confining potential growing at infinity; the embedding of the form domain into $L^2$ is compact by the standard Rellich–Kondrachov argument with weight $|x|^p$. The min–max formula (3.11) is the usual Courant–Fischer principle.

For (3.12), formula (2.2) gives $U_\varepsilon^{-1}H_{\mathrm O}(\kappa,g)U_\varepsilon=\kappa\varepsilon^\alpha T_\alpha+g\varepsilon^{-p}|x|^p$; choosing $\varepsilon=(g/\kappa)^{1/(\alpha+p)}$ makes the two coefficients equal to
$$
\kappa\varepsilon^\alpha
=\kappa\Bigl(\frac g\kappa\Bigr)^{\frac{\alpha}{\alpha+p}}
=\kappa^{\frac{p}{\alpha+p}}g^{\frac{\alpha}{\alpha+p}}
=g\varepsilon^{-p},
$$
which proves (3.12) and therefore (3.13).

For (3.14), let $\psi$ be a normalized eigenfunction. Define, for $\varepsilon>0$,
$$
F(\varepsilon):=\langle U_\varepsilon\psi,H_{\mathrm O}U_\varepsilon\psi\rangle
=\kappa\varepsilon^\alpha T_\kappa^{0}+g\varepsilon^{-p}V_g^{0},
$$
where $T_\kappa^{0}:=\kappa\langle\psi,T_\alpha\psi\rangle$ and $V_g^{0}:=g\int|x|^p|\psi|^2$. Since $H_{\mathrm O}\psi=E\psi$ and $\psi$ is a critical point of the Rayleigh quotient, $F'(1)=0$ (equivalently, differentiate the quadratic form and use that $\psi$ lies in the operator domain; the dilation is a differentiable unitary group). Now
$$
F'(1)=\alpha\kappa\langle\psi,T_\alpha\psi\rangle-pg\int|x|^p|\psi|^2=\alpha T_\kappa-pV_g,
$$
which proves the first identity. Adding $E=T_\kappa+V_g$ gives the other two.

For (3.15), evaluate the form on $U_\varepsilon g_1$ using (2.2) and Lemma 2:
$$
q^{\mathrm O}(U_\varepsilon g_1)=A\varepsilon^\alpha+B\varepsilon^{-p}.
$$
Minimization over $\varepsilon>0$ gives $\varepsilon^{(\alpha+p)}=pB/(\alpha A)$ and the stated value. For $\alpha=p=2$, $c_{d,2}=v_{d,2}=d/2$; in $d=1$ this gives $A=\kappa/2$, $B=g/2$ and minimum $\sqrt{\kappa g}$, while in $d$ dimensions it gives $A=\kappa d/2$, $B=g d/2$ and the exact ground value $d\sqrt{\kappa g}$. In $d$ dimensions the ordinary oscillator separates into $d$ one-dimensional oscillators and gives (3.16).

For the Weyl law, for $\kappa=g=1$ the classical phase-space volume is
$$
\begin{aligned}
\int_{\mathbb R^{2d}}\mathbf 1_{\{|\xi|^\alpha+|x|^p\le E\}}\,dx\,d\xi
&=E^{\frac d\alpha+\frac dp}\int_{|v|^\alpha+|u|^p\le1}du\,dv\\
&=E^{\frac d\alpha+\frac dp}\int_{|v|\le1}\omega_d(1-|v|^\alpha)^{d/p}\,dv\\
&=\frac{d\omega_d^2}{\alpha}
\int_0^1 t^{\frac d\alpha-1}(1-t)^{\frac dp}\,dt\,
E^{\frac d\alpha+\frac dp}\\
&=\omega_d^2\,
\frac{\Gamma(1+\frac d\alpha)\Gamma(1+\frac dp)}
{\Gamma(1+\frac d\alpha+\frac dp)}
E^{\frac d\alpha+\frac dp}.
\end{aligned}
$$
Dividing by $(2\pi)^d$ gives Weyl's constant for $\kappa=g=1$. For general $\kappa,g$ the exact scaling (3.13) changes the energy scale by $c$; equivalently, the phase-space computation gives the factors $(E/\kappa)^{d/\alpha}(E/g)^{d/p}$, yielding (3.17). The Weyl law itself is the standard pseudodifferential Weyl law for the confining symbol $\kappa|\xi|^\alpha+g|x|^p$ (see references).

For continuity in $\alpha$, fix $0<\alpha_0<\infty$ and restrict to $\alpha$ in a compact subinterval of $(0,\infty)$. For every fixed $f\in C_c^\infty(\mathbb R^d)$,
$$
K_\alpha(f)=\int|\xi|^\alpha|\widehat f(\xi)|^2\,d\xi
\longrightarrow K_{\alpha_0}(f)
$$
by dominated convergence, and on a compact $\alpha$-interval the symbols are uniformly bounded by $|\xi|^{\alpha_1}+|\xi|^{\alpha_2}\in L^1(|\widehat f|^2d\xi)$. Uniform coercivity and compactness then imply convergence of the min–max values, hence $E_n(\alpha,p;\kappa,g)\to E_n(\alpha_0,p;\kappa,g)$. At $\alpha=2,p=2$, the operator is the ordinary harmonic oscillator; (3.16) and continuity give (3.18). $\square$

## 4. Counterexamples and interpretation of the threshold

The order threshold $\alpha=1$ in Theorem 2 is an exact phase boundary for the **Coulomb form**, not a claim about all potentials:

* For $\alpha<1$ the singularity $|x|^{-1}$ dominates the kinetic form at short distances along concentrated Gaussians; (3.6) is an explicit unbounded-below sequence. In ordinary Schrödinger language this is the fractional analogue of fall-to-the-centre.
* At $\alpha=1$ kinetic and Coulomb terms have the same homogeneity; the quadratic form is scale invariant and its sign is determined by the dimensionless ratio $\lambda/\kappa$ against the sharp Hardy constant (3.7). At the critical coupling the bottom of the form is $0$ but is not an eigenvalue, a criticality phenomenon.
* For $1<\alpha<d$ the kinetic term dominates at short distances, while the potential is still long-range enough to produce a negative eigenvalue for every $\lambda>0$; this is proved without any guess about the exact eigenvalue by the Gaussian scaling family and form-boundedness. The exact hydrogen case $\alpha=2,d=3$ gives $-1/4$, while the Gaussian bound (3.8) gives $-2/(3\pi)$; both scale as $\lambda^2/\kappa$, as required by (3.10).

For the oscillator there is no order threshold for existence or discreteness: for every $\alpha,p>0$ the confining potential produces compact resolvent. Fractional calculus enters through the exact homogeneity exponent $c=\kappa^{p/(\alpha+p)}g^{\alpha/(\alpha+p)}$ and through the Weyl phase-space constant; this is a case where a fractional power is a consistent self-adjoint spatial generator, in contrast to time-fractional replacements of $i\partial_t$.

## 5. Numerical verification

The script `verification.py` implements independent numerical checks; its saved output is `verification_output.txt`. It verifies:

1. **Hardy constants.** The formula $C_{d,1}=2\Gamma((d+1)/4)^2/\Gamma((d-1)/4)^2$ gives $C_{2,1}\approx0.228473$, $C_{3,1}=2/\pi\approx0.636620$, $C_{4,1}\approx1.094220$; at $\alpha=2$ it reproduces $((d-2)/2)^2$. For $d=3$ a generalized eigenvalue computation in a Gaussian basis gives upper bounds decreasing from about $0.697$ to about $0.692$ (finite basis), all above the sharp value $2/\pi$, consistent with (2.6) and with slow approximation of the singular near-extremizer.
2. **Gaussian formulas.** Direct quadrature and the closed forms (2.3)–(2.5) agree to machine precision for several $d,\alpha,\varepsilon$.
3. **Scaling trichotomy.** For $d=3,\kappa=\lambda=1$, evaluating (3.6) for $\alpha=0.5,0.8$ shows $q(U_\varepsilon g_1)\to-\infty$ as $\varepsilon$ increases. At $\alpha=1$, for a $d=3$ Gaussian $K_1(g_1)/V_1(g_1)=(d-1)/2=1$; so at $\lambda=\kappa=1$ the Gaussian gives zero identically, while $\lambda=0.5<\kappa C_{3,1}$ gives a positive linear function of $\varepsilon$ and $\lambda=2>\kappa C_{3,1}$ gives a negative linear function (the negative direction can also be seen by non-Gaussian near-extremizers of the Hardy quotient). For $\alpha=1.5,2$ the minimum (3.8) is negative and matches direct minimization; at $\alpha=2,d=3$ it gives $-2/(3\pi)$ versus exact $-1/4$.
4. **Fractional oscillator scaling and virial.** A Fourier-grid discretization (Hermitian matrix, $N=400$–$600$, periodic box $L=16$–$20$) reproduces the exact $\alpha=2$ eigenvalues $2n+1$ to $10^{-13}$; for $\alpha=1.5,p=2$, changing $(\kappa,g)$ from $(1,1)$ to $(2,3)$ multiplies the first five eigenvalues by the predicted $c=2.3795656$ to about $10^{-4}$ (discretization error). The numerically computed kinetic and potential expectations satisfy $\alpha T_\kappa=pV_g$ to about $10^{-3}$.
5. **Weyl law.** Counting the lowest eigenvalues on the Fourier grid for $(\alpha,p)=(1.5,2),(1,2),(2,2),(1.5,1.5)$ gives ratios $N(E)/[\text{formula (3.17)}]$ within a few percent for $E=10$–$30$.
6. **Limit $\alpha\to2^-$.** For $p=2,\kappa=g=1$, the first five eigenvalues approach $1,3,5,7,9$; the deviations at $\alpha=1.99$ are below $0.041$ for the fifth level and decrease steadily.

The numerical results are checks, not proofs; all sharp constants and identities used in the proofs are exact.

## 6. Dimensional and branch consistency summary

| object | definition | dimension | branch / domain |
|---|---|---|---|
| $T_\alpha$ | multiplier $|\xi|^\alpha$ | $[L]^{-\alpha}$ | $\alpha>0$ real, no branch cut; $D(T_\alpha)=H^\alpha$ |
| $\kappa T_\alpha$ | kinetic term | $[E]$ | $[\kappa]=[E][L]^\alpha$ |
| $-\lambda/|x|$ | Coulomb term | $[E]$ | $[\lambda]=[E][L]$; form initially on $C_c^\infty(\mathbb R^d\setminus\{0\})$ |
| $g|x|^p$ | confining term | $[E]$ | $[g]=[E][L]^{-p}$; form domain $H^{\alpha/2}\cap L^2(|x|^p)$ |
| $C_{d,\alpha}$ | Hardy constant | dimensionless | $0<\alpha<d$; principal real $|\xi|^\alpha$ |
| $c(\kappa,g)$ | oscillator energy scale | $[E]$ | formula (3.13) |

For the Coulomb threshold at $\alpha=1$, $\lambda/\kappa$ is dimensionless, so the critical line $\lambda=\kappa C_{d,1}$ has no hidden unit dependence. For $\alpha>1$ the natural length $\ell=(\kappa/\lambda)^{1/(\alpha-1)}$ and energy $\kappa\ell^{-\alpha}=\kappa^{-1/(\alpha-1)}\lambda^{\alpha/(\alpha-1)}$ restore the standard hydrogen scaling at $\alpha=2$: $\ell=\kappa/\lambda$, $E\sim\lambda^2/\kappa$.

## 7. Open points

1. **Exact spectra for fractional oscillators.** For $\alpha\ne2$ or $p\ne2$ no closed-form eigenvalues are derived here; Theorem 3 reduces the two-parameter family to the single shape $\kappa=g=1$ exactly, but does not solve it. Whether any $(\alpha,p)\ne(2,2)$ is exactly solvable is not addressed.
2. **Critical Coulomb operator at $\alpha=1$.** We proved nonnegativity and non-attainment of the form bottom at $\lambda=\kappa C_{d,1}$, but the finer spectral type (zero resonance, resolvent behavior at $0$) is not analyzed here.
3. **Boundary exponents $\alpha\ge d$.** Theorem 1(3) and Theorem 2(3) assume $\alpha<d$; the cases $\alpha\ge d$ require Sobolev-embedding boundary arguments and are left aside.
4. **Order limit $\alpha\to0^+$.** The spectral map is continuous on $(0,\infty)$ and has the ordinary oscillator limit at $\alpha=2$, but the formal limit $T_0=I$ does not commute with the confining potential: as $\alpha\downarrow0$, the kinetic multiplier tends pointwise to $1$ away from $\xi=0$ while low-frequency modes create a boundary layer. Numerical experiments (not included as a theorem) show eigenvalues approaching a clustered regime near $\kappa$ rather than the spectrum of $\kappa I+g|x|^p$; a rigorous asymptotic analysis is an open point.
5. **Physical scope.** No assertion is made that either model replaces the Schrödinger equation; the analysis concerns self-adjointness, spectra, scaling and variational identities of spatial fractional operators.

## References

See `references.md` for the separation between classical inputs and results derived in this report.
