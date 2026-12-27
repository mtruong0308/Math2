# Fractional Gregory–Laflamme threshold of a Kaluza–Klein black string on a spectral fractional circle

**Member:** m4 (direction d4)  
**Swarm:** `smy59k4c7`  
**Working directory:** `.ultramath/smy59k4c7/m4/`  
**Status:** new theorem, proved modulo the explicitly stated archived classical Gregory–Laflamme input (H_GL); deterministic verification in `verify.py` / `verify_output.txt`.

---

## 0. Status at a glance

| Item | Content |
|---|---|
| **Archived input used** | The classical Gregory–Laflamme (GL) critical wavenumber $k_c(D)$ of the uniform Schwarzschild–Tangherlini black string (archived in `results/kk_findings/d2_gl_black_strings/`), and the standard GL criterion that a transverse Fourier mode of squared wavenumber $\lambda=k^2>0$ is unstable iff $0<\lambda<k_c(D)^2/r_h^2$. |
| **New mathematical input** | Lemma 1: on a circle the periodized integral fractional Laplacian coincides with the spectral fractional Laplacian; Lemma 2: spectrum, scale covariance and limits of the dimensionful fractional circle operator $A_s$; Theorems 1–2: sharp fractional GL threshold, exact count of unstable modes, phase diagram in $(s,L)$, critical exponent, and limits; Proposition 1: obstruction for the one-sided (Grünwald–Letnikov) fractional derivative. |
| **Main new result** | Replacing the internal-circle Laplacian in the linearized GL pencil by $A_s=\ell^{2s-2}(-\Delta_L)^s$ gives the exact instability criterion $L>L_c(s;D,\ell)$, with $L_c(s;D,\ell)=2\pi\ell\,(\ell k_c(D)/r_h)^{-1/s}$, the exact unstable-mode count $N_s=\lceil x\,\varkappa^{1/s}\rceil-1$ ($x=L/(2\pi\ell)$, $\varkappa=\ell k_c(D)/r_h$), and an explicit critical exponent $s_*=-\ln\varkappa/\ln x$. For the canonical scale $\ell=r_h$, the archived values give $k_c(5)<1$ and $k_c(D)>1$ for every tabulated $D\ge6$, producing a sharp dimensionality dichotomy. |
| **Not claimed** | A covariant nonlocal gravitational action, growth rates, nonlinear evolution, thermodynamics, a re-derivation of the classical $k_c(D)$ values, or any literature-priority claim. |

---

## 1. Setup and archived classical input

### 1.1 The classical uniform black string and the GL threshold

We use the conventions of the archived chapter `results/kk_findings/d2_gl_black_strings/report.md`. In $D\ge5$ spacetime dimensions let $p:=D-4\ge1$. The uniform Schwarzschild–Tangherlini black string on a circle of circumference $L$ is

$$
ds^2=-f(r)\,dt^2+\frac{dr^2}{f(r)}+dz^2+r^2d\Omega^2_{D-3},
\qquad
f(r)=1-\left(\frac{r_h}{r}\right)^p,
\qquad z\sim z+L .
\tag{1.1}
$$

Its static, $SO(D-3)$-invariant linearized perturbations with longitudinal dependence $e^{ikz}$ reduce in Gubser gauge to a linear ODE system in the radial variable $y=r/r_h$ (archived eqs. (7)–(10) of the $d2$ chapter). The longitudinal variable enters the archived system only through $k^2$. The archived chapter defines the dimensionless critical wavenumber $k_c(D)$ as the unique positive value of $k$ at which a solution regular at the horizon and decaying at infinity exists, and computes it to 13-digit precision for $D=5,\dots,14$ (and further dimensions up to $D=34$), matching the 14-digit pseudospectral anchors of Kalisch–Ansorg at $D=5,6$.

We collect the classical input in the following explicit form.

**Archived classical input (H_GL).** For each $D\ge5$ there is a number $k_c(D)>0$, the classical GL critical wavenumber in units $r_h=1$, with the following property. For the classical translation-invariant linearized perturbation problem (1.1), a Fourier mode $e^{ikz}$ of real wavenumber $k>0$ is

$$
\text{unstable if }\;0<k<\frac{k_c(D)}{r_h},\qquad
\text{marginal if }\;k=\frac{k_c(D)}{r_h},\qquad
\text{stable if }\;k>\frac{k_c(D)}{r_h}.
\tag{1.2}
$$

Equivalently, with $\lambda:=k^2>0$ and

$$
\kappa_D:=\frac{k_c(D)^2}{r_h^2}>0,
\tag{1.3}
$$

the mode with $\lambda=k^2>0$ is unstable iff $0<\lambda<\kappa_D$, marginal at $\lambda=\kappa_D$, and stable for $\lambda>\kappa_D$.

The values used in this report (taken from the archived JSON `outputs/gl_threshold_results.json`, full precision) are:

$$
\begin{array}{c|cccccccccc}
D&5&6&7&8&9&10&11&12&13&14\\ \hline
k_c(D)&
0.876160402033623&
1.268916257451107&
1.580756325679916&
1.848617152988024&
2.087145358595956&
2.304129514891321&
2.504372967923188&
2.691113831016709&
2.866667939293481&
3.032762793154513
\end{array}
\tag{1.4}
$$

The archived report also tabulates $k_c(D)$ for $D=15,\dots,27,29,34$; in the whole tabulated range $k_c(5)<1$ and $k_c(D)>1$ for every $D\ge6$, and $k_c(D)$ is strictly increasing in $D$. The report's scope statement is explicit: $k_c(D)$ is the linear static threshold; nonlinear evolution, growth rates, higher-curvature corrections and uniqueness questions are not addressed there. We do not re-derive (H_GL); it is the archived input to the new theorem below.

### 1.2 The fractional internal operator

Let $\mathbb S^1_L:=\mathbb R/L\mathbb Z$ be a circle of circumference $L$, and let $-\Delta_L=-\partial_z^2$ be the positive Laplace operator on $\mathbb S^1_L$. Its orthonormal Fourier modes

$$
e_n(z):=L^{-1/2}e^{\,2\pi i n z/L},\qquad n\in\mathbb Z,
\tag{1.5}
$$

satisfy $-\Delta_L e_n=(2\pi n/L)^2 e_n$.

For fractional order $s>0$, the **spectral fractional Laplacian** is defined by the functional calculus

$$
(-\Delta_L)^s e_n=\left(\frac{2\pi n}{L}\right)^{2s}e_n,\qquad n\in\mathbb Z,
\tag{1.6}
$$

with $0^s:=0$ for $n=0$. To give this operator the dimension of $-\partial_z^2$ (inverse length squared), we introduce a reference length $\ell>0$ and define the dimensionful fractional circle operator

$$
A_s:=A_s(\ell,L):=\ell^{\,2s-2}(-\Delta_L)^s .
\tag{1.7}
$$

Its eigenvalues are

$$
\lambda_0=0,\qquad
\lambda_n(s)=\lambda_{-n}(s):=\ell^{\,2s-2}\left(\frac{2\pi n}{L}\right)^{2s},
\qquad n=1,2,\dots,
\tag{1.8}
$$

with eigenfunctions $e_n$. The canonical choice used for numerical tables and physical interpretation is $\ell=r_h$.

**Lemma 1 (the periodic integral fractional Laplacian equals the spectral one).** Let $0<s<1$ and $L>0$. Define the periodic kernel

$$
K_{s,L}(t):=\sum_{m\in\mathbb Z}|t+mL|^{-1-2s},
\qquad t\in\mathbb R\setminus L\mathbb Z,
\tag{1.9}
$$

and let

$$
C_{1,s}:=\frac{4^s\,\Gamma(\frac12+s)}{\sqrt\pi\,|\Gamma(-s)|}
=\frac{\Gamma(1+2s)\sin(\pi s)}{\pi}.
\tag{1.10}
$$

Then for every $f\in C^\infty(\mathbb S^1_L)$,

$$
\mathcal L_{s,L}f(x)
:=
C_{1,s}\,\operatorname{PV}\int_0^L [f(x)-f(y)]\,K_{s,L}(x-y)\,dy
=
(-\Delta_L)^s f(x).
\tag{1.11}
$$

*Proof.* The two normalizations in (1.10) coincide by the duplication formula $\Gamma(1+2s)=2^{2s}\pi^{-1/2}\Gamma(\frac12+s)\Gamma(s+1)$ and the reflection formula $\Gamma(s)\Gamma(1-s)=\pi/\sin(\pi s)$, together with $|\Gamma(-s)|=\Gamma(1-s)/s$:

$$
\frac{\Gamma(1+2s)\sin(\pi s)}{\pi}
=\frac{2^{2s}\Gamma(\frac12+s)\Gamma(s+1)}{\sqrt\pi\,\Gamma(s)\Gamma(1-s)}
=\frac{4^s s\,\Gamma(\frac12+s)}{\sqrt\pi\,\Gamma(1-s)}
=\frac{4^s\Gamma(\frac12+s)}{\sqrt\pi\,|\Gamma(-s)|}.
$$

The kernel series converges absolutely for $t\notin L\mathbb Z$ because $1+2s>1$.

It suffices to test (1.11) on Fourier modes $f=e^{ikz}$ with $k=2\pi n/L$. Periodizing the integration variable (using $e^{ik(z-t-mL)}=e^{ik(z-t)}$ because $e^{-ikmL}=1$ for integer $n$) gives

$$
\mathcal L_{s,L}e^{ikz}
=C_{1,s}e^{ikz}\int_{\mathbb R}\bigl(1-e^{-ikt}\bigr)|t|^{-1-2s}\,dt
=C_{1,s}e^{ikz}\int_{\mathbb R}\bigl(1-\cos(kt)\bigr)|t|^{-1-2s}\,dt,
$$

since the imaginary part is odd. Put

$$
I(k):=\int_{\mathbb R}\bigl(1-\cos(kt)\bigr)|t|^{-1-2s}\,dt
=2\int_0^\infty (1-\cos kt)\,t^{-1-2s}\,dt.
\tag{1.12}
$$

For $0<s<1$ both boundary terms below vanish: as $t\downarrow0$, $(1-\cos kt)t^{-2s}=O(t^{2-2s})\to0$ because $s<1$, and as $t\to\infty$ it is $O(t^{-2s})\to0$ because $s>0$. Integration by parts with $dv=t^{-1-2s}dt$ gives

$$
I(k)=\frac{k}{s}\int_0^\infty \sin(kt)\,t^{-2s}\,dt.
\tag{1.13}
$$

The standard Fourier integral $\int_0^\infty\sin(kt)t^{-2s}dt=\Gamma(1-2s)\cos(\pi s)\,k^{2s-1}$ (valid for $0<s<1$ by analytic continuation in $s$ of the convergent integral for $0<s<\frac12$) yields

$$
I(k)=\frac{\Gamma(1-2s)\cos(\pi s)}{s}\,|k|^{2s}.
$$

Using $\Gamma(1-2s)\Gamma(2s)=\pi/\sin(2\pi s)=\pi/(2\sin(\pi s)\cos(\pi s))$ and $\Gamma(1+2s)=2s\Gamma(2s)$,

$$
I(k)=\frac{\pi}{\Gamma(1+2s)\sin(\pi s)}\,|k|^{2s}
=\frac{|k|^{2s}}{C_{1,s}}.
$$

Thus $\mathcal L_{s,L}e^{ikz}=|k|^{2s}e^{ikz}=(-\Delta_L)^s e^{ikz}$. Both operators are diagonal in the complete Fourier basis with the same eigenvalues, hence they agree on $L^2(\mathbb S^1_L)$. $\square$

**Remark 1.1.** Lemma 1 is the sense in which $A_s(\ell,L)$ is *the* fractional Laplacian on the circle: on a closed one-dimensional manifold there is no boundary layer distinguishing the integral (restricted) and spectral definitions; they differ only by the dimensional factor $\ell^{2s-2}$. For $s=1$, $A_1=-\partial_z^2$. For $s>1$, (1.7) is defined spectrally (equivalently as a power of $A_1$).

**Lemma 2 (spectral properties of $A_s$).** Fix $L>0$, $\ell>0$, $s>0$ and let $A_s=A_s(\ell,L)$.

1. $A_s$ is a densely defined, nonnegative, self-adjoint operator on $L^2(\mathbb S^1_L)$ with compact resolvent, domain $H^{2s}(\mathbb S^1_L)$, simple kernel spanned by constants, and eigenvalues (1.8); the positive eigenvalues are strictly increasing in $n$.
2. $A_1=-\partial_z^2$ and $A_s=\ell^{2s-2}A_s(\ell=1,L)$; equivalently $\lambda_n(s;\ell)=\ell^{2s-2}\lambda_n(s;1)$.
3. For each fixed $n\ge1$,
$$
\frac{d}{ds}\log\lambda_n(s)
=2\log\frac{2\pi n\ell}{L};
\tag{1.14}
$$
hence $\lambda_n(s)$ is strictly increasing in $s$ if $2\pi n\ell>L$, strictly decreasing if $2\pi n\ell<L$, and constant equal to $\ell^{-2}$ if $2\pi n\ell=L$.
4. Fixed-mode limits:
$$
\lim_{s\to0^+}\lambda_n(s)=\ell^{-2}\quad(n\ge1),\qquad
\lim_{s\to\infty}\lambda_n(s)=
\begin{cases}
0,&2\pi n\ell<L,\\
\ell^{-2},&2\pi n\ell=L,\\
+\infty,&2\pi n\ell>L.
\end{cases}
\tag{1.15}
$$
5. For every $s>0$, $\lambda_n(s)\to+\infty$ as $n\to\infty$; in particular only finitely many modes can satisfy $\lambda_n(s)<\kappa_D$.

*Proof.* (1) The spectrum of $-\Delta_L$ on the compact circle is discrete with eigenvalues $(2\pi n/L)^2\ge0$ and a complete orthonormal eigenbasis (1.5). The functional calculus for a nonnegative self-adjoint operator defines $(-\Delta_L)^s$ as multiplication by $(2\pi n/L)^{2s}$, giving a nonnegative self-adjoint operator with compact resolvent; multiplication by the positive constant $\ell^{2s-2}$ preserves these properties. The domain is the Sobolev space $H^{2s}(\mathbb S^1_L)$. The kernel is the eigenspace $n=0$. (2) is immediate from (1.6)–(1.7). (3) Differentiate $\log\lambda_n(s)=(2s-2)\log\ell+2s\log(2\pi n/L)$. (4) Take the corresponding limits in the same formula. (5) For fixed $s>0$, $\lambda_n(s)\asymp n^{2s}\to\infty$. $\square$

---

## 2. The fractional GL model and its sharp threshold

### 2.1 Definition of the fractional spectral model

The archived Gubser-gauge linearized system for static $SO(D-3)$-invariant perturbations contains the longitudinal wavenumber only in the combination $k^2$ (archived equations (8): the terms $k^2a$, $k^2(a+b+(p+1)c)$, $k^2 b$, $k^2y^2c$). The same is true for the time-dependent linearized pencil, which is even in $k$. We define the **fractional spectral GL model** by replacing the internal-circle operator $-\partial_z^2$ in that linearized perturbation pencil by $A_s(\ell,L)$. Thus on a Fourier mode $e_n$ the classical parameter $\lambda=k^2$ is replaced by

$$
\lambda\longmapsto \lambda_n(s)=\ell^{2s-2}\left(\frac{2\pi n}{L}\right)^{2s}.
\tag{2.1}
$$

At $s=1$ and $\ell$ arbitrary (in particular $\ell=r_h$), $\lambda_n(1)=(2\pi n/L)^2$ and the classical problem is recovered exactly.

By the archived criterion (H_GL), the fractional mode $n\ge1$ is unstable, marginal, or stable according to whether $\lambda_n(s)$ is smaller than, equal to, or larger than $\kappa_D=k_c(D)^2/r_h^2$. The uniform string is unstable iff at least one $n\ge1$ is unstable.

It is convenient to introduce the dimensionless variables

$$
x:=\frac{L}{2\pi\ell}>0,\qquad
c:=\frac{\ell}{r_h}>0,\qquad
\varkappa:=c\,k_c(D)=\frac{\ell\,k_c(D)}{r_h}>0.
\tag{2.2}
$$

Then

$$
\frac{\lambda_n(s)}{\kappa_D}
=
\left(\frac{n}{x}\right)^{2s}\frac{1}{\varkappa^2},
\tag{2.3}
$$

so that, since all quantities are positive,

$$
\boxed{\ \text{mode }n\text{ unstable}\iff
\lambda_n(s)<\kappa_D\iff
\left(\frac{n}{x}\right)^s<\varkappa\iff
n<x\,\varkappa^{1/s}.\ }
\tag{2.4}
$$

Equivalently, define the **fractional effective wavenumber** of mode $n$

$$
k_s^{(n)}(L):=\sqrt{\lambda_n(s)}
=\ell^{s-1}\left(\frac{2\pi n}{L}\right)^s
=\ell^{-1}\left(\frac{n}{x}\right)^s
\qquad(\text{dimension length}^{-1}).
\tag{2.5}
$$

Then (2.4) reads $k_s^{(n)}(L)<k_c(D)/r_h$. For $n=1$ we write $k_s(L):=k_s^{(1)}(L)=\ell^{s-1}(2\pi/L)^s$; at $s=1$, $k_1(L)=2\pi/L$ is the ordinary fundamental wavenumber. The marginal (critical) value of the fundamental fractional effective wavenumber at given $(s,L)$ is therefore $k_s(L)$, and the equality $k_s(L)=k_c(D)/r_h$ is solved for the critical circumference in Theorem 1 below. In the canonical scale $\ell=r_h$, $k_s^{(n)}(L)=r_h^{-1}(2\pi n r_h/L)^s$.

**Remark 2.1 (scale dependence).** For $s=1$, $\lambda_n(1)=(2\pi n/L)^2$ is independent of $\ell$ and (2.4) is the classical statement. For $s\ne1$, the reference scale $\ell$ is part of the definition of a dimensionful fractional operator: $\ell$ converts the length$^{-2s}$ spectral eigenvalue into length$^{-2}$. The canonical choice $\ell=r_h$ uses the horizon curvature scale; all formulas are given for general $\ell$ so that the dependence is explicit. See §6.

### 2.2 Theorem 1: exact threshold and exact unstable-mode count

**Theorem 1 (sharp fractional GL threshold).** Fix $D\ge5$, $s>0$, $\ell>0$, $L>0$, and assume the archived input (H_GL). In the fractional spectral GL model (2.1):

1. **Exact marginal circumference.** Define
$$
L_c(s;D,\ell):=2\pi\ell\,\varkappa^{-1/s}
=2\pi r_h\,c^{\,1-1/s}k_c(D)^{-1/s}
=2\pi\ell\left(\frac{\ell\,k_c(D)}{r_h}\right)^{-1/s}.
\tag{2.6}
$$
In particular, for the canonical scale $\ell=r_h$,
$$
L_c(s;D,r_h)=\frac{2\pi r_h}{k_c(D)^{1/s}}.
\tag{2.7}
$$
2. **Sharp instability criterion.** The uniform string is GL-unstable iff
$$
L>L_c(s;D,\ell)
\quad\Longleftrightarrow\quad
x\,\varkappa^{1/s}>1
\quad\Longleftrightarrow\quad
k_s(L)<\frac{k_c(D)}{r_h},
\tag{2.8}
$$
where $k_s(L)=\ell^{s-1}(2\pi/L)^s$. At $L=L_c$ the fundamental mode $n=1$ is marginal ($\lambda_1=\kappa_D$) and every mode $n\ge2$ is stable; for $L<L_c$ all modes are stable.
3. **Exact number of unstable modes.** For every $L>0$,
$$
N_s(L,D,\ell)
:=\#\left\{n\in\mathbb N_{\ge1}:\lambda_n(s)<\kappa_D\right\}
=
\left\lceil \frac{L}{L_c(s;D,\ell)}\right\rceil-1
=
\left\lceil x\,\varkappa^{1/s}\right\rceil-1 .
\tag{2.9}
$$
In particular $N_s=0$ iff $L\le L_c(s)$; at $L=L_c$ one has $N_s=0$ and a single marginal mode; for $L>L_c$, $N_s\ge1$.
4. **Classical recovery.** At $s=1$,
$$
L_c(1;D,\ell)=\frac{2\pi r_h}{k_c(D)}=L_{\rm GL}(D),
\qquad
k_1(L)=\frac{2\pi}{L},
\tag{2.10}
$$
and (2.8) is exactly $2\pi/L<k_c(D)/r_h$, i.e. $L>L_{\rm GL}(D)$, the archived classical criterion (note $2\pi/k_c(5)=7.17127285437\ldots\,r_h$ and $2\pi/k_c(6)=4.95161542008\ldots\,r_h$, matching the literature anchors quoted in the archive to $2\times10^{-12}$ in $L$).

*Proof.* Since $\lambda_n(s)=\ell^{2s-2}(2\pi n/L)^{2s}$ is strictly positive and strictly increasing in $n\ge1$ for fixed $s,L,\ell$, the smallest positive eigenvalue is $\lambda_1(s)$. Hence an unstable mode exists iff $\lambda_1(s)<\kappa_D$. Using (2.4) with $n=1$, this is $(1/x)^s<\varkappa$, i.e. $x\,\varkappa^{1/s}>1$. Solving $\lambda_1(s)=\kappa_D$ for $L$:

$$
\ell^{2s-2}\left(\frac{2\pi}{L}\right)^{2s}
=\frac{k_c(D)^2}{r_h^2}
\iff
\frac{2\pi\ell}{L}
=\left(\frac{k_c(D)\ell}{r_h}\right)^{1/s}
=\varkappa^{1/s}
\iff
L=2\pi\ell\,\varkappa^{-1/s},
$$

which is (2.6); the alternative forms follow from $\varkappa=(\ell/r_h)k_c(D)=c\,k_c(D)$ and $c^{1-1/s}k_c^{-1/s}\cdot r_h = r_h c\,(c k_c)^{-1/s}=\ell\,\varkappa^{-1/s}$. Strict inequalities give the sharp criterion. For $n\ge1$, by (2.3),

$$
\lambda_n(s)<\kappa_D
\iff
\left(\frac{n}{x}\right)^{2s}<\varkappa^2
\iff
n<x\,\varkappa^{1/s}
=
\frac{L}{L_c(s;D,\ell)},
\tag{2.11}
$$

where the last equality follows from $L/L_c=x\varkappa^{1/s}$. The number of positive integers strictly below a real number $A>0$ is $\lceil A\rceil-1$ (check: if $A=m\in\mathbb N$ there are $m-1$; if $m<A<m+1$ there are $m=\lceil A\rceil-1$). This proves (2.9). At $L=L_c$, $A=1$, so no $n\ge1$ satisfies $n<1$, the fundamental mode has $\lambda_1=\kappa_D$ (marginal), and $\lambda_n=n^{2s}\lambda_1> \lambda_1$ for $n\ge2$ gives stability. Part 4 is direct substitution. $\square$

---

## 3. Phase diagram in the fractional order $s$, critical exponents, and limits

### 3.1 Theorem 2: monotonicity, critical exponent and limits

**Theorem 2 (phase diagram).** Fix $D\ge5$, $\ell>0$, and retain (H_GL) and the notation $x=L/(2\pi\ell)>0$, $\varkappa=\ell k_c(D)/r_h>0$. Then:

1. **Monotonicity of the critical circumference.**
$$
\frac{d}{ds}\log L_c(s;D,\ell)=\frac{\log\varkappa}{s^2}.
\tag{3.1}
$$
Thus $s\mapsto L_c(s;D,\ell)$ is strictly increasing if $\varkappa>1$, strictly decreasing if $\varkappa<1$, and constant equal to $2\pi\ell$ if $\varkappa=1$.
2. **Endpoint limits of $L_c$.**
$$
\lim_{s\to0^+}L_c(s)=
\begin{cases}
0,&\varkappa>1,\\
+\infty,&\varkappa<1,\\
2\pi\ell,&\varkappa=1,
\end{cases}
\qquad
\lim_{s\to\infty}L_c(s)=
\begin{cases}
2\pi\ell &(\text{from below if }\varkappa>1),\\
2\pi\ell &(\text{from above if }\varkappa<1),\\
2\pi\ell &(\varkappa=1).
\end{cases}
\tag{3.2}
$$
3. **Sharp critical exponent at fixed $L$.** Define
$$
s_*(L,D,\ell):=-\frac{\log\varkappa}{\log x}
\quad\text{whenever the right-hand side is positive.}
\tag{3.3}
$$
Then the instability set in $s\in(0,\infty)$ is:
$$
\begin{array}{c|c|c}
\text{condition on }x=L/(2\pi\ell)&\text{condition on }\varkappa&\text{unstable set in }s>0\\ \hline
x>1 & \varkappa<1 & s>s_*(L,D,\ell)\\
x>1 & \varkappa=1 & \text{all }s>0\\
x>1 & \varkappa>1 & \text{all }s>0\\
x=1 & \varkappa>1 & \text{all }s>0\\
x=1 & \varkappa=1 & \text{marginal zero mode for all }s>0\\
x=1 & \varkappa<1 & \text{empty (stable for all }s>0)\\
x<1 & \varkappa>1 & 0<s<s_*(L,D,\ell)\\
x<1 & \varkappa=1 & \text{empty (stable for all }s>0)\\
x<1 & \varkappa<1 & \text{empty (stable for all }s>0)
\end{array}
\tag{3.4}
$$
At $s=s_*$ in the two non-empty boundary cases the fundamental mode is marginal; the open intervals are strictly unstable or strictly stable as indicated.
4. **Monotonicity and endpoints of the unstable-mode count.** For fixed $L$, $N_s$ is nonincreasing in $s$ if $\varkappa>1$, nondecreasing in $s$ if $\varkappa<1$, and constant if $\varkappa=1$. Its endpoints are
$$
\lim_{s\to0^+}N_s=
\begin{cases}
+\infty,&\varkappa>1,\\
0,&\varkappa<1,\\
\lceil x\rceil-1,&\varkappa=1,
\end{cases}
\qquad
\lim_{s\to\infty}N_s=
\begin{cases}
\lfloor x\rfloor,&\varkappa>1,\\
\lceil x\rceil-1,&\varkappa\le1.
\end{cases}
\tag{3.5}
$$
5. **Canonical scale $\ell=r_h$.** With $c=1$, $\varkappa=k_c(D)$, $x=L/(2\pi r_h)$, and $q:=1/x=2\pi r_h/L$,
$$
\boxed{\ \text{unstable}\iff q^s<k_c(D)\iff s\log q<\log k_c(D)\ }
\tag{3.6}
$$
with the convention that a positive $s$ satisfying the inequality exists exactly in the cases of (3.4). Explicitly:
$$
\begin{cases}
k_c(D)<1:\quad \text{unstable}\iff L>2\pi r_h\ \text{and}\ s>s_*,
& s_*=\dfrac{\log k_c(D)}{\log(2\pi r_h/L)}>0;\\[2mm]
k_c(D)=1:\quad \text{unstable}\iff L>2\pi r_h\ \text{for all }s>0,\ \text{marginal at }L=2\pi r_h;\\[1mm]
k_c(D)>1:\quad \text{unstable for all }s>0\text{ if }L\ge2\pi r_h;\ \text{and if }L<2\pi r_h,\ \text{unstable}\iff s<s_*,
& s_*=\dfrac{\log k_c(D)}{\log(2\pi r_h/L)}>0.
\end{cases}
\tag{3.7}
$$

Taking logarithms in $x\,\varkappa^{1/s}>1$ gives

$$
\log x+\frac{\log\varkappa}{s}>0.
\tag{3.8}
$$

*Proof.* (1) From (2.6), $\log L_c=\log(2\pi\ell)-(\log\varkappa)/s$; differentiation gives (3.1). (2) Take $s\downarrow0$ and $s\to\infty$ in the same formula: if $\varkappa>1$, $\log\varkappa>0$, so $-\log\varkappa/s\to-\infty$ (giving $L_c\to0$) as $s\downarrow0$ and $\to0^-$ (giving $L_c\to2\pi\ell$ from below) as $s\to\infty$; if $\varkappa<1$, $\log\varkappa<0$ gives $+\infty$ at $s\downarrow0$ and approaches $0^+$ (from above) at $s\to\infty$; if $\varkappa=1$, $L_c=2\pi\ell$ for every $s$.

(3) By (2.8), instability is equivalent to $x\varkappa^{1/s}>1$. Taking logarithms (all quantities positive) gives (3.8). If $x>1$ (so $\log x>0$): when $\varkappa<1$, (3.8) is equivalent to $s>(-\log\varkappa)/\log x=s_*>0$; when $\varkappa\ge1$, then $(\log\varkappa)/s\ge0>-\log x$, so (3.8) holds for all $s>0$. If $x=1$ ($\log x=0$), (3.8) is $(\log\varkappa)/s>0$, i.e. $\varkappa>1$ for all $s>0$; at $\varkappa=1$ equality holds for all $s$ (marginal zero mode); at $\varkappa<1$ it fails for all $s$. If $x<1$ ($\log x<0$), (3.8) reads $(\log\varkappa)/s>-\log x>0$, which forces $\varkappa>1$ and is then equivalent to $0<s<(\log\varkappa)/(-\log x)=s_*>0$; if $\varkappa\le1$ no positive $s$ satisfies it. This proves the table (3.4).

(4) From (2.9), $N_s=\lceil y(s)\rceil-1$ with $y(s)=x\varkappa^{1/s}$. Since $\log y=\log x+(\log\varkappa)/s$, $y$ is nonincreasing in $s$ if $\varkappa>1$, nondecreasing if $\varkappa<1$, constant if $\varkappa=1$; the ceiling is monotone, proving the monotonicity claim. For $s\downarrow0$: if $\varkappa>1$, $\varkappa^{1/s}\to\infty$ so $y\to\infty$ and $\lceil y\rceil-1\to\infty$; if $\varkappa<1$, $\varkappa^{1/s}\to0$ so $y\to0$, hence for small $s$, $0<y<1$ and $\lceil y\rceil-1=0$; if $\varkappa=1$, $y=x$ and $N_s=\lceil x\rceil-1$. For $s\to\infty$, $\varkappa^{1/s}\to1$:
* if $\varkappa>1$, $y\downarrow x$ from above. If $x\notin\mathbb N$, then for large $s$, $y\in(\lfloor x\rfloor,\lceil x\rceil)$ and $\lceil y\rceil-1=\lceil x\rceil-1=\lfloor x\rfloor$. If $x=m\in\mathbb N$, then $y>m$ and $y<m+1$ for large $s$, so $\lceil y\rceil-1=m=\lfloor x\rfloor$.
* if $\varkappa<1$, $y\uparrow x$ from below. If $x=m\in\mathbb N$, then $m-1<y<m$ for large $s$, so $\lceil y\rceil-1=m-1=\lceil x\rceil-1$. If $x\notin\mathbb N$, then $y\in(\lfloor x\rfloor,\lceil x\rceil)$ for large $s$, so $\lceil y\rceil-1=\lceil x\rceil-1$. For $\varkappa=1$, $y=x$ and $N_s=\lceil x\rceil-1$. This proves (3.5).

(5) Setting $c=1$, $\varkappa=k_c(D)$ and $q=1/x=2\pi r_h/L$; the inequality $x\varkappa^{1/s}>1$ becomes $q^{-1}k_c(D)^{1/s}>1$, i.e. $k_c(D)^{1/s}>q$, i.e. $k_c(D)>q^s$ (raise to positive power $s$; note this also holds for $q\ge1$ because then $q^s\ge1$ and $k_c(D)$ comparison handles it; indeed $q^s<k_c$ is equivalent to $x\varkappa^{1/s}>1$ for all positive $q,k_c,s$). Taking logs gives (3.6). The case split (3.7) is (3.4) with $x=1/q$. $\square$

**Remark 3.1 (sign check of the canonical formula).** For $k_c(D)<1$ (i.e. $D=5$ in the archived table), (3.6) requires $q^s<k_c<1$; since $q>0$, this forces $q<1$ (equivalently $L>2\pi r_h$) and then $s\log q<\log k_c$; because $\log q<0$ dividing flips the inequality to $s>\log k_c/\log q= s_*>0$. For $k_c(D)>1$ (all archived $D\ge6$), if $q\le1$ then $q^s\le1<k_c$ for all $s>0$; if $q>1$ then $s\log q<\log k_c$ gives $s<s_*>0$. This reproduces (3.7) and is the sharp dichotomy between the two classes.

### 3.2 Corollary: canonical dimensionality dichotomy from the archived table

**Corollary 1 (D=5 versus D≥6 at canonical scale $\ell=r_h$).** Assume (H_GL) and the archived values (1.4) and tabulated values up to $D=34$. Then:

1. For $D=5$ (the five-dimensional KK black string), $k_c(5)=0.876160402033623<1$. Hence:
   * if $L\le 2\pi r_h$ (i.e. $x\le1$), the fractional model is GL-stable for every $s>0$;
   * if $L>2\pi r_h$, there is a unique critical order
     $$
     s_*(L,5)=-\frac{\log k_c(5)}{\log(2\pi r_h/L)}
     =\frac{\log(1/k_c(5))}{\log(L/(2\pi r_h))}>0
     \tag{3.9}
     $$
     such that the string is GL-stable (more precisely, not unstable; at $s=s_*$ the fundamental mode is marginal) for $0<s\le s_*$, and GL-unstable for $s>s_*$. Since $L_{\rm GL}/r_h=2\pi/k_c(5)=7.17127285437\ldots>2\pi=6.283185\ldots$, fractionalization with $s>1$ can destabilize classically stable circles in the window $2\pi r_h<L<L_{\rm GL}$ (for example $L=6.5r_h$ has $s_*=3.896998\ldots$), while fractionalization with $s<1$ stabilizes classically unstable circles with $L$ in the range where $s>s_*$ fails (for example $L=8r_h$ has $s_*=0.547291\ldots$, so $s<0.547291\ldots$ is stable, including, e.g., $s=0.5$).
   * In all cases $L_c(s;5,r_h)/r_h=2\pi k_c(5)^{-1/s}$ decreases strictly from $+\infty$ (as $s\to0^+$) to $2\pi$ (as $s\to\infty$).
2. For every archived $D\ge6$, $k_c(D)>1$. Hence:
   * if $L\ge 2\pi r_h$, the string is GL-unstable for every $s>0$;
   * if $0<L<2\pi r_h$, there is a unique critical order
     $$
     s_*(L,D)=\frac{\log k_c(D)}{\log(2\pi r_h/L)}>0
     \tag{3.10}
     $$
     such that the string is GL-unstable for $0<s<s_*$, marginal at $s=s_*$, and GL-stable for $s>s_*$. Since $L_{\rm GL}/r_h=2\pi/k_c(D)<2\pi$, fractionalization with $s<1$ destabilizes classically stable circles $L<L_{\rm GL}$ (for $D=6$, $L=4r_h$ has $s_*=0.527397\ldots$), while fractionalization with $s>1$ stabilizes classically unstable circles in the window $L_{\rm GL}<L<2\pi r_h$ (for $D=6$, $L=5.5r_h$ has $s_*=1.788966\ldots$, so $s>1.788966\ldots$ is stable, including $s=2$).
   * In all cases $L_c(s;D,r_h)/r_h=2\pi k_c(D)^{-1/s}$ increases strictly from $0$ (as $s\to0^+$) to $2\pi$ (as $s\to\infty$).
3. If $\ell\ne r_h$ the same statements hold with $k_c(D)$ replaced by $\varkappa=(\ell/r_h)k_c(D)$ and $2\pi r_h$ replaced by $2\pi\ell$ in the thresholds; thus the numerical dichotomy $k_c(5)<1<k_c(D)$ applies literally at $\ell=r_h$ only.

*Proof.* These statements are the specializations $c=1$ of Theorem 2, using the archived facts $k_c(5)<1$, $k_c(D)>1$ for tabulated $D\ge6$, and $k_c$ increasing in $D$ (hence $L_c=2\pi r_h k_c^{-1/s}$ decreases strictly in $D$ at fixed $s>0$). The numerical examples are obtained from (2.7) and (3.4)–(3.5), and are reproduced in `verify.py` / `verify_output.txt`. $\square$

**Remark 3.2 (interpretation of the limits).** In the canonical scale, equation (2.5) gives $k_s^{(n)}(L)=r_h^{-1}(2\pi n r_h/L)^s$. As $s\to0^+$ every fixed mode has $k_s^{(n)}\to r_h^{-1}$, while the number of modes below the threshold $k_c(D)/r_h$ is controlled by $n^s$: for $k_c(D)>1$ the interval $(0,k_c/r_h)$ contains $r_h^{-1}$, so arbitrarily many high-$n$ modes eventually enter and $N_s\to\infty$; for $k_c(D)<1$ it does not, and only finitely many (eventually zero) modes remain. As $s\to\infty$, modes with $2\pi n r_h/L<1$ are driven to $\lambda_n\to0$ and become unstable, modes with $2\pi n r_h/L>1$ are driven to $+\infty$ and freeze out, and the marginal mode at $2\pi n r_h/L=1$ stays at $\lambda=\ell^{-2}$; this gives (3.5) and explains the sharp integer-$x$ ceiling differences in (3.5). $\square$

---

## 4. Why the spectral fractional operator: obstruction for one-sided fractional derivatives

The fractional Laplacian on a circle is not unique as a nonlocal operator; in particular the archived cycle/torus study `results/fractional_calculus_verified_theorems.tex` contrasts the self-adjoint spectral fractional Laplacian with the non-self-adjoint periodic one-sided Grünwald–Letnikov (GL) fractional derivative. The next proposition records that only the spectral/self-adjoint choice is compatible with a real GL threshold, and gives a sharp obstruction for the one-sided choice.

**Proposition 1 (one-sided fractional derivative obstruction).** Let $\alpha>0$ and let $B_\alpha$ be the Fourier multiplier on $L^2(\mathbb S^1_L)$ with eigenvalues

$$
\mu_n^{(\alpha)}:=\left(\frac{2\pi i n}{L}\right)^\alpha,
\qquad n\in\mathbb Z,
\tag{4.1}
$$

using the principal branch for $n\ne0$ and $\mu_0:=0$ (this is the continuum one-sided GL derivative; archived Theorem 6.1 uses the conjugate convention $(-2\pi i n/L)^\alpha$, which gives the complex-conjugate eigenvalues and has identical reality and positivity properties). Then:

1. $B_\alpha$ is self-adjoint iff $\alpha\in2\mathbb N_{>0}$; for $\alpha\notin2\mathbb N_{>0}$ it is not self-adjoint and its nonzero eigenvalues are non-real.
2. For $\alpha=2m\in2\mathbb N$, $B_{2m}=(-1)^m(-\Delta_L)^m$; its symbol is positive iff $m$ is even, i.e. $\alpha\in4\mathbb N$, and negative iff $m$ is odd ($\alpha\equiv2\pmod4$).
3. Consequently, replacing $-\partial_z^2$ by $B_\alpha$ in the GL pencil produces complex effective squared wavenumbers $\lambda$ for $\alpha\notin2\mathbb N$ (so the real spectral criterion (H_GL) has no meaning and the perturbation operator is non-self-adjoint); for $\alpha\equiv2\pmod4$ the effective squared wavenumber is negative, not of the form $k^2\ge0$. A positive fractional power of $-\partial_z^2$ compatible with a real GL threshold therefore requires $\alpha\in4\mathbb N$, in which case $B_\alpha=(-\Delta_L)^{\alpha/2}=A_{\alpha/2}(\ell=1,L)$. On the discrete cycle the same phenomenon is the archived sharp unitarity threshold (archived Theorem 3.2) and the high-frequency instability of the one-sided GL discretization (archived Proposition 6.2).

*Proof.* For $n\ge1$,
$$
\left(\frac{2\pi i n}{L}\right)^\alpha
=\left(\frac{2\pi n}{L}\right)^\alpha e^{i\pi\alpha/2};
\tag{4.2}
$$
for $n\le-1$ the eigenvalue is the complex conjugate. It is real for all $n$ iff $\sin(\pi\alpha/2)=0$, i.e. $\alpha\in2\mathbb N_{>0}$; if $\alpha\notin2\mathbb N_{>0}$ the eigenvalue at $n=1$ has nonzero imaginary part, so $B_\alpha$ is not self-adjoint. For $\alpha=2m$, $e^{i\pi m}=(-1)^m$ and $\mu_n^{(2m)}=(-1)^m(2\pi n/L)^{2m}$, which is the symbol of $(-1)^m(-\Delta_L)^m$; it is positive for all $n\ne0$ iff $m$ is even, i.e. $\alpha\in4\mathbb N$. In the GL pencil the term replacing $k^2$ is the eigenvalue of the internal operator; if it is complex, the archived real criterion (H_GL) cannot be applied and the operator is not self-adjoint; if it is negative, it is not a squared real wavenumber. The identification $B_\alpha=(-\Delta_L)^{\alpha/2}$ for $\alpha\in4\mathbb N$ follows from the eigenvalues. $\square$

**Remark 4.1.** Lemma 1 plus Proposition 1 justify the model choice: on the circle, the natural periodized integral fractional Laplacian of order $2s$ equals the spectral fractional Laplacian $(-\Delta_L)^s$ (Lemma 1), while the one-sided GL derivative is excluded by Proposition 1 except at even orders where it reduces to (a sign times) an ordinary integer power. This is a model-selection theorem, not a claim that every nonlocal gravitational model must use the spectral operator.

---

## 5. Numerical verification and explicit tables

All numbers in this section are generated deterministically by `verify.py`; the full output is saved in `verify_output.txt`. The script uses `mpmath` with 60 decimal digits for all formula checks, re-solves the archived classical Gubser-gauge ODE for $D=5,\dots,14$ and compares with the archived JSON values, and verifies all inequalities and counts by direct evaluation of the fractional eigenvalues.

### 5.1 Fractional critical circumference table (canonical $\ell=r_h$)

The table gives $L_c(s;D,r_h)/r_h=2\pi k_c(D)^{-1/s}$ from (2.7) using the full archived values (1.4):

$$
\begin{array}{c|r|ccccc}
D & k_c(D) & s=0.5 & s=1 & s=2 & s=5 & s=10\\ \hline
5  &0.8761604020& 8.184886 & 7.171273 & 6.712558 & 6.451536 & 6.366804\\
6  &1.2689162575& 3.902240 & 4.951615 & 5.577806 & 5.990917 & 6.135311\\
7  &1.5807563257& 2.514491 & 3.974797 & 4.997438 & 5.733329 & 6.001964\\
8  &1.8486171530& 1.838594 & 3.398857 & 4.621217 & 5.556617 & 5.908744\\
9  &2.0871453586& 1.442363 & 3.010421 & 4.349141 & 5.423371 & 5.837469\\
10 &2.3041295149& 1.183494 & 2.726924 & 4.139295 & 5.317145 & 5.780018\\
11 &2.5043729679& 1.001802 & 2.508886 & 3.970364 & 5.229258 & 5.732050\\
12 &2.6911138310& 0.867592 & 2.334790 & 3.830133 & 5.154582 & 5.690975\\
13 &2.8666679393& 0.764584 & 2.191808 & 3.711002 & 5.089843 & 5.655124\\
14 &3.0327627932& 0.683129 & 2.071769 & 3.607951 & 5.032829 & 5.623362
\end{array}
\tag{5.1}
$$

(The $s=1$ column contains the archived classical values $L_{\rm GL}/r_h$; e.g. $D=5$: $7.17127285437\ldots$, $D=6$: $4.95161542008\ldots$.)

### 5.2 Sample critical exponents and inequalities

Using (3.7) and (3.10):

$$
\begin{array}{c|c|c|c}
D & L/r_h & 2\pi r_h/L & s_* \text{ (if finite)}\\ \hline
5 & 6.5 & 0.96664\ldots & 3.896998287\ldots \quad(\text{unstable iff }s>s_*)\\
5 & 8.0 & 0.78540\ldots & 0.547291142\ldots \quad(\text{unstable iff }s>s_*)\\
5 & 10.0& 0.62832\ldots & 0.284492821\ldots \quad(\text{unstable iff }s>s_*)\\
6 & 4.0 & 1.57080\ldots & 0.527396627\ldots \quad(\text{unstable iff }s<s_*)\\
6 & 5.5 & 1.14240\ldots & 1.788965904\ldots \quad(\text{unstable iff }s<s_*)\\
6 & 7.0 & 0.89760\ldots & \text{none} \quad(\text{unstable all }s>0)
\end{array}
\tag{5.2}
$$

For $D=5$ and $L=6r_h<2\pi r_h$ the model is stable for all $s>0$; for $D=6$ and $L=7r_h>2\pi r_h$ it is unstable for all $s>0$; at $L=2\pi r_h$, $D=5$ is stable for all $s$ while $D=6$ is unstable for all $s$.

### 5.3 What `verify.py` checks

1. **Archived inputs.** The full-precision values (1.4) are compared with `results/kk_findings/d2_gl_black_strings/outputs/gl_threshold_results.json`; the $D=5,6$ values are checked against the literature anchors quoted in the archived report through $2\pi/L_{\rm GL}$ (agreement $<10^{-12}$); the tabulated monotonicity $k_c(5)<1<k_c(D)$ and $k_c$ strictly increasing on the archived summary table are checked.
2. **Independent classical ODE re-solve.** The archived Gubser-gauge equations are rebuilt symbolically and solved by shooting (`solve_ivp` DOP853, `root`) for every $D=5,\dots,14$; the resulting $k_c(D)$ agrees with the archived values to $\le 5\times10^{-15}$ (residuals $\le 2\times10^{-16}$). This checks the input values used in all formulas; it is a verification of the archived input, not a new derivation of (H_GL).
3. **Lemmas 1 and 2.** The normalization identity (1.10) is checked at sample $s$ to 50 digits; the spectral formulas (1.8), scaling, strict monotonicity in $n$ and fixed-mode limits (1.15) are checked at sample values.
4. **Theorem 1.** For $D=5,\dots,14$, several $\ell\in\{0.5,1,2\}$ and $s\in\{0.25,0.5,1,2,5,10\}$, the script checks: (i) the root identity $\lambda_1(s)=\kappa_D$ at $L=L_c(s)$ to $<10^{-45}$ relative error; (ii) the sign equivalence $\lambda_1(s)\lessgtr\kappa_D\Leftrightarrow L\gtrless L_c$; (iii) the exact count (2.9) by direct enumeration of modes for moderate ratios; (iv) the classical recovery at $s=1$.
5. **Theorem 2.** Derivative identity (3.1), monotonicity of $L_c$ and $N_s$, endpoint limits (finite-$s$ asymptotic checks at small and large $s$, e.g. $s=10^{-2}$ and $s=10^{4}$ for $L_c$, and $s=2\times10^{-3}$ and $s=10^{3}$ for $N_s$), all cases of (3.4), uniqueness/sign of $s_*$ in (3.7), and the canonical dichotomy are checked by direct 60-digit arithmetic.
6. **Proposition 1.** The phase of $(2\pi i n/L)^\alpha$ is checked for $\alpha\in\{0.5,1,1.3,2,3,4,5\}$; real-positive occurs exactly at $\alpha=4$ in this list (and not at $\alpha=2$), real occurs exactly at even integers, and the imaginary part is nonzero otherwise.
7. **Saved output.** The complete run is stored in `verify_output.txt`; its final line is `ALL CHECKS PASSED`.

---

## 6. Relation to archived work, scope, limitations, and not claimed

### 6.1 Relation to archived work

* **Classical GL chapter (`results/kk_findings/d2_gl_black_strings/`).** Supplies the background (1.1), the Gubser-gauge linearized system, the definition of $k_c(D)$, the 13-digit values (and table up to $D=34$), and the exact anchors at $D=5,6$. Our $s=1$ limit reproduces its threshold and its critical circumference $L_{\rm GL}=2\pi r_h/k_c(D)$. We do not recompute or claim its nonlinear, EGB, or uniqueness statements.
* **Roadmap (`results/kk_roadmap.md`).** Open items H3 (EGB GL), H4 (charged/rotating GL), Q4 (matter/higher-curvature/duality) and B5 (boosted string stability) are the nearest classical open directions. The present report does not solve those items: it studies a fractional spectral internal operator, not EGB, charge, rotation, or a nonlinear evolution. It can be viewed as a controlled toy model in the "modified perturbation operator" class of H4/Q4.
* **Fractional calculus verified theorems (`results/fractional_calculus_verified_theorems.tex`).** Supplies the contrast between the spectral fractional Laplacian and the periodic one-sided GL derivative (Theorems 2.1, 3.2, 6.1; Proposition 6.2), cited in §4. Our Lemma 1 (periodic integral = spectral on the circle) and all threshold theorems are self-contained; the archived finite-cycle/torus results are not used as black boxes in the proof of Theorems 1–2.
* **Other fractional-KK archives (`results/padic_kk_findings`, `results/adelic_kk_findings`, fractional QFT/gravity/PDE volumes).** Not used as theorem inputs. The direction is disjoint from the other active members' directions on the board (spectral tower zeta/Casimir, p-adic comparison, transverse monopole, radion stabilization, cosmology).

### 6.2 Scope and limitations

1. **Model status.** The fractional operator is introduced in the *linearized perturbation pencil* only, by replacing $-\partial_z^2$ with $A_s$. No covariant nonlocal action, stress tensor, or nonlinear fractional Einstein equation is constructed. The background (1.1) is the ordinary classical black string. Thus Theorem 1 is a theorem about the fractional spectral GL model, not a claim about a complete fractional theory of gravity.
2. **Classical input not re-proved.** The existence and numerical values of $k_c(D)$ and the instability band (H_GL) are taken from the archive/literature. `verify.py` independently re-solves the archived static ODE for $D=5,\dots,14$ to $<5\times10^{-15}$, but no analytic proof of (H_GL) is given here.
3. **Reference scale.** For $s\ne1$ the dimensionful operator $A_s=\ell^{2s-2}(-\Delta_L)^s$ depends on the chosen length $\ell$. All formulas are stated for general $\ell$; the numerical tables and the $D=5$ vs $D\ge6$ dichotomy use $\ell=r_h$. A change $\ell\mapsto\lambda\ell$ changes $L_c$ by $\lambda^{1-1/s}$, so only $s=1$ is scale-independent. No claim is made that $\ell=r_h$ is selected by a UV completion.
4. **Linear static threshold only.** No growth rates, no time-dependent fractional dynamics, no nonlinear endpoint, no thermodynamics/entropy comparison, no gravitational-wave or cosmological consequences.
5. **Dimension range.** The archived numerical $k_c(D)$ values used in tables are $D=5,\dots,14$, with qualitative tabulated checks up to $D=34$; no claim is made for non-integer $D$ or for dimensions outside the archived table.
6. **One-sided fractional derivatives.** Excluded by Proposition 1 except at integer even orders; the obstruction is stated for the periodic one-sided GL multiplier only, not for all conceivable nonlocal modifications.
7. **No priority claim.** This is a new result relative to the project archive; no claim is made about priority in the external literature.

### 6.3 Explicitly not claimed

* A derivation of the fractional GL pencil from a covariant fractional action or from string theory.
* The exact value of $k_c(D)$ for any $D$ (all values are archived inputs, independently numerically cross-checked here).
* Stability or instability of the physical black string under any nonlocal modification of the full gravitational equations.
* Existence of a UV completion, resolution of the GL pinch, or weak cosmic censorship statements.
* Extension to charged/rotating/EGB black strings, to warped compactifications, or to time-dependent fractional operators.
* Any literature-priority or novelty claim beyond the archived project.

---

## 7. Ledger and reproducibility

### Ledger

* **[D] New derivations in this report.**
  * Lemma 1: periodized integral fractional Laplacian equals spectral fractional Laplacian on $\mathbb S^1_L$ (including $C_{1,s}$ normalization and Fourier integral).
  * Lemma 2: spectrum, scaling, $s$-monotonicity and fixed-mode limits of $A_s(\ell,L)$.
  * Theorem 1: exact fractional GL threshold $L_c(s;D,\ell)$, sharp instability criterion, exact count $N_s$, classical recovery.
  * Theorem 2: monotonicity, endpoint limits, sharp critical exponent $s_*$, full $(s,L)$ phase diagram, canonical formula (3.6), and mode-count limits.
  * Corollary 1: canonical $D=5$ versus $D\ge6$ dichotomy from archived values.
  * Proposition 1: one-sided fractional derivative obstruction and model-selection statement.
  * `verify.py`: independent numerical checks, including re-solve of the archived static GL ODE for $D=5,\dots,14$.
* **[L] Archived/literature inputs.**
  * Classical GL threshold $k_c(D)$ and background equations from `results/kk_findings/d2_gl_black_strings/` (with its literature anchors [L1,L2,L16]).
  * Fractional spectral/one-sided operator definitions and cycle/torus unitarity threshold from `results/fractional_calculus_verified_theorems.tex` (Theorem 2.1, Theorem 3.2, Theorem 6.1, Proposition 6.2).
  * Roadmap context H3/H4/Q4/B5 from `results/kk_roadmap.md`.
* **[O] Open/not settled here.**
  * Full growth-rate dispersion relation $\Omega_D(\lambda)$: only the static threshold band (H_GL) is used, taken from the archive/literature (no analytic re-derivation from the Einstein equations is attempted here).
  * Covariant nonlocal completion; scale choice from UV physics.
  * Time-dependent fractional growth rates and nonlinear evolution.
  * Full EGB/charged/rotating fractional analogues.

### Reproducibility

Run from this directory:

```bash
python3 verify.py > verify_output.txt
tail -n 1 verify_output.txt   # ALL CHECKS PASSED
```

The script is deterministic (pinned thread counts, fixed inputs, no random sampling), uses Python 3 with `mpmath`, `sympy`, `numpy`, `scipy`, and completes in a few seconds. It prints the tables (5.1)–(5.2), all check summaries, and ends with `ALL CHECKS PASSED`.
