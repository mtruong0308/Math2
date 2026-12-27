# Global theta/Poisson summation on number-field adele class groups and ideal-class tori

**Swarm `smxvgr9e1`, member m3, direction d4.**

**Summary.** For a number field $K$ of degree $n=r_1+2r_2$ we prove the exact additive Poisson/theta identity on the adele class group $\mathbb A_K/K$ and on lattices of $K_\infty=K\otimes\mathbb R$. For imaginary quadratic fields we prove the exact class-group theta identity
\[
  \zeta_K(s)=\frac{2^s}{w_K}\sum_{c\in\mathrm{Cl}_K} Z_{L_c}(s),\qquad
  L_c:=N(\mathfrak a_c)^{-1/2}\mathfrak a_c,\quad \mathrm{covol}(L_c)=\sqrt{|D_K|},
\]
where $Z_{L_c}(s)=\sum_{0\ne x\in L_c}|x|^{-2s}$ is the Epstein zeta of the flat torus $K_\infty/L_c$. It yields in one stroke the completed Dedekind functional equation, the class number formula, an exact ensemble heat trace with an explicit exponentially small remainder, the twisted (unramified Hecke character) functional equation, and a determinant product formula
\[
  \prod_{c\in\mathrm{Cl}_K}\det{}'(\Delta_{L_c})
   =\Bigl(\frac{|D_K|}{8\pi^2}\Bigr)^{h_K}e^{-w_K\zeta_K'(0)}.
\]
We prove a **sharp obstruction**: the class-group Euclidean Epstein ensemble
$E_K(s)=\sum_c Z_{L_c}(s)$ (with $L_c=N(\mathfrak a_c)^{-1/n}\mathfrak a_c$ in general)
is related to the Dedekind zeta function by an elementary exponential factor
($2^sE_K(s)=w_K\zeta_K(s)$) **if and only if** $K$ is imaginary quadratic; for every other number field there are no $c\in\mathbb C^\times$ and $a>0$ with $E_K(s)=c\,a^s\zeta_K(s)$ (for $n\ne2$ the pole locations differ, and for real quadratic fields $E_K(-1)=0$ whereas $\zeta_K(-1)\ne0$). We also prove the twisted theta/Hecke functional equations for class-group characters, unit-lattice representations of real quadratic partial zetas, and identify the Shintani-cone sums of the companion report (for $\mathbb Q(\sqrt5)$ and $\mathbb Q(\sqrt{26})$) with $\zeta_K(3)$ and the principal partial zeta $\zeta_{[1]}(3)$.

All numerical claims are reproduced by scripts in this directory with saved outputs; the main checks run at 25--50 significant digits, and every direct theta sum has an explicit Gaussian tail bound. Complete proofs, a ledger of proved/computed/open statements, and an honest list of standard inputs are given below.

---

## 0. Contents and files

| file | role |
|---|---|
| `report.md` | this report |
| `numfield_tools.py` | shared mpmath library: lattices, Poisson theta sums, Epstein zeta (Ewald/theta), Kronecker limit, reduced quadratic forms |
| `poisson_theta.py` / `poisson_theta.txt` | additive adelic Poisson/theta identity for $\mathbb Q(i),\mathbb Q(\sqrt2),\mathbb Q(\sqrt5),\mathbb Q(\sqrt{26}),\mathbb Q(\sqrt[3]{2})$ |
| `imag_quadratic_checks.py` / `imag_quadratic_checks.txt` | class-group theta identity, functional equation, heat trace, remainder bound, class number formula, determinant product for 12 imaginary quadratic fields |
| `hecke_twisted_checks.py` / `hecke_twisted_checks.txt` | twisted theta identity and Hecke $L$-function functional equation for $D=-15,-20,-24,-23$ |
| `real_quadratic_checks.py` / `real_quadratic_checks.txt` | unit-lattice partial zetas at $s=3$, Shintani identities, $E_K(s)$ vs $\zeta_K(s)$, obstruction at $s=-1$, class number check for $\mathbb Q(\sqrt{26})$ |
| `determinant_checks.py` / `determinant_checks.txt` | individual Kronecker determinant formula vs direct theta/Mellin derivative; individual determinants |
| `kron_limit_demo.py` / `kron_limit_demo.txt` | explicit numerical check of the Kronecker limit formula at $\tau=i$ in closed form |

All numbers quoted in the text come from the six scripts above (with saved outputs).

---

## 1. Conventions, Minkowski lattices, and adelic measures

### 1.1 Number field data

Let $K$ be a number field of degree $n=[K:\mathbb Q]=r_1+2r_2$, with ring of integers $\mathcal O_K$, discriminant $D_K$ (signed), absolute discriminant $D:=|D_K|$, different ideal $\mathfrak D_K\subset\mathcal O_K$, inverse different $\mathfrak D_K^{-1}=\{x\in K:\operatorname{Tr}_{K/\mathbb Q}(x\mathcal O_K)\subset\mathbb Z\}$, unit group $U_K=\mathcal O_K^\times$, root-of-unity group $\mu_K$ of order $w_K$, class group $\mathrm{Cl}_K$ of order $h_K$, and regulator $R_K$ (with the standard convention $R_K=1$ for $K=\mathbb Q$ or imaginary quadratic).

Embed $K\hookrightarrow K_\infty:=K\otimes_{\mathbb Q}\mathbb R\cong \mathbb R^{r_1}\times\mathbb C^{r_2}$ by $x\mapsto(\sigma_1(x),\dots,\sigma_{r_1}(x),\sigma_{r_1+1}(x),\dots,\sigma_{r_1+r_2}(x))$, using one representative from each complex conjugate pair. Define
\[
  |x|_\infty^2:=\sum_{i=1}^{r_1}x_i^2+2\sum_{j=1}^{r_2}|z_j|^2,
  \qquad
  d x:=\prod_{i=1}^{r_1}dx_i\prod_{j=1}^{r_2}2\,du_j\,dv_j\quad(z_j=u_j+iv_j).
\tag{1.1}
\]
The factor $2$ in the metric and in the volume element is essential: after the real change of variables $X_i=x_i$, $X_{r_1+2j-1}=\sqrt2\,u_j$, $X_{r_1+2j}=\sqrt2\,v_j$, the trace pairing becomes the ordinary Euclidean scalar product and $dx$ becomes Lebesgue measure $dX$ on $\mathbb R^n$. We use $dx$ and the Euclidean norm $|x|$ (i.e. the right side of (1.1)) throughout.

**Lemma 1.1 (Minkowski lattices).** Let $\mathfrak a\subset K$ be a fractional ideal and $\mathfrak a^\vee:=\{x\in K:\operatorname{Tr}_{K/\mathbb Q}(x\mathfrak a)\subset\mathbb Z\}$ its trace dual. Then
\[
  \operatorname{vol}(\mathcal O_K)=\sqrt D,\qquad
  \operatorname{vol}(\mathfrak a)=N(\mathfrak a)\sqrt D,\qquad
  \mathfrak a^\vee=\mathfrak D_K^{-1}\mathfrak a^{-1},\qquad
  \operatorname{vol}(\mathfrak a^\vee)=\frac{1}{\operatorname{vol}(\mathfrak a)}.
\tag{1.2}
\]

*Proof.* The determinant of the embedding matrix $(\sigma_i(\omega_j))$ is, up to sign, the square root of the discriminant; passing to the scaled coordinates (multiplying each complex coordinate by $\sqrt2$) multiplies the covolume by $(\sqrt2)^{2r_2}=2^{r_2}$, which cancels the factor $2^{-r_2}$ in the classical formula $\operatorname{covol}(\mathcal O_K)=2^{-r_2}\sqrt D$. Hence $\operatorname{vol}(\mathcal O_K)=\sqrt D$. Since $[\mathcal O_K:\mathfrak a]=N(\mathfrak a)$ as $\mathbb Z$-lattices for integral $\mathfrak a$, scaling gives the second formula (and fractional ideals by multiplicativity). For the dual, $x\in\mathfrak a^\vee$ iff $\operatorname{Tr}(x\mathfrak a)\subset\mathbb Z$ iff $x\mathfrak a\subset\mathfrak D_K^{-1}$ iff $x\in\mathfrak D_K^{-1}\mathfrak a^{-1}$. The covolume formula follows from $\operatorname{vol}(\mathfrak a)\operatorname{vol}(\mathfrak a^\vee)=1$ in the self-dual Euclidean space $K_\infty$. $\square$

### 1.2 Local additive characters and self-dual measures

Let $\psi_{\mathbb Q}$ be the standard additive character of $\mathbb A_{\mathbb Q}/\mathbb Q$: $\psi_{\mathbb Q}(x_\infty)=e^{2\pi i x_\infty}$ and $\psi_{\mathbb Q,p}$ is trivial on $\mathbb Z_p$ and nontrivial on $p^{-1}\mathbb Z_p$. Set $\psi_K:=\psi_{\mathbb Q}\circ\operatorname{Tr}_{K/\mathbb Q}$.

For each place $v$ of $K$ let $dx_v$ be the Haar measure on $K_v$ self-dual with respect to $\psi_K$; thus $\widehat f(\xi):=\int_{K_v}f(x)\psi_K(-x\xi)\,dx_v$ satisfies $\widehat{\widehat f}=f$. Concretely:
- at a finite place $v\mid p$, writing $\mathfrak D_v=\mathfrak p_v^{d_v}$ and $q_v=N\mathfrak p_v$, one has
\[
  dx_v(\mathcal O_v)=N(\mathfrak D_v)^{1/2}=q_v^{d_v/2},\qquad dx_v(\mathfrak D_v^{-1})=N(\mathfrak D_v)^{-1/2};
\tag{1.3}
\]
- at a real place, $dx_v$ is Lebesgue measure (with $\psi(x)=e^{2\pi i x}$);
- at a complex place, $dx_v=2\,du\,dv=dX\,dY$ in the scaled coordinates above, so that $\psi(z)=e^{2\pi i(X X_0+Y Y_0)}$.

The product measure $dx=\prod_v dx_v$ on $\mathbb A_K$ is self-dual. Let $V_K:=\int_{\mathbb A_K/K}dx$. (Note that $K$, not $\mathcal O_K$, is the discrete lattice in $\mathbb A_K$.)

**Lemma 1.2 (Poisson summation and total volume).** For $f=\bigotimes_v f_v$ with $f_v\in\mathcal S(K_v)$ and $f_v=\mathbf 1_{\mathcal O_v}$ for almost all $v$,
\[
  \sum_{\alpha\in K}f(\alpha)=\frac1{|D_K|}\sum_{\beta\in K}\widehat f(\beta),\qquad
  \int_{\mathbb A_K/K}dx=|D_K|.
\tag{1.4}
\]
Equivalently, with the normalized Haar measure $dx/|D_K|$ of total mass $1$ on the compact group $\mathbb A_K/K$, Poisson summation reads $\sum_{\alpha\in K}f(\alpha)=\sum_{\beta\in K}\widehat f(\beta)$.

*Proof.* The dual group of the compact group $G=\mathbb A_K/K$ is $K$ via the pairing $(\beta,\alpha)\mapsto\psi_K(\beta\alpha)$; abstract Poisson summation on a compact abelian group $G$ with dual $\Gamma$ and total Haar measure $V$ reads $\sum_{\gamma\in\Gamma}f(\gamma)=V^{-1}\sum_{\gamma\in\Gamma}\widehat f(\gamma)$. Thus (1.4) is equivalent to $V_K=|D_K|$. To compute $V_K$, take $f=\mathbf 1_{\widehat{\mathcal O}_K}\otimes g_\infty$ with $g_\infty(x)=e^{-\pi t|x|^2}$. At finite $v$, (1.3) gives $\widehat{\mathbf 1}_{\mathcal O_v}=dx_v(\mathcal O_v)\mathbf 1_{\mathfrak D_v^{-1}}=N(\mathfrak D_v)^{1/2}\mathbf 1_{\mathfrak D_v^{-1}}$, hence $\widehat f(\beta)=|D_K|^{1/2}t^{-n/2}\mathbf 1_{\mathfrak D_K^{-1}}(\beta_f)e^{-\pi|\beta_\infty|^2/t}$, because $\prod_{v\nmid\infty}N(\mathfrak D_v)=|D_K|$. Also $f(\alpha)\ne0$ for $\alpha\in K$ iff $\alpha\in\mathcal O_K$. Abstract and lattice Poisson give
\[
  \sum_{\alpha\in\mathcal O_K}e^{-\pi t|\alpha|^2}
   =\frac{|D_K|^{1/2}}{V_K}t^{-n/2}\sum_{\beta\in\mathfrak D_K^{-1}}e^{-\pi|\beta|^2/t}
   =\frac{1}{\sqrt{|D_K|}}t^{-n/2}\sum_{\beta\in\mathfrak D_K^{-1}}e^{-\pi|\beta|^2/t},
\]
where the last identity is the lattice Poisson formula for the lattice $\mathcal O_K$ of covolume $\sqrt{|D_K|}$ (Lemma 1.1). Comparing coefficients gives $|D_K|^{1/2}/V_K=|D_K|^{-1/2}$, i.e. $V_K=|D_K|$. $\square$

---

## 2. Additive adelic Poisson summation and the number-field theta identity

**Theorem 2.1 (Exact adelic theta identity).** Let $K$ be any number field and $t>0$. With the conventions of §1,
\[
  \sum_{\alpha\in\mathcal O_K}e^{-\pi t|\alpha|^2}
  =\frac{1}{\sqrt{|D_K|}\,t^{n/2}}
   \sum_{\beta\in\mathfrak D_K^{-1}}e^{-\pi|\beta|^2/t}.
\tag{2.1}
\]
More generally, for every fractional ideal $\mathfrak a$ and its trace dual $\mathfrak a^\vee$,
\[
  \theta_{\mathfrak a}(t):=\sum_{\alpha\in\mathfrak a}e^{-\pi t|\alpha|^2}
  =\frac{1}{\operatorname{vol}(\mathfrak a)\,t^{n/2}}\,
    \theta_{\mathfrak a^\vee}(1/t).
\tag{2.2}
\]

*Proof.* For $f_\infty(x)=e^{-\pi t|x|^2}$, the change of variables of (1.1) reduces the Fourier transform to the classical Gaussian identity on $\mathbb R^n$: $\widehat f_\infty(\xi)=t^{-n/2}e^{-\pi|\xi|^2/t}$ (with respect to $dx$ and the character $e^{-2\pi i\operatorname{Tr}(x\xi)}$). Take $f=\mathbf 1_{\widehat{\mathcal O}_K}\otimes f_\infty$ in Lemma 1.2; as in the proof there, $\widehat{\mathbf 1}_{\widehat{\mathcal O}_K}=|D_K|^{1/2}\mathbf 1_{\widehat{\mathfrak D}_K^{-1}}$ with respect to the product self-dual measure, and the abstract Poisson formula gives (2.1). For a general fractional ideal $\mathfrak a$, apply the same argument to $f=\mathbf 1_{\widehat{\mathfrak a}}\otimes f_\infty$: the finite Fourier transform of $\mathbf 1_{\widehat{\mathfrak a}}$ is $dx(\widehat{\mathfrak a})\mathbf 1_{\widehat{\mathfrak a}^\vee}=\operatorname{vol}(\mathfrak a)\mathbf 1_{\mathfrak a^\vee}$ (the product of local factors is $\prod_v dx_v(\mathfrak a_v)=\operatorname{vol}(\mathfrak a)$), and abstract Poisson with total volume $|D_K|$ cancels the $|D_K|^{-1}$ factor, giving (2.2). Equivalently, (2.2) is the classical $n$-dimensional lattice Poisson formula for the lattice $\mathfrak a$ of covolume $\operatorname{vol}(\mathfrak a)$. $\square$

**Remark 2.2.** The special case $\mathfrak a=\mathcal O_K$, $t=1$ is the classical self-duality $\theta_{\mathcal O_K}(1)=|D_K|^{-1/2}\theta_{\mathfrak D_K^{-1}}(1)$; for $\mathbb Q(i)$ it reads $\sum_{m,n}e^{-2\pi(m^2+n^2)}=\frac12\sum_{m,n}e^{-(\pi/2)(m^2+n^2)}$, the Jacobi theta identity $\theta_3(e^{-2\pi})^2=\frac12\theta_3(e^{-\pi/2})^2$.

**Numerical check (`poisson_theta.py`, `poisson_theta.txt`).** The script evaluates both sides of (2.1) by direct box enumeration for $K=\mathbb Q(i)$ ($D=-4$), $\mathbb Q(\sqrt2)$ ($D=8$), $\mathbb Q(\sqrt5)$ ($D=5$), $\mathbb Q(\sqrt{26})$ ($D=104$), and the non-Galois cubic field $\mathbb Q(\sqrt[3]{2})$ ($D=-108$, $r_1=r_2=1$), at $t\in\{1,2,\tfrac12\}$ with 50-digit mpmath arithmetic. The box radius $M$ is chosen from the smallest singular value $\sigma_{\min}$ of the basis matrix so that the omitted Gaussian tail is $<10^{-60}$. Every residual is $<10^{-48}$; for instance
\[
\begin{array}{c|ccc}
K & t=1 & t=2 & t=1/2\\ \hline
\mathbb Q(i) & -2.1\cdot10^{-50} & 2.4\cdot10^{-50} & 8.0\cdot10^{-51}\\
\mathbb Q(\sqrt{26}) & -1.3\cdot10^{-50} & 2.1\cdot10^{-50} & -2.7\cdot10^{-51}\\
\mathbb Q(\sqrt[3]{2}) & 6.1\cdot10^{-50} & 1.3\cdot10^{-49} & 2.7\cdot10^{-51}
\end{array}
\]
(the full table, including singular values and box radii, is in `poisson_theta.txt`). Notice that the identity is completely insensitive to the class group and units: it is purely additive (lattice/different) data, as expected from $\mathbb A_K/K$ versus $K$.

---

## 3. Ideal-class flat tori and the imaginary-quadratic class-group theta identity

Let $K$ be a number field and $\mathfrak a\subset K$ a fractional ideal. The compact flat torus
\[
  T_{\mathfrak a}:=K_\infty/\mathfrak a
\]
has volume $\operatorname{vol}(T_{\mathfrak a})=\operatorname{vol}(\mathfrak a)=N(\mathfrak a)\sqrt D$ and Laplacian $\Delta_{\mathfrak a}=-\sum_i\partial_{X_i}^2$ in the Euclidean coordinates (1.1). Its characters are $x\mapsto e^{2\pi i\langle y,x\rangle}$, $y\in\mathfrak a^\vee$, with eigenvalue $(2\pi)^2|y|^2$. Hence
\[
  H_{\mathfrak a}(t):=\operatorname{Tr} e^{-t\Delta_{\mathfrak a}}
   =\sum_{y\in\mathfrak a^\vee}e^{-4\pi^2t|y|^2}
   =\theta_{\mathfrak a^\vee}(4\pi t),
\tag{3.1}
\]
and the spectral zeta function of $\Delta_{\mathfrak a}$ is
\[
  \zeta_{\Delta,\mathfrak a}(s):=\sum_{0\ne y\in\mathfrak a^\vee}(4\pi^2|y|^2)^{-s}
   =(4\pi^2)^{-s}Z_{\mathfrak a^\vee}(s),\qquad
  Z_L(s):=\sum_{0\ne x\in L}|x|^{-2s}.
\tag{3.2}
\]

### 3.1 Functional equation of the Epstein zeta function

**Proposition 3.1.** Let $L\subset\mathbb R^n$ be a lattice of covolume $V$ and $L^\vee$ its Euclidean dual. The series $Z_L(s)$ converges absolutely for $\operatorname{Re}s>n/2$ and extends meromorphically to $\mathbb C$ with a single simple pole at $s=n/2$, residue $\pi^{n/2}/(\Gamma(n/2)V)$, and satisfies
\[
  \Lambda_L(s):=\pi^{-s}\Gamma(s)Z_L(s)
   =V^{-1}\pi^{-(n/2-s)}\Gamma(n/2-s)Z_{L^\vee}(n/2-s)
   =V^{-1}\Lambda_{L^\vee}(n/2-s).
\tag{3.3}
\]
In particular $Z_L(0)=-1$ and $Z_L(-m)=0$ for integers $m\ge1$ (trivial zeros).

*Proof.* For $\operatorname{Re}s>n/2$, integrating termwise the identity $\int_0^\infty t^{s-1}e^{-\pi t|x|^2}dt=\Gamma(s)(\pi|x|^2)^{-s}$ gives
\[
  \pi^{-s}\Gamma(s)Z_L(s)=\int_0^\infty t^{s-1}\bigl(\theta_L(t)-1\bigr)\,dt,\qquad
  \theta_L(t):=\sum_{x\in L}e^{-\pi t|x|^2}.
\tag{3.4}
\]
Poisson summation (Theorem 2.1 in the lattice form (2.2), with $L^\vee$ in place of $\mathfrak a^\vee$) gives $\theta_L(t)=V^{-1}t^{-n/2}\theta_{L^\vee}(1/t)$. Split (3.4) at $t=1$ and substitute $t=1/u$ on $(0,1)$:
\[
\begin{aligned}
  \pi^{-s}\Gamma(s)Z_L(s)
  &=\int_1^\infty t^{s-1}(\theta_L(t)-1)\,dt
    +\int_1^\infty u^{-s-1}\Bigl(V^{-1}u^{n/2}\theta_{L^\vee}(u)-1\Bigr)\,du\\
  &=\int_1^\infty t^{s-1}(\theta_L(t)-1)\,dt
    +V^{-1}\int_1^\infty u^{n/2-s-1}(\theta_{L^\vee}(u)-1)\,du
    +\frac{V^{-1}}{s-n/2}-\frac1s .
\end{aligned}
\tag{3.5}
\]
Let $F_L(s):=\pi^{-s}\Gamma(s)Z_L(s)$. Applying the same splitting (3.5) to $L^\vee$ (with covolume $V^{-1}$) at argument $n/2-s$ gives
\[
\begin{aligned}
 V^{-1}F_{L^\vee}(n/2-s)
 &=V^{-1}\int_1^\infty u^{n/2-s-1}(\theta_{L^\vee}(u)-1)\,du
   +\int_1^\infty t^{s-1}(\theta_L(t)-1)\,dt\\
 &\quad +\frac{V^{-1}}{n/2-s-n/2}-\frac{V^{-1}}{n/2-s}\\
 &=\int_1^\infty t^{s-1}(\theta_L(t)-1)\,dt
   +V^{-1}\int_1^\infty u^{n/2-s-1}(\theta_{L^\vee}(u)-1)\,du
   +\frac{V^{-1}}{s-n/2}-\frac1s=F_L(s),
\end{aligned}
\]
which is (3.3). The right side of (3.5) is analytic in $s$ except at the displayed simple poles; the residue of $F_L(s)$ at $s=n/2$ is $V^{-1}$, so $Z_L(s)$ has residue $V^{-1}\pi^{n/2}/\Gamma(n/2)$. At $s=0$, the left side $F_L(s)=\pi^{-s}\Gamma(s)Z_L(s)$ has residue $Z_L(0)$ (as $\Gamma(s)\sim1/s$ and $\pi^0=1$), while (3.3) gives
\[
  \operatorname*{Res}_{s=0}F_L(s)
   =V^{-1}\operatorname*{Res}_{s=0}F_{L^\vee}(n/2-s)
   =-V^{-1}\cdot (V^\vee)^{-1}=-V^{-1}\cdot V=-1,
\]
so $Z_L(0)=-1$. For $s=-m$, $m\ge1$, $\Gamma(s)$ has a simple pole while $F_L(s)$ is finite by (3.3) and the convergence of $Z_{L^\vee}(n/2+m)$; hence $Z_L(-m)=0$. $\square$

### 3.2 The class-group theta identity for imaginary quadratic fields

Now let $K$ be imaginary quadratic, so $r_1=0,r_2=1,n=2$. Choose integral ideals $\mathfrak a_c$ representing the classes $c\in\mathrm{Cl}_K$ and put
\[
  L_c:=N(\mathfrak a_c)^{-1/2}\mathfrak a_c\subset K_\infty=\mathbb C .
\tag{3.6}
\]
Then $\operatorname{vol}(L_c)=N(\mathfrak a_c)^{-1}\cdot N(\mathfrak a_c)\sqrt D=\sqrt D$ is the same for every class $c$.

**Theorem 3.2 (Class-group theta identity).** For every imaginary quadratic $K$ and every $s\in\mathbb C$ (away from poles),
\[
  \sum_{c\in\mathrm{Cl}_K}Z_{L_c}(s)=\frac{w_K}{2^s}\,\zeta_K(s),
  \qquad\text{equivalently}\qquad
  \zeta_K(s)=\frac{2^s}{w_K}\sum_{c\in\mathrm{Cl}_K}Z_{L_c}(s).
\tag{3.7}
\]

*Proof.* In the embedding $K\hookrightarrow\mathbb C$, $|x|^2=2|\sigma(x)|^2$, while $N_{K/\mathbb Q}(x)=|\sigma(x)|^2$; hence $|x|^{-2s}=2^{-s}|N(x)|^{-s}$ for $x\in K^\times$. Every ideal in the class $c^{-1}$ has the form $\mathfrak b=(x)\mathfrak a_c^{-1}$ with $x\in\mathfrak a_c\setminus\{0\}$, unique up to units $u\in U_K$, and $N(\mathfrak b)=|N(x)|/N(\mathfrak a_c)$. Therefore
\[
  \sum_{0\ne x\in\mathfrak a_c}|N(x)|^{-s}
   =w_K\sum_{\mathfrak b\in[c^{-1}]}\bigl(N(\mathfrak b)N(\mathfrak a_c)\bigr)^{-s}
   =w_KN(\mathfrak a_c)^{-s}\zeta_{[c^{-1}]}(s),
\tag{3.8}
\]
where $\zeta_{[d]}(s):=\sum_{\mathfrak b\in[d]}N(\mathfrak b)^{-s}$ is the partial zeta function. By (1.2), scaling $\mathfrak a_c$ to $L_c=N(\mathfrak a_c)^{-1/2}\mathfrak a_c$ multiplies $|x|^{-2s}$ by $N(\mathfrak a_c)^s$, so
\[
  Z_{L_c}(s)=N(\mathfrak a_c)^s\cdot 2^{-s}\sum_{0\ne x\in\mathfrak a_c}|N(x)|^{-s}
   =2^{-s}w_K\zeta_{[c^{-1}]}(s).
\tag{3.9}
\]
Summing over $c$ and using $\sum_c\zeta_{[c]}(s)=\zeta_K(s)$ gives (3.7). $\square$

### 3.3 Ensemble theta function, functional equation and class number formula

Define the **class-group theta ensemble**
\[
  \Theta_K(t):=\sum_{c\in\mathrm{Cl}_K}\theta_{L_c}(t)
   =\sum_{c\in\mathrm{Cl}_K}\sum_{x\in L_c}e^{-\pi t|x|^2},\qquad t>0.
\tag{3.10}
\]

**Theorem 3.3.** Let $K$ be imaginary quadratic and $D=|D_K|$.
1. (Theta transformation)
\[
  \Theta_K(t)=\frac{1}{\sqrt D\,t}\,\Theta_K\!\left(\frac{1}{Dt}\right)\qquad(t>0).
\tag{3.11}
\]
2. (Mellin representation) For $\operatorname{Re}s>1$,
\[
  \int_0^\infty t^{s-1}\bigl(\Theta_K(t)-h_K\bigr)\,dt
   =\frac{w_K}{2}\Gamma_{\mathbb C}(s)\zeta_K(s),
   \qquad \Gamma_{\mathbb C}(s):=2(2\pi)^{-s}\Gamma(s).
\tag{3.12}
\]
3. (Completed functional equation) The completed Dedekind zeta $\Lambda_K(s):=D^{s/2}\Gamma_{\mathbb C}(s)\zeta_K(s)$ satisfies $\Lambda_K(s)=\Lambda_K(1-s)$ and extends meromorphically to $\mathbb C$ with simple poles at $s=0,1$ and no other poles.
4. (Class number formula)
\[
  \operatorname*{Res}_{s=1}\zeta_K(s)=\frac{2\pi h_K}{w_K\sqrt D}.
\tag{3.13}
\]

*Proof.* For each class, by (1.2), $\operatorname{vol}(L_c)=\sqrt D$ and the trace dual satisfies $L_c^\vee=D^{-1/2}L_{c^{-1}}$ up to a rotation (explicitly $L_c^\vee=\mathfrak D_K^{-1}N(\mathfrak a_c)^{1/2}\mathfrak a_c^{-1}$; replacing the representative of $c^{-1}$ by the fractional ideal $\mathfrak D_K^{-1}\mathfrak a_c^{-1}$ gives $L_{c^{-1}}=N(\mathfrak D_K^{-1}\mathfrak a_c^{-1})^{-1/2}\mathfrak D_K^{-1}\mathfrak a_c^{-1}=D^{1/2}N(\mathfrak a_c)^{1/2}\mathfrak D_K^{-1}\mathfrak a_c^{-1}=D^{1/2}L_c^\vee$, and any other representative changes $L_{c^{-1}}$ by a rotation). By (2.2),
\[
  \theta_{L_c}(t)=\frac{1}{\sqrt D\,t}\theta_{L_c^\vee}(1/t)
   =\frac{1}{\sqrt D\,t}\theta_{L_{c^{-1}}}(1/(Dt)).
\]
Summing over $c$ (and permuting $c\mapsto c^{-1}$) gives (3.11).

For (3.12), (3.4) and (3.7) give, for $\operatorname{Re}s>1$,
\[
  \int_0^\infty t^{s-1}(\Theta_K(t)-h_K)\,dt
   =\sum_c\pi^{-s}\Gamma(s)Z_{L_c}(s)
   =\pi^{-s}\Gamma(s)\frac{w_K}{2^s}\zeta_K(s)
   =\frac{w_K}{2}\cdot 2(2\pi)^{-s}\Gamma(s)\zeta_K(s),
\]
which is (3.12). To prove (3) let $A=\sqrt D$, so (3.11) reads $\Theta_K(t)=(At)^{-1}\Theta_K(1/(A^2t))$. Put $I(s)=\int_0^\infty t^{s-1}(\Theta_K(t)-h_K)dt=\frac{w_K}{2}\Gamma_{\mathbb C}(s)\zeta_K(s)$ and split at the fixed point $t=1/A$. Substituting $t=1/(A^2u)$ on $(0,1/A)$ as in the proof of Proposition 3.1 yields
\[
  I(s)=\int_{1/A}^\infty\bigl[t^{s-1}+A^{1-2s}t^{-s}\bigr](\Theta_K(t)-h_K)\,dt
       +\frac{h_K A^{-s}}{s(s-1)}.
\tag{3.14}
\]
The right side satisfies $I(s)=A^{1-2s}I(1-s)$ (interchange $s\leftrightarrow1-s$ in (3.14): the first two terms are interchanged and the last becomes $h_KA^{-(1-s)}/((1-s)(-s))=h_KA^{s-1}/(s(s-1))=A^{2s-1}h_KA^{-s}/(s(s-1))$). Hence
\[
  \Lambda_K(s)=D^{s/2}\Gamma_{\mathbb C}(s)\zeta_K(s)
   =\frac{2}{w_K}D^{s/2}I(s)
   =\frac{2}{w_K}D^{s/2}D^{1/2-s}I(1-s)=\Lambda_K(1-s).
\]
The analytic continuation and pole statement follow from (3.14); the only possible poles are at $s=0,1$ (from $s(s-1)$ and the integrals) and the functional equation exchanges them. Finally, as $t\to0^+$, (3.11) gives $\Theta_K(t)=h_K/(At)+O(e^{-c/t})$ (indeed $\Theta_K(1/(Dt))\to h_K$); hence $I(s)$ has residue $h_K/A$ at $s=1$. On the other hand $I(s)=\frac{w_K}{2}\Gamma_{\mathbb C}(s)\zeta_K(s)$ and $\Gamma_{\mathbb C}(1)=2(2\pi)^{-1}\Gamma(1)=1/\pi$, so the residue is $\frac{w_K}{2\pi}\operatorname{Res}_{s=1}\zeta_K$. Equating yields (3.13). $\square$

**Theorem 3.4 (Ensemble heat trace and exact remainder).** For imaginary quadratic $K$, with the rescaled tori $T_{L_c}=K_\infty/L_c$ of covolume $\sqrt D$,
\[
  \sum_{c\in\mathrm{Cl}_K}H_{L_c}(t)=\Theta_K\!\left(\frac{4\pi t}{D}\right)\qquad(t>0),
\tag{3.15}
\]
where $H_L(t)=\operatorname{Tr}e^{-t\Delta_L}$. Moreover, with $\sigma_c^2=\lambda_{\min}((\text{Gram matrix of }L_c^\vee))>0$ and $\theta_{\mathbb Z^2}(u):=\sum_{(m,n)\in\mathbb Z^2}e^{-u(m^2+n^2)}$,
\[
  \Theta_K(t)=\frac{h_K}{\sqrt D\,t}+R_K(t),\qquad
  R_K(t)=\frac{1}{\sqrt D\,t}\sum_{c\in\mathrm{Cl}_K}\sum_{0\ne y\in L_c^\vee}e^{-\pi|y|^2/t},
\tag{3.16}
\]
and the explicit bound
\[
  |R_K(t)|\le \frac{1}{\sqrt D\,t}\sum_{c\in\mathrm{Cl}_K}
    \bigl(\theta_{\mathbb Z^2}(\sigma_c^2/t)-1\bigr)
  =\frac{1}{\sqrt D\,t}\sum_{c\in\mathrm{Cl}_K}\bigl(4s_c+4s_c^2\bigr),
  \quad s_c:=\sum_{m\ge1}e^{-\pi\sigma_c^2m^2/t}.
\tag{3.17}
\]

*Proof.* Equation (3.15): by (3.1) and the scaling relation $L_c^\vee=D^{-1/2}L_{c^{-1}}$ of the proof of Theorem 3.3,
\[
  \sum_c H_{L_c}(t)=\sum_c\theta_{L_c^\vee}(4\pi t)
   =\sum_c\theta_{L_{c^{-1}}}(4\pi t/D)=\Theta_K(4\pi t/D).
\]
Equation (3.16) is the Poisson formula (2.2) for each $L_c$:
$\theta_{L_c}(t)=(\sqrt D\,t)^{-1}\bigl(1+\sum_{0\ne y\in L_c^\vee}e^{-\pi|y|^2/t}\bigr)$ because $\operatorname{vol}(L_c)=\sqrt D$. For the bound, write $y=B_cm$ with $B_c$ a basis matrix of $L_c^\vee$ and $m\in\mathbb Z^2\setminus\{0\}$; then $|y|^2\ge\sigma_c^2|m|^2$, so the inner sum is at most $\sum_{m\ne0}e^{-\pi\sigma_c^2|m|^2/t}=\theta_{\mathbb Z^2}(\sigma_c^2/t)-1=4s_c+4s_c^2$ where $s_c=\sum_{m\ge1}e^{-\pi\sigma_c^2m^2/t}$. $\square$

**Numerical confirmation (`imag_quadratic_checks.py`, `imag_quadratic_checks.txt`).** We computed reduced positive definite forms of discriminant $D$ and their ideals for $D\in\{-3,-4,-7,-8,-11,-15,-20,-23,-24,-40,-47,-52\}$ (class numbers $h=1,1,1,1,1,2,2,3,2,2,5,2$; $w=6$ for $D=-3$, $4$ for $D=-4$, $2$ otherwise). Table A of the output checks (3.7) at $s=2$ and $s=3$: the largest residual is $2\cdot10^{-30}$. Table B checks (3.11) at $t=1/\sqrt D,2/\sqrt D,1$: residuals $\le2\cdot10^{-30}$. Table C checks (3.15) at $t=0.01,0.05,0.2,1$: residuals $\le6\cdot10^{-30}$. Table D checks (3.16)--(3.17) at $t=0.1,0.2,0.5$: the ratio $|R_K|/\text{bound}$ is at most $1$ in every case (for square lattices it equals $1$, as all shortest vectors saturate the bound), e.g. $D=-24,t=0.1$ gives $R_K=0.3212565151$ with bound $0.68302359$. Table E checks (3.13) via $L(1,\chi_D)=2\pi h/(w\sqrt D)$ to $10^{-30}$, using the Hurwitz/digamma formula $L(1,\chi_D)=-\frac1D\sum_{r\bmod D}\chi_D(r)\psi(r/D)$. Table F is the determinant formula of §6.

---

## 4. Class-group characters and twisted Hecke theta identities

Let $K$ be imaginary quadratic and let $\psi:\mathrm{Cl}_K\to\mathbb C^\times$ be a character of the class group (an unramified Hecke character of finite order). Define
\[
  L(s,\psi):=\sum_{\mathfrak a\ne0}\psi([\mathfrak a])N(\mathfrak a)^{-s}
   =\sum_{c\in\mathrm{Cl}_K}\psi(c)\zeta_{[c]}(s)\qquad(\operatorname{Re}s>1),
\tag{4.1}
\]
and
\[
  \Theta_{K,\psi}(t):=\sum_{c\in\mathrm{Cl}_K}\psi(c)\theta_{L_c}(t)
   \qquad(t>0).
\tag{4.2}
\]

**Theorem 4.1 (Twisted theta and functional equation).** For every class-group character $\psi$ of an imaginary quadratic field $K$ with $D=|D_K|$:
1. For $\operatorname{Re}s>1$ (and by meromorphic continuation for all $s$ if $\psi$ is nontrivial),
\[
  \int_0^\infty t^{s-1}\Theta_{K,\psi}(t)\,dt
   =\frac{w_K}{2}\Gamma_{\mathbb C}(s)L(s,\bar\psi),
  \qquad
  L(s,\psi)=\frac{2^s}{w_K}\sum_{c\in\mathrm{Cl}_K}\bar\psi(c)Z_{L_c}(s).
\tag{4.3}
\]
2. For all $t>0$,
\[
  \Theta_{K,\psi}(t)=\frac{1}{\sqrt D\,t}\,\Theta_{K,\bar\psi}\!\left(\frac{1}{Dt}\right).
\tag{4.4}
\]
3. If $\psi\ne\mathbf 1$, then $\Lambda(s,\psi):=D^{s/2}\Gamma_{\mathbb C}(s)L(s,\psi)$ is entire and satisfies the Hecke functional equation
\[
  \Lambda(s,\psi)=\Lambda(1-s,\bar\psi).
\tag{4.5}
\]
If $\psi=\mathbf 1$, (4.5) is Theorem 3.3(3).

*Proof.* From (3.9), $\sum_c\bar\psi(c)Z_{L_c}(s)=2^{-s}w_K\sum_c\bar\psi(c)\zeta_{[c^{-1}]}(s)=2^{-s}w_K\sum_d\psi(d)\zeta_{[d]}(s)=2^{-s}w_KL(s,\psi)$, which gives the second identity of (4.3); the first follows by Mellin transformation (as in Theorem 3.3(2), using $\int_0^\infty t^{s-1}\theta_L(t)dt=\pi^{-s}\Gamma(s)Z_L(s)$ and the cancellation of the constant term $\sum_c\bar\psi(c)=0$ when $\psi$ is nontrivial). For (4.4), apply the Poisson identity for each $L_c$ as in Theorem 3.3:
\[
  \Theta_{K,\psi}(t)=\frac{1}{\sqrt D\,t}\sum_c\psi(c)\theta_{L_{c^{-1}}}\!\left(\frac{1}{Dt}\right)
   =\frac{1}{\sqrt D\,t}\sum_d\psi(d^{-1})\theta_{L_d}\!\left(\frac{1}{Dt}\right)
   =\frac{1}{\sqrt D\,t}\Theta_{K,\bar\psi}\!\left(\frac{1}{Dt}\right).
\]
Finally, (4.4) and the fixed-point substitution of Theorem 3.3(3) give $I_\psi(s)=D^{1/2-s}I_{\bar\psi}(1-s)$, where $I_\psi(s):=\int_0^\infty t^{s-1}\Theta_{K,\psi}(t)dt=\frac{w_K}{2}\Gamma_{\mathbb C}(s)L(s,\bar\psi)$. Multiplying by $D^{s/2}$ gives (4.5) after $\psi\leftrightarrow\bar\psi$. Since $L(s,\psi)$ is a finite linear combination of partial zeta functions, hence entire for nontrivial $\psi$, and $\Gamma_{\mathbb C}(s)$ is entire, $\Lambda(s,\psi)$ is entire and the functional equation exchanges $s$ and $1-s$. $\square$

**Numerical confirmation (`hecke_twisted_checks.py`, `hecke_twisted_checks.txt`).** We used the class group characters:
- $D=-15$: $h=2$, forms $(1,1,4)$ (principal) and $(2,1,2)$; $\psi=(\psi_0,-1)$;
- $D=-20$: $h=2$, forms $(1,0,5),(2,2,3)$; $\psi=(\psi_0,-1)$;
- $D=-24$: $h=2$, forms $(1,0,6),(2,0,3)$; $\psi=(\psi_0,-1)$;
- $D=-23$: $h=3$, forms $(1,1,6),(2,-1,3),(2,1,3)$; $\psi=(1,\zeta_3^2,\zeta_3)$ with $\zeta_3=e^{2\pi i/3}$.

For each, (4.5) was verified at $s=0.4,0.6,1.5$; all residuals are $\le 2.5\cdot10^{-23}$. Formula (4.4) was verified at $t=1/\sqrt D,2/\sqrt D$; residuals are $\le1.1\cdot10^{-25}$. For instance, at $D=-15$ the completed values are
$\Lambda(0.4,\psi)=\Lambda(0.6,\bar\psi)=0.310578773343854\ldots$ and
$\Lambda(1.5,\psi)=\Lambda(-0.5,\bar\psi)=0.354858225330168\ldots$, while at $D=-23$ the values are $0.539916207453757\ldots$ and $0.638342882155985\ldots$.

---

## 5. A sharp coincidence/obstruction theorem: Euclidean ideal-class ensembles versus $\zeta_K$

For a general number field $K$ of degree $n$, choose integral ideals $\mathfrak a_c$ in each ideal class $c\in\mathrm{Cl}_K$ and define
\[
  L_c:=N(\mathfrak a_c)^{-1/n}\mathfrak a_c\subset K_\infty,\qquad
  E_K(s):=\sum_{c\in\mathrm{Cl}_K}Z_{L_c}(s),\qquad
  E_K^\vee(s):=\sum_{c\in\mathrm{Cl}_K}Z_{L_c^\vee}(s).
\tag{5.1}
\]
Each $L_c$ has covolume $\sqrt D$: indeed scaling by $N(\mathfrak a_c)^{-1/n}$ multiplies the $n$-dimensional covolume by $N(\mathfrak a_c)^{-1}$ and $\operatorname{vol}(\mathfrak a_c)=N(\mathfrak a_c)\sqrt D$. The individual lattices $L_c$ (and hence $E_K$, $E_K^\vee$) depend on the choice of representatives $\mathfrak a_c$, but their covolumes, their pole locations and residues, and the trivial zeros $Z_{L_c}(-1)=0$ for $n=2$ do not (see Remark 5.2).

**Theorem 5.1 (Coincidence and obstruction).**
1. If $K$ is imaginary quadratic, then for the representatives chosen in (3.6) (and in fact for any choice, because a change of representative in the imaginary quadratic case is a rotation of $\mathbb C$ and leaves $Z_L$ invariant)
\[
  \sum_{c\in\mathrm{Cl}_K}Z_{L_c}(s)=\frac{w_K}{2^s}\,\zeta_K(s),
  \qquad\text{equivalently}\qquad 2^sE_K(s)=w_K\zeta_K(s),
\]
identically (Theorem 3.2); in particular $E_K$ determines $\zeta_K$ up to the elementary factor $2^s$ (there is no constant $c$ with $E_K=c\zeta_K$, since $w_K2^{-s}$ is nonconstant).
2. If $K$ is not imaginary quadratic, then for **every** choice of representatives there are no $c\in\mathbb C^\times$ and $a>0$ such that $E_K(s)=c\,a^s\zeta_K(s)$ as meromorphic functions.
3. For every number field $K$ and every choice of representatives, $E_K$ and $E_K^\vee$ extend meromorphically to $\mathbb C$, are holomorphic outside $s=n/2$, and have simple poles at $s=n/2$ with residues
\[
  \operatorname*{Res}_{s=n/2}E_K(s)
  =\operatorname*{Res}_{s=n/2}E_K^\vee(s)
  =\frac{h_K\pi^{n/2}}{\Gamma(n/2)\sqrt D},
\tag{5.2}
\]
and satisfy
\[
  \pi^{-s}\Gamma(s)E_K(s)=D^{-1/2}\pi^{-(n/2-s)}\Gamma\!\left(\frac n2-s\right)E_K^\vee\!\left(\frac n2-s\right).
\tag{5.3}
\]
In the imaginary quadratic case one may take $L_c^\vee=D^{-1/2}L_{c^{-1}}$ up to a rotation, hence $E_K^\vee(s)=D^sE_K(s)$ and (5.3) becomes the completed Dedekind functional equation of Theorem 3.3(3).

*Proof.* Statement 1 is Theorem 3.2. For (3), each $Z_{L_c}$ has, by Proposition 3.1, a single pole at $n/2$ with residue $\pi^{n/2}/(\Gamma(n/2)\sqrt D)$ and satisfies $\pi^{-s}\Gamma(s)Z_{L_c}(s)=D^{-1/2}\pi^{-(n/2-s)}\Gamma(n/2-s)Z_{L_c^\vee}(n/2-s)$. Summing over $c$ gives (5.3), and summing the residues gives (5.2). For (2): if $n\ne2$, then $E_K$ has a pole at $s=n/2$ (of residue (5.2), which is nonzero) whereas $\zeta_K$ has its unique pole at $s=1$ (and $n/2\ne1$); multiplication by a nonvanishing entire factor $c\,a^s$ cannot move a pole, so no relation $E_K=c\,a^s\zeta_K$ is possible. If $n=2$ and $K$ is real quadratic, then for every lattice $L\subset\mathbb R^2$, Proposition 3.1 gives $Z_L(-1)=0$; hence $E_K(-1)=0$. On the other hand $\zeta_K(-1)\ne0$: the completed zeta $\Lambda_K(s)=D^{s/2}\Gamma_{\mathbb R}(s)^2\zeta_K(s)$ satisfies $\Lambda_K(-1)=\Lambda_K(2)$; here $\Gamma_{\mathbb R}(-1)=\pi^{1/2}\Gamma(-1/2)=-2\sqrt\pi\ne0$, $D^{-1/2}>0$, and $\zeta_K(2)>0$ by the Euler product, so $\zeta_K(-1)\ne0$. Thus $E_K(-1)=0\ne c\,a^{-1}\zeta_K(-1)$ for every $c\ne0$ and $a>0$. $\square$

**Remark 5.2 (Representative dependence).** Changing an integral representative $\mathfrak a_c$ to another ideal $\lambda\mathfrak a_c$ in the same class ($\lambda\in K^\times$) changes the normalized lattice $L_c$ by the element $\lambda/|N_{K/\mathbb Q}\lambda|^{1/n}\in K_\infty$ of absolute norm $1$; this is a rotation when $K$ is imaginary quadratic (so $Z_{L_c}$ is unchanged), but a nontrivial norm-one linear map in general. Thus $E_K$ depends on the choice of representatives for general $K$, while the pole location $s=n/2$, the residue (5.2), and the trivial zeros at negative integers (in particular $E_K(-1)=0$ for $n=2$) are independent of that choice. This representative dependence is itself a further obstruction to proportionality with $\zeta_K$ for non-imaginary-quadratic $K$. Numerically, for the representatives of §6, $K=\mathbb Q(\sqrt2)$ ($h=1$) has $E_K(2)/\zeta_K(2)=0.610262\ldots$ while $E_K(3)/\zeta_K(3)=0.268088\ldots$; for $\mathbb Q(\sqrt5)$ these ratios are $1.040476\ldots$ and $0.410529\ldots$; for $\mathbb Q(\sqrt{26})$ ($h=2$) they are $0.455872\ldots$ and $0.245701\ldots$ (`real_quadratic_checks.txt`). Also $\zeta_K(-1)=1/12$ ($D=8$), $1/30$ ($D=5$), $25/6$ ($D=104$) whereas each $Z_L(-1)=0$.

The obstruction can also be read at $s=1$: for real quadratic $K$ ($w_K=2$), (3.13) and (5.2) give
\[
  \frac{\operatorname{Res}_{s=1}\zeta_K(s)}{\operatorname{Res}_{s=1}E_K(s)}
   =\frac{2R_K}{\pi},
\tag{5.5}
\]
which equals $0.561099\ldots$ for $D=8$, $0.306349\ldots$ for $D=5$, and $1.472144\ldots$ for $D=104$; in particular the naive normalization $E_K\stackrel{?}{=}\zeta_K$ already fails at the residue. That $2R_K/\pi\ne1$ for all real quadratic fields follows from the trivial-zero obstruction, without needing transcendence of $e^{\pi/2}$.

**Interpretation.** The additive adelic theta identity (Theorem 2.1) is discriminant-only data. The Dedekind zeta function, on the other hand, combines the Minkowski lattice with the multiplicative norm, whose level sets are not Euclidean spheres in dimension $n\ne2$; the equality in Theorem 5.1(1) is a dimension-two accident because $|x|^2=2|N_{K/\mathbb Q}(x)|$ for imaginary quadratic $K$. For general $K$, one must incorporate the unit lattice (Hecke's theta function); the Euclidean ensemble $E_K$ is not $\zeta_K$.

---

## 6. Unit lattices, real quadratic partial zetas, and explicit Shintani identities

For real quadratic $K=\mathbb Q(\sqrt d)$ ($d>1$ squarefree), let $\varepsilon>1$ be the fundamental unit (of norm $\pm1$), with embeddings $\varepsilon_1=\varepsilon$, $\varepsilon_2=\pm1/\varepsilon$. The group $U_K=\{\pm\varepsilon^m:m\in\mathbb Z\}$ acts on $K_\infty^\times=\mathbb R^\times\times\mathbb R^\times$ by multiplication and scales the absolute ratio
\[
  r(x):=\left|\frac{x_1}{x_2}\right|
  \quad\text{by}\quad
  r(\varepsilon x)=\varepsilon^2r(x)
  \quad\text{(since }|\varepsilon_1/\varepsilon_2|=\varepsilon^2\text{)}.
\tag{6.1}
\]
Consequently
\[
  \mathcal F_K:=\{x\in K_\infty^\times:1\le r(x)<\varepsilon^2,\ x_1>0\}
\tag{6.2}
\]
is a fundamental domain for the action of $U_K$ on $K_\infty^\times/\{\pm1\}$ (and for the multiplicative action on $K^\times$ modulo signs).

**Proposition 6.1 (Unit-lattice partial zetas).** Let $K$ be real quadratic, let $\mathfrak a$ be a fractional ideal, and let $U_K=\{\pm\varepsilon^m\}$. Then for $\operatorname{Re}s>1$,
\[
  \sum_{\mathfrak b\in[\mathfrak a^{-1}]}N(\mathfrak b)^{-s}
   =N(\mathfrak a)^s\sum_{0\ne x\in\mathfrak a/U_K}|N_{K/\mathbb Q}(x)|^{-s}
   =N(\mathfrak a)^s\sum_{\substack{0\ne x\in\mathfrak a\\x\in\mathcal F_K}}|N(x)|^{-s},
\tag{6.3}
\]
and, in particular, for $\mathfrak a=\mathcal O_K$ (the principal class),
\[
  \zeta_{[1]}(s)=\sum_{\substack{0\ne\alpha\in\mathcal O_K\\1\le |\alpha_1/\alpha_2|<\varepsilon^2,\ \alpha_1>0}}
    |N(\alpha)|^{-s}.
\tag{6.4}
\]

*Proof.* Every integral ideal $\mathfrak b$ in class $[\mathfrak a^{-1}]$ is of the form $\mathfrak b=(x)\mathfrak a^{-1}$ with $x\in\mathfrak a\setminus\{0\}$; the generator $x$ is unique up to $U_K$, and $N(\mathfrak b)=|N(x)|/N(\mathfrak a)$. Summing over $\mathfrak b$ gives the first equality; (6.2) selects exactly one representative in each $U_K$-orbit (up to sign, which does not affect $|N|$), giving the second. $\square$

### 6.1 Explicit Shintani-cone identities

For $a\ge1$ define the indefinite binary quadratic form
\[
  Q_a(p,q):=p^2-apq-q^2,\qquad D_a:=a^2+4,
\tag{6.5}
\]
of discriminant $D_a$. Its roots are $\rho_a=(a+\sqrt{a^2+4})/2>0$ and $\rho_a'=(a-\sqrt{a^2+4})/2=-1/\rho_a<0$; $\rho_a$ is a unit of norm $-1$ in the order $\mathbb Z[\rho_a]$ of discriminant $D_a$. For $a=1$ this is $\mathbb Q(\sqrt5)$ with $\rho_1=\varphi$, and for $a=10$ it is $\mathbb Q(\sqrt{26})$ with $\rho_{10}=5+\sqrt{26}$ (since $\sqrt{104}=2\sqrt{26}$).

**Proposition 6.2 (Shintani cone sums as partial zetas).**
1. For $a=1$ ($K=\mathbb Q(\sqrt5)$, $h_K=1$), the cone $q\ge1$, $p\ge\lceil 2q\rceil$ (i.e. $p/q\ge2=a+1/a$) parametrizes $\mathcal O_K\setminus\{0\}$ modulo units up to the single boundary orbit, and
\[
  S_1(s):=\sum_{q\ge1}\ \sum_{p\ge2q}\bigl(p^2-pq-q^2\bigr)^{-s}
   =\zeta_K(s)\qquad(\operatorname{Re}s>1),
\tag{6.6}
\]
in particular $S_1(3)=\zeta(3)L(3,\chi_5)$.
2. For $a=10$ ($K=\mathbb Q(\sqrt{26})$, $h_K=2$), the cone $q\ge1$, $p\ge\lceil(101/10)q\rceil$ parametrizes the elements of $\mathcal O_K$ in the principal class modulo units, and
\[
  S_{10}(s):=\sum_{q\ge1}\ \sum_{p\ge\lceil(101q/10)\rceil}
     \bigl(p^2-10pq-q^2\bigr)^{-s}
   =\zeta_{[1]}(s),
\tag{6.7}
\]
in particular
\[
  S_{10}(3)=\zeta_{[1]}(3)
   =\frac{\zeta(3)L(3,\chi_{104})+L(3,\chi_8)L(3,\chi_{13})}{2},
\tag{6.8}
\]
where the second equality is the closed-form factorization of the companion report (`smxvday9w/m1`), used here as an input and verified numerically. Consequently the other class satisfies
\[
  \zeta_{[\mathfrak p_2]}(3)=\zeta_K(3)-S_{10}(3)
   =\frac{\zeta(3)L(3,\chi_{104})-L(3,\chi_8)L(3,\chi_{13})}{2}.
\tag{6.9}
\]

*Proof (sketch of the cone parametrization).* For $Q_a(p,q)=N_{\mathbb Q(\sqrt{a^2+4})/\mathbb Q}(p-q\rho_a)$ with $\rho_a$ a norm $-1$ unit, the automorphism group of $Q_a$ is generated by the matrix $M_a=\begin{pmatrix}a&1\\1&0\end{pmatrix}$ (which corresponds to multiplication by $\rho_a'=-1/\rho_a$ and acts on slopes by $t\mapsto a+1/t$). Standard reduction theory for indefinite binary quadratic forms (equivalently, the continued-fraction tiling of the positive cone by the unit action) shows that the closed cone $p/q\ge a+1/a$, $q>0$ selects a unique representative of each orbit of totally positive elements modulo the subgroup $\langle\varepsilon^2\rangle$ of totally positive units, with the boundary ray corresponding to the orbit of the unit; the boundary convention $p\ge\lceil(a+1/a)q\rceil$ includes each boundary point exactly once. Since $p/q\ge a+1/a>\rho_a$, both embeddings of $p-q\rho_a$ are positive. Summing $|N|^{-s}=Q_a(p,q)^{-s}$ gives (6.6)--(6.7). For $a=10$, the class number is $2$ (verified via $h=\sqrt{104}L(1,\chi_{104})/(2\log(5+\sqrt{26}))=2$ in `real_quadratic_checks.txt`), the principal class corresponds to $p-q\rho_{10}\in\mathcal O_K$, and (6.8) is the input formula from `smxvday9w/m1`; (6.9) follows from $\zeta_K=\zeta_{[1]}+\zeta_{[\mathfrak p_2]}$ and $\zeta_K(3)=\zeta(3)L(3,\chi_{104})$. $\square$

**Numerical confirmation (`real_quadratic_checks.py`, `real_quadratic_checks.txt`).** Direct lattice enumeration in the fundamental domain (6.2) for $X=500,2000,8000$ (keeping $|N|\le X$) gives:
\[
\begin{array}{c|ccc|c}
K & X=500 & X=2000 & X=8000 & \zeta_K(3)\\ \hline
\mathbb Q(\sqrt2) & 1.1520265895 & 1.1520277629 & 1.1520278364 & 1.1520278413\\
\mathbb Q(\sqrt5) & 1.0275471727 & 1.0275479583 & 1.0275480084 & 1.0275480117\\
\mathbb Q(\sqrt{26})\text{ (principal)} & 1.0204343664 & 1.0204352184 & 1.0204352717 & S_{10}=1.0204352752
\end{array}
\]
The truncation error decays like $C X^{-2}$ (ratios of successive errors $\approx16$ when $X$ quadruples), as expected from the pole of the partial zeta at $s=1$ and the quadratic count of lattice points. The $X=8000$ value for $\mathbb Q(\sqrt{26})$ differs from the closed form $S_{10}$ by $-3.54\cdot10^{-9}$, entirely accounted for by the tail. Moreover $\zeta_K(3)=1.166340790576636\ldots$ and $S_{10}(3)+\zeta_{[\mathfrak p_2]}(3)=1.16634078703\ldots$ at $X=8000$, matching to the same tail.

**Additive versus multiplicative roles of units.** The additive theta identity (2.1) does not involve units; the multiplicative partial zeta (6.4) requires the unit fundamental domain, and the regulator $R_K$ appears in the residue (3.13) of $\zeta_K$ (for real quadratic $K$, $w_K=2$ and $\operatorname{Res}_{s=1}\zeta_K=2h_KR_K/\sqrt D$). This is the precise sense in which the passage from $\mathbb A_K/K$ to $\mathbb A_K^\times/K^\times$ introduces class group and units.

---

## 7. Determinants, Kronecker limit, and the determinant product formula

For a flat torus $T_L=\mathbb R^2/L$ with Laplacian $\Delta_L$, (3.2) gives the spectral zeta $\zeta_{\Delta,L}(s)=(4\pi^2)^{-s}Z_{L^\vee}(s)$. Since $Z_{L^\vee}(0)=-1$ (Proposition 3.1),
\[
  \zeta_{\Delta,L}(0)=-1,\qquad
  \zeta_{\Delta,L}'(0)=\log(4\pi^2)+Z_{L^\vee}'(0),\qquad
  \det{}'(\Delta_L):=\exp\bigl(-\zeta_{\Delta,L}'(0)\bigr)
   =\frac{1}{4\pi^2}e^{-Z_{L^\vee}'(0)}.
\tag{7.1}
\]

We recall the classical Kronecker limit formula (used here only as a cross-check; the product formula below is proved independently).

**Classical Lemma 7.1 (Kronecker limit formula; Hecke).** Write a 2-dimensional lattice in the form $L=\lambda(\mathbb Z+\tau\mathbb Z)$ with $\lambda>0$, $\tau=x+iy$, $y>0$; then $V=\operatorname{vol}(L)=\lambda^2y$. With $\eta(\tau)=e^{\pi i\tau/12}\prod_{n\ge1}(1-e^{2\pi in\tau})$,
\[
  Z_L'(0)=2\log\frac{\lambda}{2\pi}-4\log|\eta(\tau)|.
\tag{7.2}
\]
For $L=\mathbb Z^2$ ($\lambda=1,\tau=i$) this reads $Z_{\mathbb Z^2}'(0)=-2\log(2\pi)-4\log\eta(i)=-2.621065851823\ldots$ using $\eta(i)=\Gamma(1/4)/(2\pi^{3/4})$; this is verified to 30 digits in `determinant_checks.txt` and `kron_limit_demo.txt`.

**Theorem 7.2 (Determinant product for imaginary quadratic fields).** Let $K$ be imaginary quadratic with $D=|D_K|$, $h=h_K$, $w=w_K$, and $L_c$ as in (3.6). Then
\[
  \prod_{c\in\mathrm{Cl}_K}\det{}'(\Delta_{L_c})
   =\Bigl(\frac{D}{8\pi^2}\Bigr)^{h_K}e^{-w_K\zeta_K'(0)}.
\tag{7.3}
\]

*Proof.* By (7.1) and the scaling relation $L_c^\vee=D^{-1/2}L_{c^{-1}}$,
\[
  \sum_c\zeta_{\Delta,L_c}(s)
   =(4\pi^2)^{-s}\sum_c Z_{L_c^\vee}(s)
   =(4\pi^2)^{-s}D^s\sum_c Z_{L_c}(s)
   =(4\pi^2)^{-s}D^s\frac{w_K}{2^s}\zeta_K(s)
   =w_K\Bigl(\frac{D}{8\pi^2}\Bigr)^s\zeta_K(s).
\tag{7.4}
\]
Here we used that scaling by $D^{-1/2}$ in dimension $2$ multiplies $Z_L(s)$ by $(D^{-1/2})^{-2s}=D^s$, and Theorem 3.2. Differentiating at $s=0$ gives
\[
  \sum_c\zeta_{\Delta,L_c}'(0)
   =w_K\Bigl(\log\frac{D}{8\pi^2}\,\zeta_K(0)+\zeta_K'(0)\Bigr).
\]
Now $\zeta_K(0)=-h_K/w_K$: indeed $\Lambda_K(s)=D^{s/2}\Gamma_{\mathbb C}(s)\zeta_K(s)$ satisfies $\Lambda_K(s)=\Lambda_K(1-s)$; as $s\to0$, $\Gamma_{\mathbb C}(s)=2(2\pi)^{-s}\Gamma(s)\sim2/s$, so $\Lambda_K(s)\sim2\zeta_K(0)/s$, while as $s\to0$, $\Lambda_K(1-s)\sim D^{1/2}\Gamma_{\mathbb C}(1)\operatorname{Res}_{s=1}\zeta_K/(-s)=-2h_K/(w_Ks)$ by (3.13); hence $\zeta_K(0)=-h_K/w_K$. Substituting gives
\[
  \sum_c\zeta_{\Delta,L_c}'(0)
   =w_K\Bigl(\log\frac{D}{8\pi^2}\Bigl(-\frac{h_K}{w_K}\Bigr)+\zeta_K'(0)\Bigr)
   =-h_K\log\frac{D}{8\pi^2}+w_K\zeta_K'(0).
\]
Exponentiating with a minus sign yields (7.3). $\square$

**Numerical confirmation (`imag_quadratic_checks.txt`, Table F; `determinant_checks.txt`).** For the 12 fields $D=-3,-4,-7,-8,-11,-15,-20,-23,-24,-40,-47,-52$, the left side $\sum_c\zeta_{\Delta,L_c}'(0)$ and the right side $h\log(8\pi^2/D)+w\zeta_K'(0)$ agree to $\le3.2\cdot10^{-30}$ (using $\zeta_K'(0)=\zeta'(0)L(0,\chi_D)+\zeta(0)L'(0,\chi_D)$ and Hurwitz derivatives for $L'(0,\chi_D)$). Individual values for $D=-3,-4,-7,-15$ are, e.g.,
\[
  \prod_c\det{}'(\Delta_{L_c})=
  \begin{cases}
   0.616181860072910112\ldots,& D=-3,\\
   0.69660196484283843\ldots,& D=-4,\\
   0.876720352594820712\ldots,& D=-7,\\
   1.34296093334986897\ldots,& D=-15.
  \end{cases}
\]
The individual Kronecker formula (7.2) was independently checked against the direct theta/Mellin derivative formula
\[
  Z_L'(0)=\int_T^\infty\frac{\theta_L(t)-1}{t}\,dt
   +\frac1V\int_{1/T}^\infty\bigl(\theta_{L^\vee}(u)-1\bigr)\,du
   -\frac1{VT}-\log T-\gamma-\log\pi
\tag{7.5}
\]
(which follows by differentiating (3.5) with a general split point $T$), for all classes of $D=-3,-4,-7,-8,-11,-15,-23$; agreement is $\le1.2\cdot10^{-29}$ (`determinant_checks.txt`).

**Remark 7.3 (General number fields).** For general $K$ the class-group Euclidean ensemble $E_K$ is not $\zeta_K$ (Theorem 5.1), so the analogue of (7.3) requires Hecke's theta function with the unit lattice; we leave its explicit form open (see §9).

---

## 8. Additive versus multiplicative adelic models: explicit comparison

We summarise the two adelic models side by side; this is the conceptual output of the exact identities proved above.

| | additive adelic KK | multiplicative adelic KK |
|---|---|---|
| compact group | $\mathbb A_K/K$ (additive) | $C_K^1=\ker|\cdot|_{\mathbb A}\subset \mathbb A_K^\times/K^\times$ |
| dual group | $K$ via $\alpha\mapsto\psi_K(\alpha x)$ | finite-order Hecke characters (class-group/ray characters; see §§4,6 and companion works) |
| canonical measure | product self-dual $dx$, total volume $|D_K|$ (Lemma 1.2); normalized $dx/|D_K|$ of volume 1 | Haar probability on $C_K^1$ |
| exact Poisson/theta | $\theta_{\mathfrak a}(t)=\operatorname{vol}(\mathfrak a)^{-1}t^{-n/2}\theta_{\mathfrak a^\vee}(1/t)$ (Thm. 2.1) | class-group theta $\Theta_K(t)$ (Thm. 3.3), twisted $\Theta_{K,\psi}$ (Thm. 4.1), unit-lattice partial zetas (Prop. 6.1) |
| arithmetic seen | only $D_K$ and different $\mathfrak D_K^{-1}$ (additive lattice) | class group, units/regulator, Hecke $L$-functions, partial zetas |
| Dedekind zeta | not directly | imaginary quadratic: $\zeta_K(s)=\frac{2^s}{w_K}\sum_c Z_{L_c}(s)$; real quadratic: unit lattice required |
| determinant | (2.1) only | $\prod_c\det'(\Delta_{L_c})=(D/(8\pi^2))^{h}e^{-w\zeta_K'(0)}$ (imag. quadratic, Thm. 7.2) |

**Proposition 8.1 (Additive theta on $\mathbb A_K/K$ vs. lattice theta).** The adelic Poisson identity (1.4) for $f=\mathbf 1_{\widehat{\mathcal O}_K}\otimes g_\infty$ is equivalent to the lattice theta identity (2.1); the total volume of $\mathbb A_K/K$ in the product self-dual measure is $|D_K|$, not $1$, and normalizing the measure to total mass $1$ removes the factor $|D_K|^{-1}$ from Poisson summation. In particular, no class-group or unit data enters the additive model.

**Proposition 8.2 (Multiplicative adelic theta and the imaginary-quadratic coincidence).** The multiplicative theta function attached to the ideal-class ensemble is (3.10), and its Mellin transform is (3.12). The equality $\Theta_K=\sum_c\theta_{L_c}$ produces $\zeta_K$ exactly when $K$ is imaginary quadratic, because then $|x|^2=2|N_{K/\mathbb Q}(x)|$ identifies the Euclidean level sets with norm level sets; for any other $K$ the Euclidean ensemble $E_K$ differs from $\zeta_K$ by Theorem 5.1.

**Remark 8.3 (Relation to the KK conductor spectral zeta).** The spectral zeta of the multiplicative adelic KK operator on $C_{\mathbb Q}^1$ is $\sum_{\chi\ne\mathbf1}(N_\chi/R)^{-2s}=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)$ (`smxvenfuf/m3`). Its number-field analogue sums over primitive finite-order Hecke characters of conductor $\mathfrak f$ (direction (a)/(b) of this swarm). The present report computes the complementary *geometric/analytic* side: the theta/Poisson and ideal-class-torus realization of $\zeta_K$ and its class-group twists, which is the input needed to compare any local-global product of KK spectral zetas with Hecke $L$-functions. We do not address the conductor counting itself here (it is the direction of `m4`).

**Remark 8.4 (No canonical Euler product from the ideal-class ensemble).** For imaginary quadratic $K$, (3.7) expresses $\zeta_K$ as a **sum** over ideal classes of Epstein zetas of the same covolume, not as a product. The Euler product of $\zeta_K$ arises from the Hecke/Dirichlet factorization $\zeta_K(s)=\zeta(s)L(s,\chi_D)$ for quadratic $K$ (standard input), not from the flat-torus ensemble. Together with Theorem 5.1 this shows that the Euclidean ideal-class tori cannot supply a local-global product formula for the number-field KK zeta outside the imaginary quadratic coincidence.

---

## 9. Proved / computed / open ledger

### 9.1 Proved in this report (complete proofs above)

1. Lemma 1.1 (Minkowski lattice covolumes and trace duals).
2. Lemma 1.2 (self-dual additive measure on $\mathbb A_K$ has $\operatorname{vol}(\mathbb A_K/K)=|D_K|$; adelic Poisson summation).
3. Theorem 2.1 (exact additive adelic/lattice theta identity for every number field and fractional ideal).
4. Proposition 3.1 (Epstein zeta functional equation, partial residues, trivial zeros $Z_L(0)=-1$, $Z_L(-m)=0$).
5. Theorem 3.2 (imaginary quadratic class-group theta identity $\zeta_K(s)=\frac{2^s}{w_K}\sum_c Z_{L_c}(s)$).
6. Theorem 3.3 (ensemble theta transformation, Mellin representation, completed Dedekind functional equation, class number formula).
7. Theorem 3.4 (ensemble heat trace identity and explicit exponentially small remainder bound).
8. Theorem 4.1 (twisted class-group theta identity and Hecke functional equation $\Lambda(s,\psi)=\Lambda(1-s,\bar\psi)$).
9. Theorem 5.1 (coincidence for imaginary quadratic; sharp obstruction for all other number fields; pole/residue and dual-ensemble functional equation for general $K$).
10. Proposition 6.1 (unit-lattice representation of real quadratic partial zetas).
11. Proposition 6.2 (Shintani-cone identification of $S_1$ with $\zeta_{\mathbb Q(\sqrt5)}$ and $S_{10}$ with the principal partial zeta of $\mathbb Q(\sqrt{26})$, modulo the standard reduction-theory step).
12. Theorem 7.2 (determinant product formula for imaginary quadratic fields) and the individual formula (7.1) modulo the classical Kronecker limit formula 7.1 (derivation of the product formula is independent of it).

### 9.2 Computed / certified

- Direct box-enumeration checks of (2.1) for 5 fields at 3 values of $t$, residuals $<10^{-48}$ (`poisson_theta.txt`).
- Checks of (3.7), (3.11), (3.15), (3.16)--(3.17), (3.13), and (7.3) for 12 imaginary quadratic fields $D\in\{-3,-4,-7,-8,-11,-15,-20,-23,-24,-40,-47,-52\}$, residuals $10^{-30}$--$10^{-31}$ in 30-digit arithmetic (`imag_quadratic_checks.txt`).
- Checks of (4.4)--(4.5) for $D=-15,-20,-24,-23$ (including the order-3 character of $\mathrm{Cl}_{\mathbb Q(\sqrt{-23})}$), residuals $\le2.5\cdot10^{-23}$ (`hecke_twisted_checks.txt`).
- Direct unit-fundamental-domain sums for $\mathbb Q(\sqrt2),\mathbb Q(\sqrt5),\mathbb Q(\sqrt{26})$ at $s=3$ up to $X=8000$; comparison with $S_{10}$ and the L-value factorization; $E_K(s)$ vs $\zeta_K(s)$ ratios and $\zeta_K(-1)$; class number check for $\mathbb Q(\sqrt{26})$ (`real_quadratic_checks.txt`).
- Independent verification of the individual Kronecker limit formula (7.2) against the theta/Mellin derivative (7.5) for all classes of 7 imaginary quadratic fields, residuals $\le1.2\cdot10^{-29}$ (`determinant_checks.txt`).
- Closed-form check $Z_{\mathbb Z^2}'(0)=-2\log(2\pi)-4\log\eta(i)$ to 30 digits (`kron_limit_demo.txt`).

### 9.3 Standard inputs used (not reproved here)

- **Kronecker limit formula** (7.2): classical (Hecke 1920); used only for the individual determinant cross-check, not for the product formula (7.3).
- **Dirichlet factorization** $\zeta_K(s)=\zeta(s)L(s,\chi_D)$ for quadratic fields and evaluation of $L(s,\chi_D)$ by Hurwitz zeta / digamma: standard; used for numerical evaluation and for the explicit L-value factorization quoted from `smxvday9w/m1`.
- **Reduction theory of indefinite binary quadratic forms / Shintani cone decomposition**: used in Proposition 6.2 to identify the cone $p/q\ge a+1/a$ with a fundamental domain; the numerical checks at $X=500,2000,8000$ confirm it to $10^{-9}$ (tail-limited) for $a=1,10$.
- **m1 factorization** $S_{10}=(\zeta(3)L(3,\chi_{104})+L(3,\chi_8)L(3,\chi_{13}))/2$ and $h(\mathbb Q(\sqrt{26}))=2$: taken from accepted report `.ultramath/smxvday9w/m1/report.md` and independently checked numerically here.
- No hypothesis such as RH, GRH, PNT for number fields, or zero-free regions is used anywhere; all results are unconditional. The only analytic inputs are standard properties of $\Gamma$, $\eta$, and Poisson summation.

### 9.4 Open / not claimed

- A canonical local-global product formula for the number-field KK spectral zeta (direction (c), `m7`) is not addressed; our Theorem 5.1 shows that the flat-torus Euclidean ensemble cannot furnish one outside imaginary quadratic fields.
- Explicit determinant product formulas for general $K$ (with unit lattice/regulator) are not proved; only the imaginary quadratic case is complete.
- The exact representative-independent normalization of $E_K$ for general $K$ (Remark 5.2) and its relation to Hecke's theta function with units remain to be developed.
- Higher-degree explicit checks of (2.1) beyond the cubic field $\mathbb Q(\sqrt[3]{2})$ and of the class number formula for non-quadratic fields are not performed.
- The Shintani-cone parametrization in Proposition 6.2 is proved only by quoting standard reduction theory plus numerical verification; a fully self-contained elementary proof for $a=10$ would be desirable.
- Relation of the determinant product (7.3) to the conductor-counted KK spectral zeta of `m4` (via $\zeta_K'(0)$ and functional equations) is an interesting next step.

---

## 10. Reproducibility

All scripts are run from this directory with `python3` and `mpmath`/`sympy`/`numpy` (checked versions: mpmath 1.3.0, sympy 1.14.0, numpy 2.5.3). To reproduce:
```bash
python3 poisson_theta.py > poisson_theta.txt
python3 imag_quadratic_checks.py > imag_quadratic_checks.txt
python3 hecke_twisted_checks.py > hecke_twisted_checks.txt
python3 real_quadratic_checks.py > real_quadratic_checks.txt
python3 determinant_checks.py > determinant_checks.txt
python3 kron_limit_demo.py > kron_limit_demo.txt
```
The scripts use only relative imports (`numfield_tools.py` in the same directory) and write nothing outside this member directory.

---

### Appendix A. Quick reference of the exact formulas

\[
\begin{aligned}
  \operatorname{vol}(\mathcal O_K)&=\sqrt{|D_K|},\qquad
  \operatorname{vol}(\mathfrak a)=N(\mathfrak a)\sqrt{|D_K|},\qquad
  \mathfrak a^\vee=\mathfrak D_K^{-1}\mathfrak a^{-1},\\
  \vartheta_{\mathfrak a}(t)&:=\sum_{x\in\mathfrak a}e^{-\pi t|x|^2}
   =\frac{1}{\operatorname{vol}(\mathfrak a)t^{n/2}}\vartheta_{\mathfrak a^\vee}(1/t),\\
  \zeta_K(s)&=\frac{2^s}{w_K}\sum_{c\in\mathrm{Cl}_K}Z_{L_c}(s)
   \quad(K\text{ imaginary quadratic}),\\
  Z_L(s)&=\sum_{0\ne x\in L}|x|^{-2s},\qquad
   \pi^{-s}\Gamma(s)Z_L(s)=V^{-1}\pi^{-(n/2-s)}\Gamma(n/2-s)Z_{L^\vee}(n/2-s),\\
  \Theta_K(t)&=\sum_c\vartheta_{L_c}(t)=\frac1{\sqrt D\,t}\Theta_K\!\left(\frac1{Dt}\right),\qquad
  \zeta_K(0)=-\frac{h_K}{w_K},\quad
  \operatorname*{Res}_{s=1}\zeta_K=\frac{2\pi h_K}{w_K\sqrt D},\\
  \Lambda(s,\psi)&=D^{s/2}\Gamma_{\mathbb C}(s)L(s,\psi)=\Lambda(1-s,\bar\psi)
   \quad(\psi\in\widehat{\mathrm{Cl}_K},\ \psi\ne\mathbf1),\\
  \prod_{c\in\mathrm{Cl}_K}\det{}'(\Delta_{L_c})
   &=\Bigl(\frac{|D_K|}{8\pi^2}\Bigr)^{h_K}e^{-w_K\zeta_K'(0)}
   \quad(K\text{ imaginary quadratic}).
\end{aligned}
\]
