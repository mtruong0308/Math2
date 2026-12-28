# Osterwalder–Schrader reduction for fractional $\Phi^4_3$ accumulation points

**Swarm `smy4920nh`, member `m7` (direction D1).**

This report is a self-contained reduction and gap audit for the interacting fractional
$\Phi^4_3$ measures of Duch–Gubinelli–Rinaldi (DGR) and for the Osterwalder–Schrader
(OS) reconstruction. All measure-theoretic statements are for explicitly defined Borel
probability measures on $\mathcal S'(\mathbb R^d)$; no formal continuum path integral is
used. The main new pieces are:

1. **A quantitative moment-to-OS0 theorem.** The DGR quartic exponential moment
   \[
   M(\theta):=\int_{\mathcal S'(\mathbb R^d)} e^{\theta\|A_{a,b}\phi\|_{L^2}^4}\,d\mu(\phi)<\infty,
   \qquad A_{a,b}=M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a},
   \tag{1.1}
   \]
   implies the Eckmann–Epstein distribution axiom OS0 with explicit exponent $(n!)^{1/4}$,
   explicit constants and an explicit Schwartz seminorm. It also gives entire analyticity
   of all Schwinger functions in the test functions and exponential integrability
   $e^{c|\phi(f)|^{4/3}}$ for all $c>0$. This supplies directly the regularity input
   needed for DGR's (1.3); no separate stretched-exponential estimate is assumed.
2. **Sharp Gaussian rigidity.** A centered Gaussian measure satisfying (1.1) is
   necessarily $\delta_0$; in particular no Gaussian measure with nonzero covariance
   satisfies (1.1). Hence DGR's assertion that (1.3) excludes Gaussian limits is valid for
   every non-degenerate Gaussian law. The degenerate law $\delta_0$ also satisfies (1.3);
   we record this precisely (an extra non-degeneracy/variance lower bound is needed if
   “Gaussian” is taken to include $\delta_0$).
3. **Exact symmetry audit of DGR accumulation points.** Besides translation invariance
   and reflection positivity, every DGR accumulation point is invariant under the
   hyperoctahedral group $B_3$ (all signed coordinate permutations), under field parity
   $\phi\mapsto-\phi$, and is reflection invariant. Consequently full Euclidean invariance
   is equivalent to invariance under one rotation $R_{e_3}(\alpha)$ with
   $\alpha/\pi\notin\mathbb Q$ (or to $SO(3)$ invariance); this isolates the continuous
   rotation gap in a minimal form.
4. **Exact remaining gap.** For DGR accumulation points in $d=3$, $s\in(3/4,1]$, OS0,
   OS2, OS3, translation invariance, coordinate reflections and $B_3$ symmetry are proved;
   the only missing OS ingredients are continuous $O(3)$ rotation invariance (OS1) and
   the cluster property/unique vacuum (OS4). If both are added, the full Wightman axioms
   follow from the OS reconstruction theorem. In $d=1$, $O(1)=B_1$, so only clustering is
   missing; in $d=2$ one irrational rotation plus $B_2$ gives $O(2)$.
5. **Sharpness (independence) examples.** Two explicit measures satisfying all the
   listed DGR properties show that neither open property follows from the others:
   * a bounded, non-Gaussian, mixing, reflection-positive $B_3$-symmetric field on
     $\mathbb R^3$ with the full quartic exponential moment (1.1), which is not
     $O(3)$-invariant;
   * a non-Gaussian random constant field, which is $O(3)$-invariant and satisfies (1.1)
     but fails clustering (a random-constant construction was also recorded by member
     `m1` in the same swarm; we verify it independently and cite it as a shared check).

All quantitative claims are checked by `verify.py` (output in `verify_output.txt`).
Primary sources and what was read are recorded in `sources.md`.

---

## 1. Setup, hypotheses and the OS axioms

Let $d\ge1$ and let $\mathcal S(\mathbb R^d)$ be the real Schwartz space (complexifications
are indicated by a subscript $\mathbb C$). A **measure** means a Borel probability measure
on $\mathcal S'(\mathbb R^d)$. For a measure $\mu$ we write
\[
\phi(f):=\langle \phi,f\rangle,\qquad
S_n^\mu(f_1\otimes\cdots\otimes f_n):=\int_{\mathcal S'(\mathbb R^d)}\prod_{i=1}^n\phi(f_i)\,d\mu(\phi)
\tag{1.2}
\]
whenever the integral exists. For scalar fields the product commutes, so $S_n^\mu$ is
symmetric under permutations (OS3) automatically once the moments exist.

Define, for $j=1,\dots,d$,
\[
(\theta_j x)_k=\begin{cases}-x_k,&k=j,\\ x_k,&k\ne j,\end{cases}
\qquad
(\theta_j\phi)(f):=\phi(f\circ\theta_j),
\]
and write $\Theta_j$ also for the induced transformation of functions of $\phi$:
$(\Theta_j F)(\phi):=F(\theta_j\phi)$. Let $\tau_a$ be spatial translation,
$(\tau_a\phi)(f)=\phi(f(\cdot-a))$. Let $O(d)$ act by $(\rho\phi)(f)=\phi(f\circ\rho^{-1})$
(or the equivalent inverse convention; invariance is unaffected). Let $B_d\subset O(d)$ be
the hyperoctahedral group of signed permutation matrices (all coordinate permutations and
sign changes), so $B_1=O(1)=\{\pm1\}$ and $|B_d|=2^d d!$.

We use the following hypotheses.

* **(EM) Quartic exponential moment.** There exist $a,b\ge0$ and $\theta>0$ such that
  \[
  M(\theta)=\int e^{\theta\|A_{a,b}\phi\|_{L^2}^4}\,d\mu(\phi)<\infty,
  \qquad A_{a,b}=M_{(1+|\cdot|)^{-b}}(1-\Delta)^{-a}.
  \tag{EM}
  \]
  Here $(1-\Delta)^{-a}$ is the Fourier multiplier $(1+|\xi|^2)^{-a}$ and $M_w$ is
  multiplication by $w$. This is exactly the norm appearing in DGR (1.3).

* **(T) Translation invariance.** $\tau_a\mu=\mu$ for every $a\in\mathbb R^d$.

* **(RP) Reflection positivity and reflection invariance.** $\theta_1\mu=\mu$ (and
  similarly for the other coordinate hyperplanes when needed), and for every finite
  exponential cylinder
  \[
  F(\phi)=\sum_{k=1}^K c_k e^{i\phi(g_k)},\qquad c_k\in\mathbb C,\ g_k\in C_c^\infty(\{x\in\mathbb R^d:x_1>0\}),
  \]
  one has
  \[
  \int \overline{(\Theta_1 F)(\phi)}\,F(\phi)\,d\mu(\phi)\ge0.
  \tag{RP}
  \]
  (The extension to polynomials in half-space fields is Lemma 4.1 below.)

* **(ROT) Full Euclidean rotational invariance.** $\rho\mu=\mu$ for every $\rho\in O(d)$.

* **(CL) Clustering.** For all $n,m\ge0$ and all $f_i,g_j\in\mathcal S(\mathbb R^d)$,
  \[
  S_{n+m}^\mu(f_1\otimes\cdots\otimes f_n\otimes \tau_a g_1\otimes\cdots\otimes \tau_a g_m)
  \longrightarrow S_n^\mu(f_1\otimes\cdots\otimes f_n)\,S_m^\mu(g_1\otimes\cdots\otimes g_m)
  \tag{CL}
  \]
  as $|a|\to\infty$ (one may equivalently require this along Euclidean time or along all
  directions; we keep the strong all-direction form when stating independence).

We use the OS axioms in the form recalled by Gubinelli–Hofmanová (GH), which is the
Eckmann–Epstein variant:

* **OS0 (distribution property).** $S_0=1$ and there are a continuous Schwartz seminorm
  $\|\cdot\|_s$ and $\beta>0$ such that
  \[
  |S_n(f_1\otimes\cdots\otimes f_n)|\le (n!)^\beta\prod_{i=1}^n\|f_i\|_s
  \qquad(n\ge1).
  \tag{OS0}
  \]
* **OS1 (Euclidean invariance).** $S_n$ is invariant under $\mathbb R^d\rtimes O(d)$.
* **OS2 (reflection positivity).** For all finite sequences $f_n\in C_c^\infty(U_+^n;\mathbb C)$
  (with $U_+=\{x_1>0\}$ and finitely many nonzero terms),
  \[
  \sum_{n,m\ge0}S_{n+m}(\theta_1 f_n\otimes f_m)\ge0.
  \tag{OS2}
  \]
* **OS3 (symmetry).** $S_n(f_1\otimes\cdots\otimes f_n)=S_n(f_{\pi(1)}\otimes\cdots\otimes f_{\pi(n)})$
  for all permutations $\pi$.
* **OS4 (clustering).** The cluster property (CL) (for Schwinger functions).

Eckmann–Epstein (Theorem 2 and Corollary 3 of [EE79], as quoted in [GH21, §5]) prove that
OS0–OS3 are the Schwinger functions of a uniquely determined system of time-ordered
products of relativistic quantum fields; if Euclidean invariance in OS1 is replaced by
invariance under Euclidean translations (in particular time translation), the conclusion
is a quantum theory with a unitary time evolution, possibly lacking full Poincaré
invariance. Adding clustering gives the unique-vacuum Wightman framework. We use this
theorem exactly in this form and do not reprove it.

---

## 2. Theorem 2.2: quartic exponential moments imply quantitative OS0 and analyticity

We first record a deterministic inequality.

**Lemma 2.1.** For every $n\in\mathbb N_{>0}$, $\theta>0$ and $x\ge0$,
\[
x^n\le \left(\frac{n}{4e\theta}\right)^{n/4}e^{\theta x^4}.
\tag{2.1}
\]
Consequently, if $Z\ge0$ is a random variable with $M=\mathbb E[e^{\theta Z^4}]<\infty$, then
\[
\mathbb E[Z^n]\le \left(\frac{n}{4e\theta}\right)^{n/4}M
\le (n!)^{1/4}(4\theta)^{-n/4}M.
\tag{2.2}
\]
Here we used $n!\ge(n/e)^n$ for $n\ge1$.

*Proof.* Maximize $x\mapsto x^n e^{-\theta x^4}$: the maximum is at
$x^4=n/(4\theta)$ and equals $(n/(4e\theta))^{n/4}$. This gives (2.1) and (2.2). ∎

**Theorem 2.2 (quartic moment ⇒ OS0 and analyticity).** Assume (EM) for some
$a,b\ge0$ and $\theta>0$, and set
\[
\|f\|_{a,b}:=\|(1+|x|)^b(1-\Delta)^a f\|_{L^2(\mathbb R^d)}.
\tag{2.3}
\]
Then:

1. For every $f\in\mathcal S(\mathbb R^d;\mathbb C)$, $\phi(f)$ is defined $\mu$-a.e.,
   and all its moments are finite; $S_0^\mu=1$. For every $n\ge1$ and all
   $f_1,\dots,f_n\in\mathcal S(\mathbb R^d;\mathbb C)$,
   \[
   \bigl|S_n^\mu(f_1\otimes\cdots\otimes f_n)\bigr|
   \le M(\theta)\,(4\theta)^{-n/4}(n!)^{1/4}\prod_{i=1}^n\|f_i\|_{a,b}.
   \tag{2.4}
   \]
   Since $(1+|x|)^b(1-\Delta)^a$ maps $\mathcal S(\mathbb R^d)$ continuously into itself
   and $\mathcal S(\mathbb R^d)\subset L^2(\mathbb R^d)$, the seminorm (2.3) is a
   continuous Schwartz seminorm. Thus the Schwinger functions satisfy OS0 with
   $\beta=1/4$ (and hence with any $\beta>1/4$ after enlarging the constant).
2. For every $f\in\mathcal S(\mathbb R^d;\mathbb C)$ and every $c>0$,
   \[
   \mathbb E_\mu\!\left[e^{c|\phi(f)|^{4/3}}\right]<\infty.
   \tag{2.5}
   \]
3. The characteristic functional $Z(f):=\mathbb E_\mu[e^{i\phi(f)}]$ and the Laplace
   functional $L(f):=\mathbb E_\mu[e^{\phi(f)}]$ are entire on
   $\mathcal S(\mathbb R^d;\mathbb C)$, with
   \[
   |Z(f)|,\ |L(f)|\le M(\theta)^{1/4}
   \exp\!\left(\frac{3}{4}\theta^{-1/3}\|f\|_{a,b}^{4/3}\right).
   \tag{2.6}
   \]
   In particular the Schwinger functions are complex-multilinear entire forms in the test
   functions and satisfy the OS0 growth bound on every complex direction.

*Proof.* Let $A=A_{a,b}$. Since (EM) is finite, $Z:= \|A\phi\|_{L^2}<\infty$ $\mu$-a.e.
For $f\in\mathcal S(\mathbb R^d;\mathbb C)$ put
\[
g:= (A^*)^{-1}f = (1+|x|)^b(1-\Delta)^a f.
\tag{2.7}
\]
Because $f$ is Schwartz and $(1-\Delta)^a$ preserves $\mathcal S$ for every real $a$,
$g$ is a Schwartz function up to the polynomial factor $(1+|x|)^b$; it therefore belongs
to $L^2(\mathbb R^d)$ (choose the Schwartz decay rate larger than $b+d/2$). Moreover
$A^*g=f$ where $A^*=(1-\Delta)^{-a}M_{(1+|\cdot|)^{-b}}$. Hence, for $\mu$-a.e. $\phi$
(where $A\phi$ is an $L^2$ function),
\[
\phi(f)=\langle A\phi,g\rangle_{L^2},
\qquad
|\phi(f)|\le Z\,\|g\|_{L^2}=Z\|f\|_{a,b}.
\tag{2.8}
\]
For $n\ge1$ and $f_1,\dots,f_n$, set $g_i=(A^*)^{-1}f_i$.
Generalized Hölder with exponent $n$ gives
\[
\mathbb E\!\left[\prod_{i=1}^n|\phi(f_i)|\right]
\le \prod_{i=1}^n\left(\mathbb E|\phi(f_i)|^n\right)^{1/n}
\le \prod_{i=1}^n \Bigl(\|g_i\|_{L^2}\bigl(\mathbb E[Z^n]\bigr)^{1/n}\Bigr)
=\Bigl(\prod_{i=1}^n\|g_i\|_{L^2}\Bigr)\,\mathbb E[Z^n].
\]
Using (2.2),
\[
\bigl|S_n^\mu(f_1\otimes\cdots\otimes f_n)\bigr|
\le \prod_{i=1}^n\|g_i\|_{L^2}\cdot (n!)^{1/4}(4\theta)^{-n/4}M(\theta),
\]
which is (2.4). This also proves existence of all moments.

For (2.5), write $X=|\phi(f)|\le Z\|g\|$. For any $c>0$, Young's inequality
$ab\le a^4/4+3b^{4/3}/4$ with $a=\theta^{1/4}Z$ and
$b=c\theta^{-1/4}\|g\|$ gives
\[
cX\le \frac{\theta}{4}Z^4+\frac34 c^{4/3}\theta^{-1/3}\|g\|^{4/3}.
\]
Hence $\mathbb E[e^{cX}]\le \mathbb E[e^{\theta Z^4/4}]\,e^{\frac34 c^{4/3}\theta^{-1/3}\|g\|^{4/3}}<\infty$;
by Hölder, $\mathbb E[e^{\theta Z^4/4}]\le M(\theta)^{1/4}$.
For $e^{cX^{4/3}}$, use $X^{4/3}\le Z^{4/3}\|g\|^{4/3}$ and Young's inequality with
exponents $3$ and $3/2$:
\[
cX^{4/3}\le \frac{\theta}{4}Z^4+C'(c,\theta)\|g\|^2,
\]
so $\mathbb E[e^{cX^{4/3}}]\le M(\theta)^{1/4}e^{C'(c,\theta)\|g\|^2}<\infty$.
Taking $c=1$ in the first display gives
$\mathbb E[e^X]\le M(\theta)^{1/4}e^{\frac34\theta^{-1/3}\|g\|^{4/3}}$.
Finally, for complex $f$, $|e^{i\phi(f)}|=e^{-\operatorname{Im}\phi(f)}\le e^{|\phi(f)|}$
and $|e^{\phi(f)}|\le e^{|\phi(f)|}$; the bound with $c=1$ gives (2.6) uniformly in
complex $f$ (since $\|g\|_{L^2}$ is computed with the complex modulus). Integrability
for all scaled complex arguments gives entireness by Morera/dominated convergence. ∎

**Remark 2.3.** (i) The proof is a direct adaptation of the moment-to-OS0 argument of
Gubinelli–Hofmanová [GH21, Proposition 5.1], which starts from a stretched exponential
moment and obtains an OS0 bound with an exponent depending on the stretched exponent.
Here the quartic exponential moment (1.1) is used directly and yields the explicit
exponent $1/4$. No priority is claimed for the method; the exact statement (2.4) for
the DGR norm and its constants are what is needed below.

(ii) The hypothesis $a,b\ge0$ is not restrictive for DGR, whose (1.3) holds for all
sufficiently large $a,b>0$ and some small $\theta>0$. Note also that the proof works
for any real $a$ for which $(1-\Delta)^a$ maps $\mathcal S$ to itself (all real $a$).

---
## 3. Theorem 3.1: Gaussian rigidity from quartic moments

We define a **Gaussian measure** on $\mathcal S'(\mathbb R^d)$ to be a centered Borel
probability measure whose characteristic functional has the form
$\mathbb E_\mu[e^{i\phi(f)}]=e^{-\frac12 C(f,f)}$ for a continuous positive semidefinite
symmetric bilinear form $C$ on $\mathcal S(\mathbb R^d)$. The law $\delta_0$ corresponds
to $C=0$.

**Theorem 3.1 (Gaussian rigidity).** Let $\mu$ be a Gaussian measure on
$\mathcal S'(\mathbb R^d)$ satisfying (EM) for some $a,b\ge0$ and $\theta>0$. Then
$C=0$ and $\mu=\delta_0$.

*Proof.* Suppose $C\ne0$. Then there exists $f\in\mathcal S(\mathbb R^d)$ with
$\sigma^2:=C(f,f)>0$, so $X:=\phi(f)\sim N(0,\sigma^2)$. Put
$g=(A_{a,b}^*)^{-1}f$ as in (2.7). On the ($\mu$-full) event $\|A_{a,b}\phi\|_{L^2}<\infty$
we have $X=\langle A_{a,b}\phi,g\rangle_{L^2}$ and hence, by Cauchy–Schwarz,
\[
\|A_{a,b}\phi\|_{L^2}\ge \frac{|X|}{\|g\|_{L^2}}.
\]
Therefore
\[
\int e^{\theta\|A_{a,b}\phi\|_{L^2}^4}\,d\mu(\phi)
\ge \int \exp\!\left(\frac{\theta}{\|g\|_{L^2}^4}X^4\right)d\mu(\phi).
\tag{3.1}
\]
For any $c>0$ and any centered Gaussian $X\sim N(0,\sigma^2)$ with $\sigma>0$,
\[
\mathbb E[e^{cX^4}]
\ge \sum_{M=1}^\infty\int_M^{M+1}
e^{cx^4}\frac{e^{-x^2/(2\sigma^2)}}{\sqrt{2\pi}\,\sigma}\,dx
\ge \sum_{M=1}^\infty \frac{1}{\sqrt{2\pi}\,\sigma}
e^{cM^4-(M+1)^2/(2\sigma^2)}=\infty,
\tag{3.2}
\]
because the exponents tend to $+\infty$ as $M\to\infty$. Taking
$c=\theta/\|g\|_{L^2}^4>0$ contradicts finiteness of (EM). Hence $C=0$ and
$\mu=\delta_0$. ∎

**Remark 3.2 (DGR non-Gaussianity).** DGR [DGR, proof of Theorem 1.1] write that
non-Gaussianity follows from (1.3) “as Gaussian measures cannot integrate functions
exhibiting super-exponential growth.” Theorem 3.1 makes this exact: (1.3) excludes every
centered Gaussian with **nonzero covariance**, while the degenerate law $\delta_0$ also
satisfies (1.3) because $\|A_{a,b}0\|_{L^2}=0$. Thus:
* if “Gaussian” means non-degenerate Gaussian, DGR's conclusion is immediate;
* if “Gaussian” includes $\delta_0$, an additional non-degeneracy input (for example a
  uniform lower bound $\operatorname{Var}_\nu(\phi(f))\ge c\|f\|^2$ for some $f$, or a
  separate nontriviality proof for the limiting family) is logically needed.
This is a precision point about the stated proof, not a claim that the DGR limit is
trivial; it is included in the audit because the same issue applies to any argument that
deduces non-Gaussianity from a quartic moment alone.

---

## 4. OS2 from reflection positivity (extension to polynomial half-space functions)

**Lemma 4.1.** Assume (EM), $\theta_1\mu=\mu$, and (RP) on exponential cylinder
functions supported in the half-space $U_+=\{x_1>0\}$. Then for every polynomial $G$ in
finitely many fields $\phi(f_1),\dots,\phi(f_N)$ with $f_i\in C_c^\infty(U_+;\mathbb C)$,
\[
\int_{\mathcal S'(\mathbb R^d)}\overline{(\Theta_1G)(\phi)}\,G(\phi)\,d\mu(\phi)\ge0.
\tag{4.1}
\]
In particular, taking $G=\sum_{n=0}^N\phi^{\otimes n}(f_n)$ for test functions
$f_n$ supported in $U_+^n$ (extended multilinearly from products of one-variable
half-space fields) gives
\[
\sum_{n,m\ge0}S_{n+m}^\mu(\theta_1 f_n\otimes f_m)\ge0.
\tag{4.1'}
\]
Thus $S_n^\mu$ satisfy OS2.

*Proof.* First take real $f_1,\dots,f_N\in C_c^\infty(U_+)$ and a polynomial
$G(\phi)=G(\phi(f_1),\dots,\phi(f_N))$. By (EM) and Theorem 2.2, $G\in L^2(\mu)$. Let
$\nu_N$ be the law of the vector $(\phi(f_1),\dots,\phi(f_N))$ on $\mathbb R^N$; it is
a finite Borel measure. The linear span of the exponential functions
$x\mapsto e^{it\cdot x}$, $t\in\mathbb R^N$, is dense in $L^2(\nu_N)$: if
$h\in L^2(\nu_N)$ is orthogonal to all of them, then the finite complex measure
$h\,d\nu_N$ has identically zero Fourier transform, hence is zero, so $h=0$ a.e.
Consequently there are finite exponential sums
\[
G_k(\phi)=\sum_{j}c_{k,j}e^{i\phi(g_{k,j})},\qquad
g_{k,j}\ \text{real linear combinations of }f_1,\dots,f_N\text{ (supported in }U_+),
\]
with $G_k\to G$ in $L^2(\mu)$, and by reflection invariance $\Theta_1G_k\to\Theta_1G$ in
$L^2(\mu)$. Each $G_k$ is a finite exponential cylinder supported in $U_+$, so (RP) gives
$\int\overline{\Theta_1G_k}\,G_k\,d\mu\ge0$. Passing to the limit gives
$\int\overline{\Theta_1G}\,G\,d\mu\ge0$. Complex test functions and multilinear
polarization follow by linearity and continuity; the Schwarz kernel/linear span of
tensor products of one-variable test functions is dense in the relevant test spaces.
Taking \(G=\sum_{n=0}^N\phi^{\otimes n}(f_n)\) yields (4.1'). ∎

**Remark 4.2.** Reflection invariance $\theta_1\mu=\mu$ is automatic for the DGR
approximations (the torus Gibbs measures and their radial embeddings are invariant under
coordinate reflections) and for both examples below. Without $\theta_1$-invariance, one
should either assume RP directly for all polynomial half-space functions or add
$\theta_1\mu=\mu$; all conclusions below use the invariant version.

---

## 5. Transfer matrix, clustering and the OS reconstruction reduction

We recall the standard Hilbert-space content of OS reconstruction needed to state the
gap precisely. Let $\mu$ satisfy (EM), (T) in the time direction and (RP). Let
$\mathcal P_+$ be the complex vector space of polynomials in $\phi(f)$ with
$f\in C_c^\infty(U_+;\mathbb C)$. By Lemma 4.1,
\[
\langle G,H\rangle_{\mathrm{OS}}
:=\int \overline{(\Theta_1 G)(\phi)}\,H(\phi)\,d\mu(\phi)
\tag{5.1}
\]
is a positive semidefinite Hermitian form; quotienting by null vectors and completing
gives the OS Hilbert space $\mathcal H_{\mathrm{OS}}$ with cyclic vector
$\Omega=[1]$. The Euclidean time translation gives a self-adjoint contraction semigroup
$T(t)=e^{-tH_{\mathrm{OS}}}$, $t\ge0$, with $H_{\mathrm{OS}}\ge0$ and
$T(t)\Omega=\Omega$ (Osterwalder–Schrader; see [OS73, OS75], [GJ87, §6.1],
[EE79], [GH21, §5]). If full Euclidean invariance (ROT) holds, the Euclidean group
representation passes to a unitary representation of the Poincaré group on the
Minkowski continuation and the OS reconstruction gives the Wightman axioms. With only
time translation invariance, Eckmann–Epstein still give a quantum theory with unitary
time evolution but possibly without full Poincaré covariance [EE79], [GH21, §5].

**Proposition 5.1 (spectral clustering criterion).** In the above OS Hilbert space:
1. The cluster property (OS4/CL) is equivalent to
   $\ker H_{\mathrm{OS}}=\mathbb C\Omega$ (uniqueness of the OS vacuum in the cyclic
   space), equivalently to $T(t)\to|\Omega\rangle\langle\Omega|$ strongly as
   $t\to\infty$.
2. Exponential clustering in Euclidean time,
   \[
   \bigl|\langle F,T(t)G\rangle_{\mathrm{OS}}
   -\langle F,\Omega\rangle\langle\Omega,G\rangle\bigr|
   \le C_{F,G}e^{-mt}\qquad(t\ge0),
   \tag{5.2}
   \]
   holds for all half-space field vectors iff $H_{\mathrm{OS}}$ has a spectral gap
   $m>0$ above $0$ on the orthogonal complement of $\Omega$.

*Proof.* This is the spectral theorem for the self-adjoint operator $H_{\mathrm{OS}}\ge0$:
$T(t)=e^{-tH_{\mathrm{OS}}}$ converges strongly as $t\to\infty$ to the orthogonal
projection onto $\ker H_{\mathrm{OS}}$; if $\ker H_{\mathrm{OS}}=\mathbb C\Omega$ this
projection is $|\Omega\rangle\langle\Omega|$, giving clustering for all
$F,G\in\mathcal H_{\mathrm{OS}}$. Conversely, a nonzero vector
$v\in\ker H_{\mathrm{OS}}\cap\Omega^\perp$ can be approximated by a half-space field
vector $G$ (cyclicity), and $\langle G,T(t)G\rangle_{\mathrm{OS}}\not\to
\langle G,\Omega\rangle\langle\Omega,G\rangle$. The exponential statement is the usual
spectral gap criterion: $\|T(t)|_{\Omega^\perp}\|\le e^{-mt}$ iff
$\operatorname{dist}(\operatorname{spec}(H_{\mathrm{OS}}),\allowbreak\{0\})>0$ on
$\Omega^\perp$; apply Cauchy–Schwarz. ∎

This proposition makes the clustering gap concrete: for the DGR measures one must prove
either $\ker H_{\mathrm{OS}}=\mathbb C\Omega$ (cluster property), or the stronger
spectral gap statement; neither is contained in DGR's theorem or in GH's stochastic
quantization proof (GH explicitly list clustering as missing [GH21, §5 intro]).

**Theorem 5.2 (OS/Wightman reduction for measures on $\mathcal S'$).**
Let $\mu$ be a Borel probability measure on $\mathcal S'(\mathbb R^d)$ satisfying
(EM), (T), (RP), (ROT) and (CL). Then its Schwinger functions $S_n^\mu$ satisfy
OS0–OS4; by the OS/Eckmann–Epstein reconstruction theorem there is a scalar Wightman
quantum field theory on $\mathbb R^{1,d-1}$ whose Schwinger functions are
$S_n^\mu$, with Poincaré covariance, spectrum condition, Wightman positivity, locality
and unique vacuum.

More precisely, the hypotheses enter as follows:
\[
\begin{array}{c|c}
\text{OS axiom} & \text{source}\\
\hline
\text{OS0} & \text{(EM) by Theorem 2.2, exponent }(n!)^{1/4}\\
\text{OS1} & \text{(T)+(ROT)}\\
\text{OS2} & \text{(RP) by Lemma 4.1}\\
\text{OS3} & \text{automatic for scalar measures when moments exist}\\
\text{OS4} & \text{(CL), equivalently Proposition 5.1(1) in the OS Hilbert space.}
\end{array}
\]

If (ROT) is dropped, (EM)+(T)+(RP) still give OS0, OS2, OS3, translation invariance
under $\mathbb R^d$ and (when the measure has the lattice symmetry $B_d$) invariance
under $B_d$; Eckmann–Epstein give at most a quantum theory with unitary (time and
space) translations and positive energy, not the full Poincaré/Lorentz covariance or
tube analyticity of Wightman functions. If (CL) is dropped, (EM)+(T)+(RP)+(ROT) give
OS0–OS3 and all Wightman axioms except possibly the uniqueness of the vacuum.

*Proof.* Apply Theorem 2.2, Lemma 4.1 and the standard reconstruction theorem
as recalled in §1 and [EE79, GH21, OS73, OS75]; the clustering equivalence is
Proposition 5.1. ∎

**Remark 5.3 (What is and is not new in Theorem 5.2).** The reconstruction theorem
itself is classical [OS73, OS75, EE79, GJ87]. The content added here is: (i) the
quantitative derivation of OS0 directly from the exact DGR quartic moment norm with
explicit $(n!)^{1/4}$ growth; (ii) the explicit checklist and the sharp two-gap audit
for DGR below; (iii) the symmetry reductions and independence examples in §§6–7. We do
not claim a new reconstruction theorem.

---

## 6. Application to the DGR fractional $\Phi^4_3$ accumulation points

Let $d=3$, $s\in(3/4,1]$, $m>0$, $\lambda>0$, and let $(\hat\nu_{\varepsilon,M})$ be the
tight family of DGR [DGR, Theorem 1.1], with accumulation point $\nu$. DGR define (for
$\varepsilon\in2^{-\mathbb N_0}$, $M\in\mathbb N_+$)
\[
\nu_{\varepsilon,M}(d\varphi)=\frac{1}{Z_{\varepsilon,M}}
\exp\bigl\{-S_{\varepsilon,M}(\varphi)\bigr\}\prod_{x\in\mathbb T^3_{\varepsilon,M}}d\varphi(x),
\tag{6.1}
\]
where
\[
S_{\varepsilon,M}(\varphi)
=2\varepsilon^3\sum_{x\in\mathbb T^3_{\varepsilon,M}}
\Bigl[\frac12\varphi(x)(-\Delta_\varepsilon)^s\varphi(x)
+\frac{m^2}{2}\varphi(x)^2+\frac{\lambda}{4}\varphi(x)^4-\frac{r_{\varepsilon,M}}2\varphi(x)^2\Bigr],
\tag{6.2}
\]
$(-\Delta_\varepsilon)^s$ is the spectral fractional power of the nearest-neighbor
lattice Laplacian, and $\hat\nu_{\varepsilon,M}$ is obtained by embedding the periodic
lattice field in $\mathcal S'(\mathbb R^3)$ through a radial Fourier multiplier
$\hat\theta(\varepsilon|k|)$ (DGR (2.37)). DGR prove:

* the family $(\hat\nu_{\varepsilon,M})$ is tight on $\mathcal S'(\mathbb R^3)$;
* every accumulation point $\nu$ is translation invariant, reflection positive and
  satisfies
  \[
  \int_{\mathcal S'(\mathbb R^3)}
  e^{\theta\|(1+|\cdot|)^{-b}(1-\Delta)^{-a}\phi\|_{L^2}^4}\,\nu(d\phi)<\infty
  \tag{6.3}
  \]
  for sufficiently large $a,b>0$ and sufficiently small $\theta>0$;
* DGR's theorem asserts that every accumulation point is non-Gaussian; see Remark 3.2
  for the exact centered-Gaussian content of the quartic-moment argument and the
  $\delta_0$ precision caveat.

DGR write that these are inherited from Gubinelli–Hofmanová [GH21] and that the full
verification of OS axioms, especially rotation invariance, remains open; GH explicitly
list clustering as missing as well.

### 6.1 What is now proved for every DGR accumulation point

**Corollary 6.1 (DGR OS audit).** For any accumulation point $\nu$ as above:

1. **(EM) holds.** Take $a,b>0$ and $\theta>0$ from (6.3). Theorem 2.2 applies verbatim
   and yields OS0 with $\beta=1/4$:
   \[
   \bigl|S_n^\nu(f_1\otimes\cdots\otimes f_n)\bigr|
   \le C^n (n!)^{1/4}\prod_{i=1}^n\|f_i\|_{a,b},
   \tag{6.4}
   \]
   with $C=\max(1,M(\theta))(4\theta)^{-1/4}$ and
   $\|f\|_{a,b}=\|(1+|x|)^b(1-\Delta)^a f\|_{L^2}$.
   In particular all Schwinger functions exist as tempered distributions of the required
   growth, all characteristic/Laplace functionals are entire, and
   $\mathbb E_\nu[e^{c|\phi(f)|^{4/3}}]<\infty$ for all $c>0$, $f\in\mathcal S$.
2. **OS2 holds** by DGR's reflection positivity and Lemma 4.1. (DGR's reflection
   positivity is inherited from the lattice Gibbs measures as in GH; the lattice and
   the radial embedding are invariant under all coordinate reflections, hence
   $\theta_j\nu=\nu$. Equivalently, $B_3$ conjugates one coordinate reflection to all
   three, so RP in one coordinate direction implies RP in all three.)
3. **OS3 holds** automatically for the scalar measure.
4. **OS1 holds for translations and for the discrete group $B_3$**, and is equivalent
   to full $O(3)$ invariance (see Lemmas 6.2–6.3 below).
5. **OS4 (clustering) is not known** and is not a consequence of the other properties
   (Example 7.3 below).
6. **Non-Gaussianity** follows from Theorem 3.1 if the limit is not $\delta_0$; see
   Remark 3.2 for the precise logical statement.

Consequently, **all OS axioms except continuous $O(3)$ rotation invariance (inside OS1)
and clustering (OS4) are established for DGR accumulation points** in $d=3$,
$s\in(3/4,1]$. The same OS0 argument applies verbatim to the $d=1,2$ extensions claimed
by DGR. If $O(3)$ invariance and clustering are added, Theorem 5.2 produces a full
Wightman quantum field theory.

**Remark on analyticity.** Theorem 2.2 proves entire analyticity of the Schwinger
functions in the test functions (and of the characteristic/Laplace functionals) for
every DGR accumulation point, without any symmetry assumption. Analyticity of the
Wightman functions in Minkowski tube domains is not an additional probabilistic
hypothesis: in the OS reconstruction theorem it follows from OS0–OS3 once full
Euclidean invariance is available. Thus the rotation gap is the only analyticity
obstruction as well; without it one has the test-function analyticity of Theorem 2.2
and at most the time-domain analyticity from the transfer semigroup, not the full
Lorentzian tube domain.

### 6.2 Hyperoctahedral symmetry, parity, and the minimal missing rotation

**Lemma 6.2 (symmetry of DGR accumulation points).** Every accumulation point $\nu$ of
the DGR family (6.1) is invariant under:
* every translation of $\mathbb R^3$;
* every coordinate reflection $\theta_j$ and every restricted orthogonal symmetry, i.e.
  the full hyperoctahedral group $B_3$ of signed coordinate permutations;
* the field parity $\phi\mapsto-\phi$.

*Proof.* The lattice torus $\mathbb T^3_{\varepsilon,M}$ with nearest-neighbor edges
is invariant under every signed coordinate permutation; the operator
$(-\Delta_\varepsilon)^s$ is defined by functional calculus from the invariant
nearest-neighbor Laplacian, so its quadratic form is $B_3$-invariant. The onsite
potential $\frac{m^2}{2}\varphi^2+\frac{\lambda}{4}\varphi^4-\frac{r_{\varepsilon,M}}2\varphi^2$
is $B_3$-invariant and even in $\varphi$. Hence each lattice Gibbs measure
$\nu_{\varepsilon,M}$ is $B_3$-invariant and field-parity invariant. The embedding
multiplier $\hat\theta(\varepsilon|k|)$ in DGR (2.37) is radial in the spatial momentum
$k$, hence commutes with $B_3$ and with $\varphi\mapsto-\varphi$. Weak limits preserve
invariance under continuous linear symmetries, so every accumulation point has these
symmetries. Translation invariance is DGR's theorem (proved as in GH). In particular
all odd Schwinger functions of $\nu$ (with real test functions) vanish. ∎

For $d=1$, note $B_1=O(1)=\{\pm1\}$; thus if the DGR construction extends to
$d=1,s\in(1/4,1]$ (DGR state that the proof extends to $d=1,2,s\in(d/4,1]$ without
substantial modifications), **full Euclidean invariance is already proved** in $d=1$,
leaving only clustering. In $d=2$, $B_2$ contains the reflections and the rotation by
$\pi/2$, so the only continuous rotation gap is one irrational-angle rotation. The
same OS0 estimate (2.4) applies componentwise to DGR's $O(n)$-symmetric vector models
(DGR §2.6), with the vector-valued OS reconstruction; the symmetry/gap audit is
unchanged apart from the internal $O(n)$ group.

**Lemma 6.3 (one-angle reduction).** Let $\mu$ be a Borel probability measure on
$\mathcal S'(\mathbb R^3)$ invariant under $B_3$. If $\mu$ is invariant under a single
rotation $R_{e_3}(\alpha)$ about a coordinate axis with $\alpha/\pi\notin\mathbb Q$,
then $\mu$ is invariant under every $\rho\in O(3)$. Consequently, for any DGR
accumulation point (which is $B_3$-invariant by Lemma 6.2), full Euclidean invariance
(OS1) is equivalent to invariance under one such irrational rotation.

*Proof.* Let $G\subset O(3)$ be the subgroup generated by $B_3$ and
$R_{e_3}(\alpha)$, and let $H=\overline G$ be its closure. Since $\alpha/\pi$ is
irrational, the closure of $\{R_{e_3}(n\alpha):n\in\mathbb Z\}$ is the full circle
$\{R_{e_3}(t):t\in\mathbb R\}$; hence $H$ contains all rotations around $e_3$, and its
identity component has Lie algebra containing the generator $J_z$ of that circle.
$B_3$ contains the quarter-turn $R_{e_1}(\pi/2)$, which conjugates $J_z$ to $\pm J_y$,
and $R_{e_2}(\pi/2)$, which conjugates to $\pm J_x$. Thus the Lie algebra of $H$ is
$\mathfrak{so}(3)$ and $H^0=SO(3)$; since $B_3$ contains an orientation-reversing
sign flip, $H=O(3)$. Finally, invariance under $G$ implies invariance under its closure
because for each fixed $f\in\mathcal S(\mathbb R^3)$ the characteristic functional
$f\mapsto\int e^{i\phi(f)}\,d\mu$ is continuous in the Schwartz topology and
$\rho_n f\to\rho f$ in $\mathcal S$ whenever $\rho_n\to\rho$ in $O(3)$. ∎

**Remark 6.4.** Lemma 6.3 is a purely group-theoretic reduction of OS1; it does not
assert that DGR's measures are invariant under any non-crystallographic rotation. At
finite lattice spacing the spectral symbol of $(-\Delta_\varepsilon)^s$ is only
$B_3$-invariant, not $O(3)$-invariant, which is why proving the irrational-angle
invariance is a genuinely new analytic step. Natural possible routes are the
rotation-invariance methods mentioned by DGR (renormalization-group/Watanabe-type
arguments, or the high-temperature uniqueness/ergodicity methods of
Duch–Hairer–Yi–Zhao for the local $s=1$ model, which DGR suggest could extend to the
fractional variant; see `sources.md`).

---

## 7. Sharpness: the two open properties are independent of the others

The purpose of this section is to prove that neither continuous rotation invariance nor
clustering can be deduced from the remaining DGR/GH properties (translation invariance,
reflection positivity, quartic exponential tails, non-Gaussianity, and the lattice
symmetry $B_3$). This shows precisely why new input is needed for the two gaps in
Corollary 6.1.

We first record a pushforward lemma for reflection positivity and mixing. A map
$\Psi:\mathcal S'(\mathbb R^d)\to\mathcal S'(\mathbb R^d)$ is called **local** if for
every open $U\subset\mathbb R^d$ and every $g\in C_c^\infty(U)$, the random variable
$\Psi(\phi)(g)$ is measurable with respect to the $\sigma$-field generated by
$\{\phi(h):\operatorname{supp}h\subset U\}$.

**Lemma 7.1 (pushforward).** Let $\mu$ be a Borel probability measure on
$\mathcal S'(\mathbb R^d)$ which is reflection invariant ($\theta_1\mu=\mu$) and
reflection positive on exponential cylinder functions. Let $\Psi:\mathcal S'\to\mathcal S'$
be a measurable local map commuting with $\theta_1$ and with translations. Then
$\mu_\Psi:=\Psi_*\mu$ is reflection positive. If in addition $\mu$ is mixing under
translations, then so is $\mu_\Psi$.

*Proof.* For $F(\psi)=\sum_k c_k e^{i\psi(g_k)}$ with
$g_k\in C_c^\infty(\{x_1>0\})$, the function $H(\phi):=F(\Psi(\phi))$ is bounded,
measurable, and by locality measurable with respect to the half-space field
$\sigma(\phi(h):\operatorname{supp}h\subset\{x_1>0\})$. By the functional monotone
class theorem and the density of exponential functions in finite-dimensional $L^2$
marginals (as in the proof of Lemma 4.1), $H$ lies in the $L^2(\mu)$-closure of the
exponential cylinder functions supported in the half-space. Since $\theta_1\mu=\mu$,
the sesquilinear form $(F,G)\mapsto\int\overline{\Theta_1F}\,G\,d\mu$ is bounded by
$\|F\|_{L^2(\mu)}\|G\|_{L^2(\mu)}$ on exponential cylinder functions, hence extends
continuously to $L^2(\mu)$; positivity on the dense half-space algebra passes to $H$:
\[
\int\overline{\Theta_1H}\,H\,d\mu\ge0.
\]
Because $\Theta_1(F\circ\Psi)=(\Theta_1F)\circ\Psi$, this is exactly
$\int\overline{\Theta_1F}\,F\,d\mu_\Psi\ge0$. The mixing statement is immediate from
\[
\int H_1\,(H_2\circ T_a)\,d\mu_\Psi
=\int (H_1\circ\Psi)\bigl((H_2\circ\Psi)\circ T_a\bigr)\,d\mu
\longrightarrow \int H_1\,d\mu_\Psi\int H_2\,d\mu_\Psi
\]
for bounded $H_1,H_2$, using that $H_i\circ\Psi\in L^2(\mu)$ and that $\Psi$ commutes
with translations. ∎

### 7.1 Example A: all listed properties plus clustering, but not $O(3)$

Define the continuous positive-definite function $C:\mathbb R^3\to\mathbb R$ by
\[
C(x):=\frac1{32}\Bigl(
e^{-|x_1|-2|x_2|-2|x_3|}
+e^{-2|x_1|-|x_2|-2|x_3|}
+e^{-2|x_1|-2|x_2|-|x_3|}
\Bigr),
\qquad C(0)=\frac3{32}.
\tag{7.1}
\]
Its Fourier transform is
\[
\widehat C(\xi)=\frac1{(\xi_1^2+1)(\xi_2^2+4)(\xi_3^2+4)}
+\frac1{(\xi_1^2+4)(\xi_2^2+1)(\xi_3^2+4)}
+\frac1{(\xi_1^2+4)(\xi_2^2+4)(\xi_3^2+1)}>0,
\tag{7.2}
\]
so $C$ is positive definite (equivalently, each summand in (7.1) is a product of
one-dimensional positive-definite kernels $e^{-m|x_i|}$, whose Fourier transforms are
positive). By Bochner–Minlos on $\mathcal S(\mathbb R^3)$, there is a centered Gaussian
measure $\mu_G$ on $\mathcal S'(\mathbb R^3)$ with covariance $C$. Since $C$ is
Lipschitz (each exponential is bounded and Lipschitz, and $C(0)-C(h)\lesssim |h|$), the
associated Gaussian process has increments satisfying
\[
\mathbb E|G(x)-G(y)|^2=2(C(0)-C(x-y))\le K|x-y|.
\]
Gaussian moments and Kolmogorov–Chentsov (take $p>6$ in dimension $3$) give a version
with continuous sample paths; we identify $\mu_G$ with the law of this continuous
stationary Gaussian field $G$.

Let $\Psi(u)(x):=\sin(u(x))$ and define the probability measure on $\mathcal S'(\mathbb R^3)$
\[
\mu_A:=\Psi_*\mu_G,\qquad \phi(x):=\sin(G(x)).
\tag{7.3}
\]

**Claim 7.2.** The measure $\mu_A$ has all the following properties:
(a) translation invariant under $\mathbb R^3$;
(b) reflection positive with respect to all three coordinate hyperplanes;
(c) invariant under $B_3$ and under field parity $\phi\mapsto-\phi$;
(d) non-Gaussian;
(e) satisfies the DGR quartic exponential moment (1.1) for every $a>0$, $b>3/2$ and
every $\theta>0$;
(f) mixing under translations, hence clustering (CL) in all directions;
(g) **not invariant under $O(3)$**.

*Proof.*
(a) $G$ is stationary, hence $\Psi$ commutes with translations; $\mu_G$ is translation
invariant.

(b) Let $f\in C_c^\infty(\{x_1>0\})$. For each summand $C_j$ of (7.1),
\[
C_1(\theta_1 x-y)
=\frac1{32}e^{-(x_1+y_1)}e^{-2|x_2-y_2|}e^{-2|x_3-y_3|}
\quad(x_1,y_1>0),
\]
and similarly $C_2(\theta_1x-y)=\frac1{32}e^{-2(x_1+y_1)}e^{-|x_2-y_2|}e^{-2|x_3-y_3|}$,
$C_3(\theta_1x-y)=\frac1{32}e^{-2(x_1+y_1)}e^{-2|x_2-y_2|}e^{-|x_3-y_3|}$.
Each kernel is a tensor product of the rank-one positive kernel $e^{-m(x_1+y_1)}$ on
$(0,\infty)^2$ and positive-definite kernels $e^{-m'|x_k-y_k|}$ on $\mathbb R^2$;
therefore
\[
\int f(x)f(y)\,C(\theta_1x-y)\,dx\,dy
=\sum_{j=1}^3\int f(x)f(y)\,C_j(\theta_1x-y)\,dx\,dy\ge0.
\]
This is the Gaussian covariance RP criterion (for a centered Gaussian measure, RP is
equivalent to positivity of the one-particle form
$f\mapsto\int\overline{f(x)}f(y)C(\theta_1x-y)\,dx\,dy$ on test functions supported
in the half-space; this is the standard Gaussian criterion used in the repository
`fractional_qft_string_findings` results of m1/m8), so the centered Gaussian measure
$\mu_G$ is reflection positive with respect to $\theta_1$; by permutation symmetry the
same holds for $\theta_2,\theta_3$. Since $G$ is Gaussian, its law is also
$\theta_j$-invariant. Lemma 7.1 now gives reflection positivity of $\mu_A$ in all
coordinate directions.

(c) The Fourier density (7.2) is invariant under coordinate permutations and sign
changes, and $C$ is even; hence $\mu_G$ and $\mu_A$ are $B_3$-invariant. Field parity
is immediate from $G\stackrel d=-G$ and $\sin(-u)=-\sin u$.

(d) At the origin, $\phi(0)=\sin(G(0))$ with $G(0)\sim N(0,\sigma^2)$,
$\sigma^2=3/32$. For $Y=\sin(\sqrt v\,Z)$ with $Z\sim N(0,1)$ and $v>0$,
\[
\mathbb E[Y^2]=\frac{1-e^{-2v}}2,\qquad
\mathbb E[Y^4]=\frac{3-4e^{-2v}+e^{-8v}}8,
\]
so the fourth cumulant is
\[
\kappa_4(Y)=\mathbb E[Y^4]-3(\mathbb E[Y^2])^2
=\frac{(e^{-2v}-1)^3(e^{-2v}+3)}8<0
\qquad(v>0).
\tag{7.4}
\]
At $v=3/32$ this equals approximately $-2.3920\times10^{-3}\ne0$, so $\phi(0)$ and
hence $\mu_A$ are not Gaussian. (Also $\phi(0)$ is bounded, which already excludes a
non-degenerate Gaussian.)

(e) Since $|\phi(x)|=|\sin G(x)|\le1$, for every $a>0$ the convolution kernel of
$(1-\Delta)^{-a}$ has $L^1$-norm $1$, hence
$\|(1-\Delta)^{-a}\phi\|_{L^\infty}\le1$. Therefore for $b>3/2$,
\[
\|(1+|\cdot|)^{-b}(1-\Delta)^{-a}\phi\|_{L^2}
\le\|(1+|\cdot|)^{-b}\|_{L^2}
=\left(\int_{\mathbb R^3}(1+|x|)^{-2b}dx\right)^{1/2}<\infty
\tag{7.5}
\]
deterministically. Thus the exponential in (1.1) is bounded by
$\exp(\theta\|(1+|\cdot|)^{-b}\|_2^4)<\infty$ for every $\theta>0$.

(f) Since $C(x)$ is a sum of exponentially decaying terms, $C(x)\to0$ as
$|x|\to\infty$. A stationary Gaussian field with covariance decaying at infinity is
mixing under translations (its cylinder functions converge; extend by density in
$L^2(\mu_G)$). By Lemma 7.1, the pushforward $\mu_A$ is mixing as well; mixing implies
clustering (CL).

(g) The two-point function of $\phi=\sin G$ is
\[
C_\phi(x):=\mathbb E[\phi(x)\phi(0)]
=e^{-\sigma^2}\sinh(C(x)),\qquad \sigma^2=C(0)=\frac3{32},
\tag{7.6}
\]
because $\mathbb E[\sin X\sin Y]=(e^{-\operatorname{Var}(X-Y)/2}
-e^{-\operatorname{Var}(X+Y)/2})/2$ for jointly centered Gaussian $(X,Y)$. If $\mu_A$
were $O(3)$-invariant, $C_\phi$ would be radial. But the two points
$x=(1,0,0)$ and $y=(1/\sqrt3,1/\sqrt3,1/\sqrt3)$ have $|x|=|y|=1$, while
\[
32C(x)=e^{-1}+2e^{-2}\approx0.638550,\qquad
32C(y)=3e^{-5/\sqrt3}\approx0.167271.
\tag{7.7}
\]
Since $\sinh$ is strictly increasing, $C_\phi(x)\ne C_\phi(y)$; hence $\mu_A$ is not
$O(3)$-invariant. ∎

Thus $\mu_A$ satisfies every property listed in Corollary 6.1 except $O(3)$ invariance;
in particular it satisfies all DGR properties (EM), (T), (RP), non-Gaussianity,
$B_3$-symmetry and clustering, and still fails OS1 rotation invariance. Therefore
rotation invariance cannot be deduced from those properties. (We do not assert that
$\mu_A$ is an accumulation point of DGR's lattice family; only that the listed
properties alone do not force rotation invariance.)

### 7.2 Example B: $O(3)$ invariance, quartic tails, non-Gaussian, but not clustering

Let $c$ be a random variable with a non-Gaussian symmetric distribution on $[-1,1]$,
for example $c\sim\mathrm{Unif}[-1,1]$, and let $\nu_B$ be the law on
$\mathcal S'(\mathbb R^3)$ of the constant random field $\phi(x)\equiv c$ (embedding
$c\mapsto c\mathbf 1$ is continuous into $\mathcal S'(\mathbb R^3)$).

**Claim 7.3.** The measure $\nu_B$ satisfies:
(a) translation invariance, full $O(3)$ invariance, $B_3$-invariance and field parity;
(b) reflection positivity in every coordinate hyperplane;
(c) non-Gaussianity: $\kappa_4(c)=\mathbb E[c^4]-3(\mathbb E[c^2])^2=1/5-1/3=-2/15\ne0$
for $c\sim\mathrm{Unif}[-1,1]$;
(d) the quartic exponential moment (1.1) for all $a>0$, $b>3/2$, $\theta>0$, since
$\|(1+|\cdot|)^{-b}(1-\Delta)^{-a}(c\mathbf 1)\|_{L^2}=|c|\,\|(1+|\cdot|)^{-b}\|_2
\le\|(1+|\cdot|)^{-b}\|_2$;
(e) **not clustering**: for any $f,g\in\mathcal S(\mathbb R^3)$ with
$\int f=\int g=1$, one has $\phi(f)=c$, $\phi(\tau_a g)=c$ for every $a$, hence
\[
\mathbb E[\phi(f)\phi(\tau_a g)]=\mathbb E[c^2]=\frac13
\ne 0=\mathbb E[\phi(f)]\mathbb E[\phi(\tau_a g)]
\tag{7.8}
\]
for all $a$, so (CL) fails.

*Proof.* Constant fields are fixed by translations, rotations, reflections and
$B_3$, and by the involution $c\mapsto-c$ when the law of $c$ is symmetric. For
reflection positivity, $\Theta_j\phi=\phi$ for constant fields, so for every
exponential cylinder $F$ supported in a half-space,
$\int\overline{\Theta_jF}\,F\,d\nu_B=\mathbb E|F(c)|^2\ge0$. The remaining items are
immediate from (7.5). The random-constant example in the same swarm (member `m1`,
direction D3, finding f2, using a quartic-tailed density on $\xi$) is the same
elementary mechanism; we record it here as an independent check because it isolates the
clustering gap even when full $O(3)$ invariance and quartic tails hold. ∎

**Remark 7.4.** Example A shows rotation invariance is independent of the other DGR
properties **even after adding clustering and $B_3$ symmetry**; Example B shows
clustering is independent of the other properties **even after adding full $O(3)$
invariance and quartic tails**. (The classical $s=1$ $\Phi^4_3$ construction of
Glimm–Jaffe–Feldman–Osterwalder–Magnen–Sénéor supplies a non-Gaussian measure with
*all* OS axioms, so the two gaps are not in logical conflict; see [GH21, §1] and
references therein.) Since both examples satisfy the exact DGR moment bound (1.1), no
proof of either open property can depend only on the moment/tail estimates and the
listed symmetries; it must use additional properties specific to the DGR
renormalized lattice family (or new analytic input such as a rotation-invariance or
ergodicity argument).

---

## 8. The remaining gap for fractional $\Phi^4_3$: a precise checklist

For a DGR accumulation point $\nu$ ($d=3$, $s\in(3/4,1]$, $m,\lambda>0$):

| Axiom/property | Status for $\nu$ | Source / obstruction |
|---|---|---|
| OS0 distribution/temperedness | **Proved**, explicit $(n!)^{1/4}$ bound | Theorem 2.2 applied to DGR (1.3) |
| OS1 translations | **Proved** | DGR Theorem 1.1 / GH21 Prop. 5.2 |
| OS1 coordinate reflections and $B_3$ | **Proved** | Lemma 6.2 (lattice + radial embedding) |
| OS1 continuous $O(3)$ rotations | **Open** | equivalent to one irrational-angle rotation (Lemma 6.3); finite lattice symbols are only $B_3$-invariant |
| OS2 reflection positivity | **Proved** (all coordinate hyperplanes) | DGR/GH21 Prop. 5.3; Lemma 4.1 |
| OS3 symmetry | **Proved** automatically | scalar measure |
| OS4 clustering / unique OS vacuum | **Open** | equivalent to $\ker H_{\rm OS}=\mathbb C\Omega$ (Prop. 5.1); GH21 §5 lists it as missing |
| Non-Gaussianity | **Proved** if the limit is not $\delta_0$; (1.3) rules out every nonzero-covariance Gaussian | Theorem 3.1, Remark 3.2 |
| Analyticity in test functions; exponential tails $e^{c|\phi(f)|^{4/3}}$ | **Proved** | Theorem 2.2 |
| Full Wightman axioms | **Obtained if** rotation invariance and clustering are added | Theorem 5.2 |

Important qualifications:

0. **Minimality of the list.** OS3 is automatic for scalar measures. The other items
   cannot simply be dropped: (RP) is essential (the free fractional Gaussian covariance
   with exponent $\gamma>1$ violates OS2; see the repository `smy45encj` results of
   m1/m8); (ROT) is independent of the remaining hypotheses plus clustering (Example
   7.2); (CL) is independent of the remaining hypotheses plus full $O(3)$ invariance
   (Example 7.3); (T) is required for OS1 translations, and (EM) is the quantitative
   temperedness/regularity input for OS0. Thus, up to standard weakenings of (EM), the
   list (EM)+(T)+(RP)+(ROT)+(CL) is minimal for the implication
   “measure on $\mathcal S'(\mathbb R^d)$ $\Rightarrow$ Wightman QFT” in this scalar
   measure class.
1. **OS4 is not a consequence of OS0–OS3.** Example 7.3 gives an $O(3)$-invariant,
   reflection-positive, quartic-tailed non-Gaussian measure failing clustering. The
   transfer-matrix criterion (Prop. 5.1) says what must be proved: absence of extra
   zero-energy vectors of the OS Hamiltonian (or a spectral gap for the stronger
   exponential clustering). Neither is established by the DGR/GH energy method.
2. **OS1 rotation invariance is not a consequence of the other listed properties plus
   clustering.** Example 7.2 gives a bounded, mixing, non-Gaussian, quartic-tailed,
   $B_3$-symmetric reflection-positive measure which is not $O(3)$-invariant. By
   Lemma 6.3, for the DGR accumulation points it is enough to prove invariance under a
   single irrational-angle rotation about a coordinate axis; equivalently $SO(3)$
   invariance plus the already-known coordinate reflection gives $O(3)$.
3. **Uniqueness of accumulation points is a separate issue.** Even if one proves
   existence of one rotation-invariant, clustering accumulation point, uniqueness of
   the limit (D2 direction) is not needed for existence of a Wightman theory but is
   needed for a canonical construction. DGR note that the high-temperature/small-coupling
   uniqueness method of Duch–Hairer–Yi–Zhao [DHYZ25] for local $\Phi^4_3$ might extend
   to the fractional model; this is open for $s<1$.
4. **$s=1$ benchmark.** At $s=1$ the classical Glimm–Jaffe–Feldman–Osterwalder–
   Magnen–Sénéor construction verifies all OS axioms (including rotation and
   clustering); more recently Duch–Hairer–Yi–Zhao [DHYZ25] obtained all OS axioms and
   exponential decay in the high-temperature / small-coupling regime, and
   Peroni–Weber [PW26] proved ergodicity/unique invariant measure, Euclidean invariance
   and clustering, and a mass gap up to the critical temperature for every $\lambda>0$.
   Neither result directly covers $s\in(3/4,1)$; for $s>1$ the fractional Laplacian
   loses the maximum principle used in large-field estimates, and at finite spacing the
   lattice symbol is not rotation invariant.
5. **$d=1,2$.** DGR state that their proof extends to $d=1,2$ with
   $s\in(d/4,1]$. In $d=1$, $O(1)=B_1$ is already covered by the lattice signed
   permutations, so OS1 holds for every accumulation point and only clustering remains
   open. In $d=2$, Lemma 6.3 with $B_2$ replaces $O(2)$ invariance by one
   irrational-angle rotation.

**What would count as closing the gaps.**
* For OS1: prove rotation invariance of the DGR accumulation points, e.g. by showing
  that the characteristic functional is invariant under one irrational-angle rotation
  (Lemma 6.3), or by an extension of the renormalization-group/rotation-invariance
  method of Watanabe or of the DHYZ ergodicity method to fractional $s\in(3/4,1)$.
* For OS4: prove the OS cluster property, for instance by showing that the OS
  Hamiltonian has no zero-energy vector orthogonal to the vacuum (Prop. 5.1), or by
  proving a mass gap; alternatively prove uniqueness of the infinite-volume measure
  plus an ergodicity/mixing statement for the associated dynamics.
* Neither gap can be closed from the moment estimates alone; Examples 7.2–7.3 make the
  logical obstruction explicit.

---

## 9. Prior art, novelty and verification

**Prior art checked (details in `sources.md`).**
* Osterwalder–Schrader axioms/reconstruction: [OS73, OS75], [EE79], [GJ87, §6.1];
  the formulation OS0–OS3 and the quote of the Eckmann–Epstein theorem used here are
  those of [GH21, §5].
* DGR fractional $\Phi^4_3$: [DGR, arXiv:2303.18112v5 / JEMS 2026, Theorem 1.1 and
  eq. (1.3)]; GH $\Phi^4_3$: [GH21, arXiv:1810.01700v4, Proposition 5.1, Proposition
  5.3 and §5].
* Recent local $\Phi^4_3$ full OS/clustering: [DHYZ25, arXiv:2508.07776] (small
  coupling/high temperature) and the classical references cited in [GH21, §1].
* Recent rotation-invariant-approximation OS work for $P(\Phi)_2$: [AK26,
  arXiv:2612.36581] (abstract read; verifies reflection positivity and all OS axioms
  except possibly translation invariance and clustering). This confirms that even in
  $d=2$ rotation-invariant approximations leave translation/clustering issues in
  stochastic-quantization approaches, and is cited only as context.
* Fractional reflection positivity threshold $0<s\le1$ and KL densities: established
  in the repository [m1/m8 of `smy45encj`] and earlier literature (Albeverio–Gottschalk,
  Arici et al.); we use these only as background.

**What is new relative to the repository and the checked literature.**
(i) The explicit quantitative OS0 estimate (2.4) with exponent $(n!)^{1/4}$, derived
directly from the exact DGR quartic exponential norm, including analyticity in test
functions and the $e^{c|\phi(f)|^{4/3}}$ tail.
(ii) The sharp Gaussian rigidity statement (Theorem 3.1) and the precise
$\delta_0$ caveat for DGR's non-Gaussianity proof.
(iii) The exact symmetry audit: $B_3$, field parity and reflection invariance of DGR
accumulation points, and the one-irrational-angle reduction of full $O(3)$ invariance
(Lemma 6.3).
(iv) The two explicit independence examples (the bounded non-Gaussian mixing
$B_3$-symmetric non-$O(3)$ field $\mu_A$, and the $O(3)$-invariant random-constant
measure without clustering; the latter overlaps with a finding of member `m1` and is
included as an independent check).
(v) The precise OS checklist and conditional reconstruction theorem (Theorem 5.2)
isolating exactly the two remaining gaps for DGR accumulation points, together with
the transfer-matrix clustering criterion.

No claim is made that the reconstruction theorem, the reflection-positivity threshold,
or the DGR measure itself is new; those are cited. The exact examples and the
quantitative OS reduction are elementary statements whose novelty we do not claim
beyond this repository and the sources checked.

**Deterministic verification.** `verify.py` uses only Python 3 with `sympy` and `mpmath`
(no network) and checks:
* the factorization of the fourth cumulant of $\sin(\sqrt v Z)$ and its nonvanishing at
  $v=3/32$;
* the exact anisotropy of $C$ and $C_\phi$ at $(1,0,0)$ and
  $(1/\sqrt3,1/\sqrt3,1/\sqrt3)$ for Example A;
* the exact covariance/Fourier density of Example A and its $B_3$ invariance at sample
  points;
* the quartic-moment bound constants $\|(1+|\cdot|)^{-2}\|_{L^2}^2=4\pi/3$ and the
  deterministic inequality (2.1);
* the non-Gaussianity of the uniform constant field of Example B.
The captured output is `verify_output.txt`; the script ends with
`ALL CHECKS PASSED.`

---

## References (selected; full notes in `sources.md`)

[DGR] P. Duch, M. Gubinelli, P. Rinaldi, *Parabolic stochastic quantisation of the
fractional $\Phi^4_3$ model in the full subcritical regime*, J. Eur. Math. Soc. (2026),
DOI:10.4171/JEMS/1816, arXiv:2303.18112v5.

[GH21] M. Gubinelli, M. Hofmanová, *A PDE construction of the Euclidean $\Phi^4_3$
quantum field theory*, Comm. Math. Phys. **384** (2021) 1–75, arXiv:1810.01700v4.

[OS73] K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions*,
Comm. Math. Phys. **31** (1973) 83–112.

[OS75] K. Osterwalder, R. Schrader, *Axioms for Euclidean Green's functions II*,
Comm. Math. Phys. **42** (1975) 281–305.

[EE79] J.-P. Eckmann, H. Epstein, *Time-ordered products and Schwinger functions*,
Comm. Math. Phys. **64** (1979) 95–130.

[GJ87] J. Glimm, A. Jaffe, *Quantum Physics: A Functional Integral Point of View*,
2nd ed., Springer, 1987, Chapter 6.

[DHYZ25] P. Duch, M. Hairer, J. Yi, W. Zhao, *Ergodicity of infinite volume $\Phi^4_3$
at high temperature*, arXiv:2508.07776 (2025).

[PW26] J. Peroni, H. Weber, *Ergodicity of the infinite-volume $\Phi^4_3$ dynamics up
to the critical temperature*, arXiv:2612.37339 (2026) (abstract read).

[AK26] S. Albeverio, S. Kusuoka, *Osterwalder–Schrader axioms of the $P(\Phi)_2$-measure
constructed by rotation-invariant approximations and SPDE method*, arXiv:2612.36581
(2026) (abstract only).

Background on the elementary reflection-positivity threshold $0<\gamma\le1$:
see the repository `results/fractional_qft_string_findings/README.md` §1 and
`swarm_smy45encj_m8/report.md` §1–2; we use it only as background.
