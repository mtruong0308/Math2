# Product-formula constraints, finite-level quotients, and the limits of adelic Kaluza--Klein unification

**Member m3, swarm `smxvgo1ze`, direction `d3`.**
Directory: `.ultramath/smxvgo1ze/m3/`.
Reproducible script: [`checks.py`](checks.py); saved output: [`checks.txt`](checks.txt).

---

## 0. Summary

This report determines what a single global adelic object can and cannot be if it is to contain the archimedean circle and the $p$-adic/adelic compact-circle Kaluza--Klein (KK) models. The main conclusions are structural and arithmetic.

1. **A quotient dichotomy.** The compact additive adele-class group $\mathbb A_{\mathbb Q}/\mathbb Q$ is the universal solenoid $\widehat{\mathbb Q}$ (dual $\mathbb Q$). Every compact quotient of it is trivial, a circle $S^1$, or an $S$-adic solenoid: it is connected, and it has **no** quotient isomorphic to the additive $p$-adic compact circle $\mathbb Z_p$. The compact multiplicative norm-one idele class group $C_{\mathbb Q}^1$ is isomorphic to $\widehat{\mathbb Z}^{\times}=\prod_p\mathbb Z_p^{\times}$; it is profinite, every compact quotient is profinite, and it has **no** quotient isomorphic to $S^1$. Thus no compact quotient of either canonical compact adele-class group carries both circle types as quotients (Theorem 2.1, Corollary 2.2).
2. **Arithmetic quantization of the archimedean circumference.** Every finite-level additive quotient has the form $\mathbb A_{\mathbb Q}/(\mathbb Q+K)\cong\mathbb R/N\mathbb Z$ with $K=N\widehat{\mathbb Z}$ and $N\in\mathbb Q_{>0}$ (this is the finite-level collapse of m5). Hence the archimedean circumference $L=N$ is arithmetically quantized: irrational circumferences are impossible. The local $p$-adic lattice scales $L_p=p^{v_p(N)}$ satisfy the product formula
   $$L=\prod_p L_p,\qquad |L|_\infty\prod_p |L_p|_p=1.$$
   Prescribing an arbitrary archimedean radius and arbitrary local $p$-adic levels is therefore impossible unless this relation holds (Theorem 2.4).
3. **Finite-level multiplicative quotients.** For $N\ge1$, the principal congruence subgroup $U_N=\prod_p U_{N,p}\subset\widehat{\mathbb Z}^{\times}$ gives
   $$C_{\mathbb Q}^1/U_N\cong(\mathbb Z/N\mathbb Z)^{\times},\qquad |C_{\mathbb Q}^1/U_N|=\varphi(N).$$
   The conductor Laplacian descends to this quotient with eigenvalues $d^2/R^2$ for $d\mid N$ and multiplicity $P(d)$, where $P(d)$ is the number of primitive Dirichlet characters of conductor $d$. Its reduced finite-level zeta factors as
   $$Z_{R,N}(s)=R^{2s}\Bigl(\prod_{p^k\Vert N}L_{p,k}(p^{-2s})-1\Bigr),\qquad
   L_{p,k}(X)=\sum_{j=0}^{k}P(p^j)X^j
   =\frac{(1-X)^2-(p-1)^2p^{k-1}X^{k+1}}{1-pX}.$$
   (Theorem 3.1.)
4. **Exact local--global multiplicity identity.** The $p$-adic compact-circle shell multiplicities are
   $$m_p(r):=(p-1)p^{r-1}=|(\mathbb Z/p^r\mathbb Z)^{\times}|=\varphi(p^r),\qquad r\ge1,$$
   while the primitive conductor multiplicities are their first difference,
   $$P(p^r)=\varphi(p^r)-\varphi(p^{r-1})=\sum_{d\mid p^r}\mu(p^r/d)\varphi(d),\qquad r\ge1,\quad \varphi(1)=1.$$
   Equivalently, with $\Phi_p(X)=1+\sum_{r\ge1}\varphi(p^r)X^r=(1-X)/(1-pX)$ and $\Psi_p(X)=\sum_{r\ge0}P(p^r)X^r=(1-X)^2/(1-pX)$,
   $$\Psi_p(X)=(1-X)\Phi_p(X).$$
   At finite level,
   $$(1-X)\sum_{r=0}^{k}\varphi(p^r)X^r=L_{p,k}(X)-\varphi(p^k)X^{k+1}.$$
   Globally, $\sum_{d\mid N}P(d)=\varphi(N)=\prod_{p^k\Vert N}m_p(k)$: the number of modes of the finite-level adelic quotient is the product of the top-shell multiplicities of the local additive $p$-adic circles (Theorem 3.3).
5. **Zeros of finite-level factors: one-sided versus the critical line.** For every $(p,k)\ne(2,1)$, all $k$ complex zeros of $L_{p,k}(X)$ satisfy $|X|>p^{-1}$. For every $0<\varepsilon<\min(1,p-1)$ and
   $$k\ge K(p,\varepsilon):=\Big\lceil\frac{2\log\!\big((p+1+\varepsilon)/(p-1)\big)}{\log(1+\varepsilon)}\Big\rceil,$$
   all zeros satisfy $|X|<(1+\varepsilon)/p$. Consequently the zeros of $L_{p,k}(p^{-\alpha s})$ lie in the one-sided strip
   $$1/\alpha-\frac{\log(1+\varepsilon)}{\alpha\log p}<\Re s<1/\alpha$$
   and converge to $\Re s=1/\alpha$ from the **left** as $k\to\infty$. In contrast, the finite-level $p$-adic compact-circle zeta
   $$\zeta_{\alpha,n}(s)=\sum_{r=1}^{n}\varphi(p^r)p^{-\alpha rs}$$
   has all its zeros exactly on the line $\Re s=1/\alpha$ (m2, Theorem 6). The two zero sets are disjoint (Theorem 3.4).
6. **Exact Euler-product unification of the full local partition functions.** Including the zero mode removes the need for counterterms. For $\Re s>2/\alpha$,
   $$\prod_p\bigl(1+\zeta_{\alpha,p}(s)\bigr)
   =\prod_p\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
   =\frac{\zeta(\alpha s-1)}{\zeta(\alpha s)}
   =\sum_{n\ge1}\varphi(n)n^{-\alpha s},$$
   and
   $$\prod_p\Psi_p(p^{-\alpha s})
   =\prod_p\frac{(1-p^{-\alpha s})^2}{1-p^{1-\alpha s}}
   =\frac{\zeta(\alpha s-1)}{\zeta(\alpha s)^2}
   =\sum_{f\ge1}P(f)f^{-\alpha s}.$$
   The second local factor is $(1-p^{-\alpha s})$ times the first. At $\alpha=2$ this gives the multiplicative adelic KK zeta $Z_R(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)$ and shows that its local factors are **not** the local compact-circle zetas, but the full compact-circle partition functions multiplied by the fermionic factor $1/\zeta(2s)$ (Theorem 4.1). This is complementary to direction d1, which removes the zero mode and renormalizes the reduced zetas.
7. **No simultaneous local circles, and a quotient obstruction at finite level.** No compact quotient of $\mathbb A_{\mathbb Q}/\mathbb Q$ or $C_{\mathbb Q}^1$ has both $S^1$ and additive $\mathbb Z_p$ as quotients. At finite level, $(\mathbb Z/N\mathbb Z)^{\times}$ is a quotient of the product $\prod_{p^k\Vert N}C_k$ of local additive $p$-adic circles (of order $N$) only for $N\in\{1,2,4\}\cup\{2\cdot3^j:j\ge1\}$; for all other $N$ it fails either the order divisibility $\varphi(N)\mid N$ or cyclicity (Proposition 3.6).
8. **The prime-restricted archimedean tower is not a quotient spectrum.** The prime-restricted tower $2R^{2s}P(2s)$ is a single-prime stratum of the additive renormalized model (m5, Theorem 7.2); its natural boundary $\Re s=0$ is incompatible with finite-level adelic quotient zetas (entire finite Dirichlet polynomials, or the meromorphic circle zeta $2(N/2\pi)^{2s}\zeta(2s)$) and with the multiplicative adelic zeta $\zeta(2s-1)/\zeta(2s)^2$. It is not an Euler factor or a compact quotient spectrum (Section 5).

All arithmetic claims are proved below; numerical checks are in Section 6 and in [`checks.py`](checks.py) / [`checks.txt`](checks.txt). The proved/computed/open ledger is in Section 7.

---

## 1. Conventions and the two adele-class groups

Let $\mathbb A=\mathbb A_{\mathbb Q}=\mathbb R\times\mathbb A_f$, $\mathbb A_f=\prod'_p\mathbb Q_p$, with normalized absolute values $|p|_p=p^{-1}$ and $|\cdot|_\infty$ the usual one. The product formula is
$$\prod_v |q|_v=1\qquad(q\in\mathbb Q^\times),$$
the product being finite. Fix the standard additive character $\psi=\prod_v\psi_v$ of $\mathbb A/\mathbb Q$ with $\psi_\infty(x)=e^{2\pi ix}$ and $\psi_p(x)=e^{-2\pi i\{x\}_p}$; with the self-dual Haar measure, $\widehat{\mathbb A_{\mathbb Q}}\simeq\mathbb A_{\mathbb Q}$. Put
$$\mathbb A_{\mathbb Q}^1:=\Big\{x\in\mathbb A_{\mathbb Q}^\times:\ |x|_{\mathbb A}=1\Big\},\qquad
C_{\mathbb Q}^1:=\mathbb A_{\mathbb Q}^1/\mathbb Q^\times.$$
We write
$$C_{\mathbb Q}:=\mathbb A_{\mathbb Q}^\times/\mathbb Q^\times,$$
so $C_{\mathbb Q}^1=\ker(|\cdot|_{\mathbb A}:C_{\mathbb Q}\to\mathbb R_{>0})$.

### 1.1 Additive dual

By Pontryagin duality and the product formula, the characters of $\mathbb A_{\mathbb Q}/\mathbb Q$ are indexed by $q\in\mathbb Q$:
$$\chi_q(x)=\psi(qx),\qquad q\in\mathbb Q.$$
Thus
$$\widehat{\mathbb A_{\mathbb Q}/\mathbb Q}\simeq\mathbb Q\quad\text{(discrete)}, \qquad
\mathbb A_{\mathbb Q}/\mathbb Q\simeq\widehat{\mathbb Q}.$$
Here $\widehat{\mathbb Q}$ is the universal one-dimensional solenoid. Its Haar measure is normalized by $\operatorname{vol}(\mathbb A_{\mathbb Q}/\mathbb Q)=1$ for the measure with $dx_p(\mathbb Z_p)=1$ and $dx_\infty$ Lebesgue (m5, Lemma 1.1, and m8, Section 1).

### 1.2 Multiplicative dual and the decomposition of $C_{\mathbb Q}^1$

Let $\widehat{\mathbb Z}^{\times}:=\prod_p\mathbb Z_p^\times$.

**Proposition 1.1.** There is a topological group isomorphism
$$C_{\mathbb Q}^1\;\cong\;\widehat{\mathbb Z}^{\times}=\prod_p\mathbb Z_p^\times.$$
Consequently the dual group is
$$\widehat{C_{\mathbb Q}^1}\;\cong\;\bigoplus_p\widehat{\mathbb Z_p^\times},$$
the discrete group of tuples $(\chi_p)_p$ of continuous characters $\chi_p:\mathbb Z_p^\times\to U(1)$, almost all trivial. These are exactly the finite-order Hecke characters of $\mathbb Q$ trivial on $\mathbb R_{>0}$, equivalently the primitive Dirichlet characters (with the group law given by multiplying local components).

*Proof.* Every element of $\mathbb A_f^\times$ can be written uniquely as $x_f=q u$ with $q\in\mathbb Q_{>0}$ and $u\in\widehat{\mathbb Z}^{\times}$: take $q=\prod_p p^{v_p(x_f)}$, then $v_p(u)=0$ for all $p$. Define
$$\phi:\widehat{\mathbb Z}^{\times}\longrightarrow C_{\mathbb Q}^1,\qquad u\longmapsto [(1,u)],$$
where $(1,u)\in\mathbb A_{\mathbb Q}^1$ (the first coordinate is $1\in\mathbb R^\times$, the second $u\in\mathbb A_f^\times$), and the brackets denote the class modulo the diagonal $\mathbb Q^\times$. It is a continuous homomorphism. Its kernel consists of $u\in\widehat{\mathbb Z}^{\times}$ such that $(1,u)=q\in\mathbb Q^\times$ diagonally; then $q=1$ and $u=1$, so $\phi$ is injective.

For surjectivity, let $x=(x_\infty,x_f)\in\mathbb A_{\mathbb Q}^1$. Write $x_f=q u$ with $q\in\mathbb Q_{>0}$, $u\in\widehat{\mathbb Z}^{\times}$. Then
$$1=|x|_{\mathbb A}=|x_\infty|\prod_p|q|_p|u_p|_p=|x_\infty|\prod_p|q|_p=|x_\infty|\,q^{-1},$$
so $|x_\infty|=q$, i.e. $x_\infty=\varepsilon q$ with $\varepsilon\in\{\pm1\}$. If $\varepsilon=1$, then $x=q(1,u)$ is congruent modulo $\mathbb Q^\times$ to $(1,u)$. If $\varepsilon=-1$, then $x=(-q,qu)=(-q,-q)(1,-u)$ because $(-q,-q)\in\mathbb Q^\times$ is diagonal, so $[x]=[(1,-u)]=\phi(-u)$. Thus $\phi$ is surjective. Finally, Pontryagin duality gives $\widehat{C_{\mathbb Q}^1}\cong\widehat{\widehat{\mathbb Z}^{\times}}=\bigoplus_p\widehat{\mathbb Z_p^\times}$. $\square$

At the archimedean place a character of $C_{\mathbb Q}^1$ is trivial on $\mathbb R_{>0}$, hence equals $\operatorname{sgn}(x)^\varepsilon$ with $\varepsilon\in\{0,1\}$; this finite parity datum is determined by the local finite components via the Hecke condition. In particular the archimedean place contributes only a sign, never a continuous momentum circle (compare m3, Proposition 1.1).

### 1.3 Conductor multiplicities

For $\chi=(\chi_p)\in\widehat{C_{\mathbb Q}^1}$ let $k_p\ge0$ be minimal such that $\chi_p$ is trivial on $1+p^{k_p}\mathbb Z_p$ (with $k_p=0$ meaning $\chi_p=1$), and put
$$N_\chi:=\prod_p p^{k_p}.$$
This is the conductor of $\chi$; $N_\chi=1$ only for the trivial character. Let
$$P(f):=\#\{\chi\in\widehat{C_{\mathbb Q}^1}:N_\chi=f\}.$$
Number of continuous characters of $\mathbb Z_p^\times$ with $k_p\le k$ equals $|(\mathbb Z/p^k\mathbb Z)^\times|=\varphi(p^k)$ (with $\varphi(1)=1$), because such characters are precisely the characters of $(\mathbb Z/p^k)^\times$. Hence the number with $k_p=k$ is
$$P(p^k)=\varphi(p^k)-\varphi(p^{k-1}),\qquad k\ge1.$$
Explicitly,
$$P(p)=p-2,\qquad P(p^k)=p^{k-2}(p-1)^2\quad(k\ge2),\qquad P(1)=1,$$
and $P$ is multiplicative. In particular
$$\sum_{d\mid f}P(d)=\varphi(f),\qquad P(f)=\sum_{d\mid f}\mu(f/d)\varphi(d).$$
The Dirichlet series identity
$$\sum_{f\ge1}P(f)f^{-z}=\frac{\zeta(z-1)}{\zeta(z)^2}\qquad(\Re z>2)$$
is Proposition 2.1 of m3; we shall use it and give a multiplicity interpretation in Section 3.

---

## 2. Compact quotients and product-formula constraints

### 2.1 Classification of compact quotients

**Theorem 2.1 (quotient dichotomy).**
*(a)* Every compact abelian quotient of $\mathbb A_{\mathbb Q}/\mathbb Q$ is isomorphic to one of
$$\{0\},\qquad S^1=\widehat{\mathbb Z},\qquad \widehat{\mathbb Z[1/S]}\quad(S\text{ a nonempty set of primes}).$$
In particular every nontrivial quotient is connected and infinite, and no quotient is isomorphic to the additive group $\mathbb Z_p$.
*(b)* Every compact abelian quotient of $C_{\mathbb Q}^1$ is profinite (compact, Hausdorff, totally disconnected). In particular no nontrivial quotient is connected, and no quotient is isomorphic to $S^1$.
*(c)* $C_{\mathbb Q}^1$ does have quotients isomorphic to the additive group $\mathbb Z_p$ (via principal units): for odd $p$, projection to $1+p\mathbb Z_p\cong\mathbb Z_p$ (using $\log$); for $p=2$, projection to $1+4\mathbb Z_2\cong\mathbb Z_2$. These quotients are topologically $\mathbb Z_p$, but their dual characters are multiplicative characters of principal-unit groups, not additive characters of $\mathbb Q_p/\mathbb Z_p$.

*Proof.* For a compact abelian group $G$, compact quotients $G/H$ ($H$ closed) correspond by Pontryagin duality to subgroups $H^\perp\subset\widehat G$, with $\widehat{G/H}=H^\perp$.

*(a)* Here $\widehat{\mathbb A_{\mathbb Q}/\mathbb Q}=\mathbb Q$. We classify the subgroups of $\mathbb Q$. Let $H\le\mathbb Q$ be nonzero. Scaling by a nonzero rational we may assume $1\in H$. Let
$$S=\{p\text{ prime}:\ \exists\,h\in H,\ v_p(h)<0\}.$$
If $S=\varnothing$, then $H\subset\mathbb Z$ and $1\in H$, so $H=\mathbb Z$, which is cyclic. If $S\ne\varnothing$, take $p\in S$ and $h\in H$ with $v_p(h)=-n<0$. Write $h=c/(p^n d)$ with $p\nmid c$, $p\nmid d$ and $d\ge1$. Since $1\in H$, we have $d h=c/p^n\in H$. Choose integers $u,v$ with $uc+vp^n=1$; then $u(c/p^n)+v=1/p^n\in H$. Multiplying by $p^{n-1}$ gives $1/p\in H$. Hence $\mathbb Z[1/S]\subset H$. Conversely, every $h\in H$ has $v_p(h)\ge0$ for all $p\notin S$, so $h\in\mathbb Z[1/S]$. Thus $H=\mathbb Z[1/S]$. Therefore every subgroup of $\mathbb Q$ is $0$, cyclic ($\cong\mathbb Z$), or isomorphic to some $\mathbb Z[1/S]$. Dualizing:
- $H=0$ gives the trivial quotient;
- $H\cong\mathbb Z$ gives $\widehat{\mathbb Z}\cong S^1$;
- $H\cong\mathbb Z[1/S]$ gives the solenoid $\widehat{\mathbb Z[1/S]}$.

All are connected because their duals are torsion-free. No $\mathbb Z_p$ appears because $\widehat{\mathbb Z_p}=\mathbb Q_p/\mathbb Z_p$ is torsion and cannot embed into $\mathbb Q$; equivalently, a continuous image of a connected group is connected, while $\mathbb Z_p$ is totally disconnected.

*(b)* By Proposition 1.1, $C_{\mathbb Q}^1\cong\prod_p\mathbb Z_p^\times$ is compact and totally disconnected (a product of profinite groups). Every quotient of a profinite group is profinite, hence totally disconnected; in particular no quotient is connected, so no quotient is $S^1$.

*(c)* For odd $p$, $\mathbb Z_p^\times\cong\mu_{p-1}\times(1+p\mathbb Z_p)$ and $\log:1+p\mathbb Z_p\xrightarrow{\sim}p\mathbb Z_p\cong\mathbb Z_p$ is a topological isomorphism. For $p=2$, $\mathbb Z_2^\times=\{\pm1\}\times(1+4\mathbb Z_2)$ and $\log:1+4\mathbb Z_2\xrightarrow{\sim}4\mathbb Z_2\cong\mathbb Z_2$. Composing the projection $C_{\mathbb Q}^1\cong\prod_q\mathbb Z_q^\times\to\mathbb Z_p^\times$ with these projections gives the stated quotients. The dual characters are restrictions of characters of $\mathbb Z_p^\times$ to the principal units, hence multiplicative, not additive. $\square$

**Corollary 2.2 (no simultaneous local circles).** No compact quotient of $\mathbb A_{\mathbb Q}/\mathbb Q$ or of $C_{\mathbb Q}^1$ is isomorphic to a group containing both $S^1$ and $\mathbb Z_p$ as quotients. More precisely, every compact quotient of $\mathbb A_{\mathbb Q}/\mathbb Q$ is connected (a solenoid) and has no $\mathbb Z_p$ quotient, while every compact quotient of $C_{\mathbb Q}^1$ is profinite and has no $S^1$ quotient.

*Proof.* Immediate from Theorem 2.1: quotients of quotients are quotients; connected groups cannot surject onto totally disconnected $\mathbb Z_p$, and totally disconnected groups cannot surject onto connected $S^1$. $\square$

**Remark 2.2.1 (closed subgroups).** If “contains” is read as “contains a closed subgroup isomorphic to”, the conclusion is the same. Closed subgroups $H$ of a compact abelian group $G$ correspond to quotients $\widehat G/H^\perp$ of $\widehat G$. For $G=\mathbb A_{\mathbb Q}/\mathbb Q$, $\widehat G=\mathbb Q$ is divisible; a closed subgroup $H\cong S^1$ would give a quotient $\mathbb Q\twoheadrightarrow\mathbb Z$, impossible because quotients of divisible groups are divisible and $\mathbb Z$ is not. (On the other hand $\mathbb A_{\mathbb Q}/\mathbb Q$ does contain closed subgroups isomorphic to $\mathbb Z_p$, dual to the quotient $\mathbb Q\twoheadrightarrow\mathbb Q_p/\mathbb Z_p$ obtained from $\mathbb Q/\mathbb Z\twoheadrightarrow(\mathbb Q/\mathbb Z)[p^\infty]\cong\mathbb Q_p/\mathbb Z_p$.) For $G=C_{\mathbb Q}^1$ profinite, every closed subgroup is profinite, so it contains no $S^1$. Thus neither compact adele-class group contains both an $S^1$ and a $\mathbb Z_p$ even as closed subgroups.

**Remark 2.3 (the noncompact loophole).** The full idele class group is
$$C_{\mathbb Q}\cong C_{\mathbb Q}^1\times\mathbb R_{>0}\cong\widehat{\mathbb Z}^{\times}\times\mathbb R_{>0}.$$
It is noncompact. Quotienting by a discrete lattice $\Lambda_\lambda=e^{\lambda\mathbb Z}\subset\mathbb R_{>0}$ ($\lambda>0$) gives the compact group
$$C_{\mathbb Q}/\Lambda_\lambda\cong \widehat{\mathbb Z}^{\times}\times S^1,$$
which does have both a profinite factor $\widehat{\mathbb Z}^{\times}$ (hence $\mathbb Z_p$ quotients) and an archimedean circle quotient. However, $\Lambda_\lambda$ is not arithmetic (it is not contained in the image of $\mathbb Q^\times$, which has already been divided out), $\lambda$ is an arbitrary continuous parameter, and the quotient is a direct product of two independent models rather than a single adele-class quotient by $\mathbb Q^\times$. Thus this loophole does not give a canonical compact adelic unification; it is a product of the two separate frameworks. We record it to delimit the no-go statement precisely.

### 2.2 Additive finite-level quotients and quantization of the circumference

We recall the finite-level collapse of m5.

**Theorem 2.4 (additive finite-level quantization).** Let $K\subset\mathbb A_{\mathbb Q,f}$ be a compact open subgroup. Then there is a unique $N\in\mathbb Q_{>0}$ such that
$$K=N\widehat{\mathbb Z}=\prod_p p^{v_p(N)}\mathbb Z_p,$$
and
$$\mathbb A_{\mathbb Q}/(\mathbb Q+K)\cong\mathbb R/N\mathbb Z.$$
Consequently:
1. The archimedean circumference $L$ of the resulting circle $S^1(L)=\mathbb R/L\mathbb Z$ is exactly $L=N$, hence is arithmetically quantized: $L\in\mathbb Q_{>0}$. In particular no irrational circumference arises.
2. Writing $L_p:=p^{v_p(N)}\in\mathbb Q_p^\times$ for the local $p$-adic lattice scale, we have $|L_p|_p=p^{-v_p(N)}$ and
   $$L=\prod_p L_p,\qquad |L|_\infty\prod_p|L_p|_p=N\cdot N^{-1}=1.$$
   Thus prescribing an archimedean circumference $L_\infty>0$ and local $p$-adic levels $L_p=p^{n_p}$ is possible for a finite-level additive quotient if and only if $L_\infty=\prod_p p^{n_p}\in\mathbb Q_{>0}$ (with $n_p=0$ for almost all $p$).
3. Conversely every $N\in\mathbb Q_{>0}$ occurs, via $K=N\widehat{\mathbb Z}$.

*Proof.* The existence and uniqueness $K=N\widehat{\mathbb Z}$ and the isomorphism $\mathbb A_{\mathbb Q}/(\mathbb Q+K)\cong\mathbb R/N\mathbb Z$ are m5, Lemma 3.1 and Theorem 3.2. Since $K_p=N\mathbb Z_p=p^{v_p(N)}\mathbb Z_p$, the local scale $L_p=p^{v_p(N)}$ has $|L_p|_p=p^{-v_p(N)}$ and $N=\prod_p p^{v_p(N)}=\prod_p L_p$. The product formula for the tuple $(N,(L_p)_p)$ is then immediate. Conversely, given $N\in\mathbb Q_{>0}$, $K=N\widehat{\mathbb Z}$ is compact open and the quotient is $\mathbb R/N\mathbb Z$. $\square$

**Remark 2.5 (normalization).** In the dossier convention $S^1(L)=\mathbb R/L\mathbb Z$ has radius $R=L/(2\pi)$ and momentum $k/R=2\pi k/L$. Thus $L=N$ gives energies $(2\pi k/N)^2$ and spectral zeta $2(N/2\pi)^{2s}\zeta(2s)$. In the rescaled convention of m5 (where the character $e^{2\pi i kx/N}$ is assigned eigenvalue $(k/N)^2$), the spectral zeta is $2N^{2s}\zeta(2s)$. The quantization statement $L=N\in\mathbb Q_{>0}$ is convention-independent.

### 2.3 Multiplicative finite-level quotients

For $N\ge1$ define the principal congruence subgroup
$$U_N:=\{u\in\widehat{\mathbb Z}^{\times}:u\equiv1\pmod N\}
=\prod_{p\mid N}(1+p^{v_p(N)}\mathbb Z_p)\times\prod_{p\nmid N}\mathbb Z_p^\times.$$

**Theorem 2.6 (multiplicative finite-level quotients).** Under $C_{\mathbb Q}^1\cong\widehat{\mathbb Z}^{\times}$ of Proposition 1.1, the quotient by $U_N$ is
$$X_N:=C_{\mathbb Q}^1/U_N\cong(\mathbb Z/N\mathbb Z)^{\times},\qquad |X_N|=\varphi(N).$$
Its dual group consists of all Dirichlet characters modulo $N$, i.e. the characters $\chi\in\widehat{C_{\mathbb Q}^1}$ with conductor $N_\chi\mid N$. More generally, for any open subgroup $U\subset\widehat{\mathbb Z}^{\times}$, the quotient $\widehat{\mathbb Z}^{\times}/U$ is a finite abelian group, and every compact quotient of $C_{\mathbb Q}^1$ is a profinite (inverse) limit of such finite quotients.

*Proof.* The isomorphism $C_{\mathbb Q}^1\cong\widehat{\mathbb Z}^{\times}$ maps $U_N$ to the kernel of the reduction map $\widehat{\mathbb Z}^{\times}\to(\mathbb Z/N\mathbb Z)^{\times}$, which exists because $\widehat{\mathbb Z}^{\times}=\varprojlim_M(\mathbb Z/M\mathbb Z)^{\times}$. Hence the quotient is $(\mathbb Z/N\mathbb Z)^{\times}$. Its dual is the dual of $(\mathbb Z/N)^\times$, namely Dirichlet characters mod $N$; by Proposition 1.1 and the conductor definition, these are precisely the tuples with $k_p\le v_p(N)$ for all $p$, i.e. $N_\chi\mid N$. The last assertion is the standard structure of profinite compact abelian groups. $\square$

**Corollary 2.7 (simultaneous local data).** At finite multiplicative level, local levels $k_p\ge1$ can be prescribed independently at finitely many primes, giving $N=\prod_p p^{k_p}$ and $|X_N|=\varphi(N)=\prod_p\varphi(p^{k_p})$. There is no archimedean circle factor and no archimedean radius quantization; the archimedean place contributes only the sign parity of a character. The global spectral scale $R>0$ in the conductor Laplacian is a free continuous parameter.

### 2.4 Product-formula rigidity of the mode lattice

**Proposition 2.8 (additive rank-one rigidity).**
*(a)* The map
$$\mathbb Q^\times\longrightarrow \prod_v\mathbb R_{>0},\qquad q\longmapsto (|q|_v)_v,$$
is injective modulo sign. Its image consists exactly of tuples $(\rho_v)_v$ such that $\rho_p\in p^{\mathbb Z}$ for every $p$, $\rho_p=1$ for almost all $p$, and $\prod_v\rho_v=1$. The sign ambiguity is $q\leftrightarrow -q$.
*(b)* For any $T>0$ the set $\{q\in\mathbb Q:|q|_\infty\le T\}$ is infinite. Hence a translation-invariant operator on $\mathbb A_{\mathbb Q}/\mathbb Q$ with eigenvalue $(2\pi q)^2$ (or any continuous function of $|q|_\infty$ alone) does not have compact resolvent. The proper additive product-formula operator requires the renormalized weight $E_2(q)=\sum_v(|q|_v^2-1)$ of m5, whose spectral zeta diverges for all $s$ (m5, Theorem 5.1; m8, Theorem 4.1).
*(c)* If one chooses an idele class $[R]\in\mathbb A_{\mathbb Q}^\times/\mathbb Q^\times$ with local radii $\rho_v=|R_v|_v$, the local KK momenta of a mode $q\in\mathbb Q^\times$ are $m_v(q)=|q|_v/\rho_v$ and satisfy
$$\prod_v m_v(q)=\frac{1}{\prod_v\rho_v}=\frac{1}{|R|_{\mathbb A}}.$$
If the content is normalized to $|R|_{\mathbb A}=1$, then the archimedean radius is determined by the $p$-adic radii: $\rho_\infty=(\prod_p\rho_p)^{-1}$ (m8, Theorem 2.1).

*Proof.* (a) If $q,q'\in\mathbb Q^\times$ have $|q|_v=|q'|_v$ for all $v$, then $v_p(q)=v_p(q')$ for all primes $p$, so $q/q'$ has no prime divisors in numerator or denominator, hence $q'=\pm q$. Conversely, given $(\rho_v)$ with $\rho_p=p^{n_p}\in p^{\mathbb Z}$ (almost all $n_p=0$) and $\prod_v\rho_v=1$, set $q=\pm\prod_p p^{-n_p}$; then $|q|_p=p^{-v_p(q)}=p^{n_p}=\rho_p$ and $|q|_\infty=\prod_p p^{v_p(q)}=\prod_p p^{-n_p}=(\prod_p\rho_p)^{-1}=\rho_\infty$ by the product condition. (b) $\mathbb Q$ is dense in $\mathbb R$. (c) is immediate from (a) and the product formula. $\square$

**Remark 2.9 (multiplicative product formula is non-scalar).** For $C_{\mathbb Q}^1$ the dual is the direct sum of local character groups, and the global conductor is multiplicative: $N_\chi=\prod_p N_{\chi,p}$ with $N_{\chi,p}=p^{k_p}$. Hence the natural momentum $N_\chi/R$ and the quadratic conductor Laplacian $\Delta_R\chi=(N_\chi/R)^2\chi$ are multiplicative in local data and non-scalar; this is precisely why the multiplicative adelic KK model avoids the additive product-formula collapse $|q|_{\mathbb A}=1$. It does not contradict Theorem 2.1: the multiplicative local factors are characters of the compact groups $\mathbb Z_p^\times$, not additive circle modes.

---

## 3. Finite-level spectra and comparison with the $p$-adic compact circle

### 3.1 Additive finite-level spectra

For $N\in\mathbb Q_{>0}$, the quotient $\mathbb A_{\mathbb Q}/(\mathbb Q+N\widehat{\mathbb Z})\cong\mathbb R/N\mathbb Z$ has characters $e^{2\pi i kx/N}$, $k\in\mathbb Z$. In the dossier normalization (momentum $k/R=2\pi k/L$ with $L=N$) the Laplacian has eigenvalues $(2\pi k/N)^2$, heat trace
$$\theta_N(t)=\sum_{k\in\mathbb Z}e^{-t(2\pi k/N)^2}
=\frac{N}{2\sqrt{\pi t}}\sum_{m\in\mathbb Z}e^{-N^2m^2/(4t)},$$
and reduced spectral zeta
$$\zeta_{S^1(N)}(s)=2\sum_{k\ge1}\Bigl(\frac{2\pi k}{N}\Bigr)^{-2s}
=2\Bigl(\frac{N}{2\pi}\Bigr)^{2s}\zeta(2s),\qquad \Re s>\tfrac12.$$
In m5's rescaled convention the factor $(2\pi)^{-2s}$ is absent: $2N^{2s}\zeta(2s)$. This is the archimedean circle zeta of the dossier; no genuinely $p$-adic finite-level spectrum occurs. The small-$t$ Poisson form shows the characteristic $t^{-1/2}$ divergence with coefficient proportional to $N$; in particular finite-level additive heat traces are unbounded as $t\to0^+$.

### 3.2 Multiplicative finite-level spectra and local Euler factors

Let $\Delta_R$ be the conductor Laplacian on $C_{\mathbb Q}^1$:
$$\Delta_R\chi=\begin{cases}0,&\chi=1,\\[1mm] \dfrac{N_\chi^2}{R^2}\chi,&\chi\ne1.\end{cases}$$
It has compact resolvent (m3, Section 1). Let $N\ge1$. Since $U_N$ is defined by conductor bounds, the subspace $L^2(X_N)$ is invariant under $\Delta_R$; its characters are the Dirichlet characters modulo $N$ and their conductors divide $N$.

**Theorem 3.1 (finite-level multiplicative spectrum and zeta).** On $X_N=C_{\mathbb Q}^1/U_N\cong(\mathbb Z/N\mathbb Z)^\times$:
1. The spectrum of $\Delta_R$ is
   $$\sigma(\Delta_R|_{X_N})=\left\{\frac{d^2}{R^2}:d\mid N\right\},$$
   with multiplicity $P(d)$ for the eigenvalue $d^2/R^2$; in particular $0$ has multiplicity $P(1)=1$ (the trivial character), and the total number of modes is
   $$\sum_{d\mid N}P(d)=\varphi(N).$$
2. The reduced spectral zeta and heat trace are
   $$Z_{R,N}(s):=\sum_{\chi\in\widehat{X_N}\setminus\{1\}}\Bigl(\frac{N_\chi^2}{R^2}\Bigr)^{-s}
   =R^{2s}\Bigl(\sum_{d\mid N}P(d)d^{-2s}-1\Bigr),$$
   $$\Theta_{R,N}(t):=\operatorname{Tr}_{L^2(X_N)}e^{-t\Delta_R}
   =1+\sum_{\substack{d\mid N\\ d>1}}P(d)e^{-t d^2/R^2}.$$
   In particular $Z_{R,N}$ is an entire finite exponential sum and $\Theta_{R,N}(t)\to\varphi(N)$ as $t\to0^+$.
3. For every $N\ge1$,
   $$\sum_{d\mid N}P(d)d^{-z}=\prod_{p^k\Vert N}L_{p,k}(p^{-z}),\qquad
   L_{p,k}(X):=\sum_{j=0}^{k}P(p^j)X^j,$$
   and hence
   $$Z_{R,N}(s)=R^{2s}\Bigl(\prod_{p^k\Vert N}L_{p,k}(p^{-2s})-1\Bigr).$$
4. Explicitly, for $k\ge1$,
   $$L_{p,k}(X)=1+(p-2)X+(p-1)^2X^2\sum_{j=2}^{k}(pX)^{j-2}
   =\frac{(1-X)^2-(p-1)^2p^{k-1}X^{k+1}}{1-pX}.$$

*Proof.* By Theorem 2.6, $\widehat{X_N}$ consists of all characters of $C_{\mathbb Q}^1$ with conductor dividing $N$; grouping them by exact conductor $d\mid N$ gives multiplicities $P(d)$. This proves (1). The eigenvalue on a character of conductor $d$ is $d^2/R^2$ by definition of $\Delta_R$, giving (2); the sum over $d\mid N$ includes $d=1$ (zero mode), hence the $-1$ in the reduced zeta. Since $P$ is multiplicative and $d\mapsto d^{-z}$ is completely multiplicative, the divisor sum factorizes:
$$\sum_{d\mid N}P(d)d^{-z}=\prod_{p^k\Vert N}\sum_{j=0}^{k}P(p^j)p^{-jz}
=\prod_{p^k\Vert N}L_{p,k}(p^{-z}),$$
which is (3). For (4), use $P(1)=1$, $P(p)=p-2$, $P(p^j)=(p-1)^2p^{j-2}$ ($j\ge2$) to sum the geometric series:
$$\begin{aligned}
L_{p,k}(X)&=1+(p-2)X+(p-1)^2X^2\sum_{j=2}^{k}(pX)^{j-2}\\
&=1+(p-2)X+(p-1)^2X^2\frac{1-(pX)^{k-1}}{1-pX}\\
&=\frac{(1+(p-2)X)(1-pX)+(p-1)^2X^2(1-(pX)^{k-1})}{1-pX}\\
&=\frac{(1-X)^2-(p-1)^2p^{k-1}X^{k+1}}{1-pX}.
\end{aligned}$$
Here the last identity uses $(1+(p-2)X)(1-pX)+(p-1)^2X^2=(1-X)^2$. $\square$

**Remark 3.2.** The local polynomial $L_{p,k}$ is the $p$-local Euler factor of the global series $\sum_f P(f)f^{-z}=\zeta(z-1)/\zeta(z)^2$ truncated at conductor $p^k$. For $k\to\infty$ and $|X|<1/p$ it converges to
$$L_p(X):=\sum_{j\ge0}P(p^j)X^j=\frac{(1-X)^2}{1-pX}.$$

### 3.3 Multiplicity identities: $\varphi(p^r)$, $P(p^r)$, and finite-level gluing

The following identities are the exact sense in which the local additive $p$-adic shell multiplicities and the global primitive-character multiplicities are related.

**Theorem 3.3 (Möbius multiplicity theorem).**
1. The $p$-adic compact-circle shell at level $r$ has
   $$m_p(r):=(p-1)p^{r-1}=\varphi(p^r)$$
   characters, i.e. the shell $\{\eta\in p^{-r}\mathbb Z_p/\mathbb Z_p:|\eta|_p=p^r\}$ has cardinality $\varphi(p^r)$. With $m_p(0):=1=\varphi(1)$,
   $$P(p^r)=m_p(r)-m_p(r-1)=\varphi(p^r)-\varphi(p^{r-1}),\qquad r\ge1.$$
2. With
   $$\Phi_p(X):=\sum_{r\ge0}\varphi(p^r)X^r=\frac{1-X}{1-pX},\qquad
   \Psi_p(X):=\sum_{r\ge0}P(p^r)X^r=\frac{(1-X)^2}{1-pX},$$
   one has
   $$\Psi_p(X)=(1-X)\Phi_p(X).$$
3. At finite level $k\ge1$,
   $$\Phi_{p,k}(X):=\sum_{r=0}^{k}\varphi(p^r)X^r,\qquad
   (1-X)\Phi_{p,k}(X)=L_{p,k}(X)-\varphi(p^k)X^{k+1}.$$
4. Globally, for $N\ge1$,
   $$\sum_{d\mid N}P(d)=\varphi(N)=\prod_{p^k\Vert N}m_p(k)=\prod_{p^k\Vert N}\varphi(p^k).$$
   Thus the number of modes of the finite-level adelic quotient $X_N$ equals the product over $p\mid N$ of the top nonzero shell multiplicities of the local additive $p$-adic compact circles at levels $k=v_p(N)$.

*Proof.* (1) For $\eta=a/p^r\in p^{-r}\mathbb Z_p/\mathbb Z_p$ with $p\nmid a$, the character $\chi_\eta$ has exact order $p^r$; the number of elements of exact order $p^r$ in the cyclic group $p^{-r}\mathbb Z_p/\mathbb Z_p\cong\mathbb Z/p^r\mathbb Z$ is $\varphi(p^r)$. Alternatively, $\varphi(p^r)=(p-1)p^{r-1}$ is exactly the shell multiplicity in m2, Theorem 1. The difference formula is the local case of the definition of $P$: characters of $\mathbb Z_p^\times$ factoring through $(\mathbb Z/p^r\mathbb Z)^\times$ number $|(\mathbb Z/p^r\mathbb Z)^\times|=\varphi(p^r)$ (with $\varphi(p^0)=1$), those factoring through $(\mathbb Z/p^{r-1}\mathbb Z)^\times$ number $\varphi(p^{r-1})$, and the difference is exact conductor $p^r$.
(2) Summing the geometric series gives $\Phi_p(X)=1+(p-1)X/(1-pX)=(1-X)/(1-pX)$. Multiplying by $(1-X)$ gives $(1-X)^2/(1-pX)$, whose coefficient of $X^r$ is, for $r\ge1$, $\varphi(p^r)-\varphi(p^{r-1})=P(p^r)$ by (1), while the constant coefficient is $1=P(1)$.
(3) Coefficient comparison: for $0\le r\le k$, the coefficient of $X^r$ in $(1-X)\Phi_{p,k}(X)$ is $\varphi(p^r)-\varphi(p^{r-1})=P(p^r)$ (with $\varphi(p^{-1})$ absent at $r=0$, where the coefficient is $\varphi(1)=1=P(1)$); the coefficient of $X^{k+1}$ is $-\varphi(p^k)$. Hence $(1-X)\Phi_{p,k}(X)=L_{p,k}(X)-\varphi(p^k)X^{k+1}$.
(4) Multiplicativity of $P$ and the divisor-sum formula $\sum_{d\mid f}P(d)=\varphi(f)$ from Section 1.3 give $\sum_{d\mid N}P(d)=\varphi(N)$, and $\varphi(N)=\prod_{p^k\Vert N}\varphi(p^k)=\prod m_p(k)$. $\square$

Note that $L_{p,k}$ is the finite-level (truncated) adelic local factor, while $\Phi_{p,k}$ is the finite-level p-adic compact-circle full partition polynomial (including zero mode). The identity in (3) is the exact finite-level boundary correction: the adelic primitive factor equals $(1-X)$ times the p-adic full partition polynomial plus a single top-degree boundary term.

### 3.4 Zeros of finite-level adelic factors versus finite-level p-adic zeros

The finite-level $p$-adic compact-circle zeta is (m2, Theorem 6)
$$\zeta_{\alpha,n}(s)=\sum_{r=1}^{n}\varphi(p^r)p^{-\alpha rs}
=\frac{p-1}{p^{\alpha s}-p}\bigl(1-p^{n(1-\alpha s)}\bigr).$$
Its zeros are exactly
$$s=\frac{1}{\alpha}\Bigl(1-\frac{2\pi i m}{n\log p}\Bigr),\qquad m\in\mathbb Z,\quad n\nmid m,$$
all on the vertical line $\Re s=1/\alpha$.

For the adelic local factor we have a completely different one-sided zero distribution.

**Theorem 3.4 (one-sided zero localization).** Fix a prime $p$ and $k\ge1$, and let
$$L_{p,k}(X)=\sum_{j=0}^{k}P(p^j)X^j.$$
1. If $(p,k)=(2,1)$, then $L_{2,1}(X)=1$ has no zeros.
2. For every $(p,k)\ne(2,1)$, $L_{p,k}$ has exactly $k$ zeros (counting multiplicity), and every zero $X\in\mathbb C$ satisfies
   $$|X|>p^{-1}.$$
3. For every $0<\varepsilon<\min(1,p-1)$ and every
   $$k\ge K(p,\varepsilon):=\left\lceil\frac{2\log\!\big((p+1+\varepsilon)/(p-1)\big)}{\log(1+\varepsilon)}\right\rceil,$$
   every zero satisfies
   $$|X|<\frac{1+\varepsilon}{p}.$$
4. Consequently, for any $\alpha>0$, every zero $s$ of $L_{p,k}(p^{-\alpha s})$ satisfies
   $$\Re s<\frac{1}{\alpha},$$
   and for every $\delta>0$ there is $k_0(p,\alpha,\delta)$ such that for $k\ge k_0$ all zeros satisfy
   $$\frac{1}{\alpha}-\delta<\Re s<\frac{1}{\alpha}.$$
   In particular the zero set of $L_{p,k}(p^{-\alpha s})$ is disjoint from the zero set of $\zeta_{\alpha,n}(s)$, which lies exactly on $\Re s=1/\alpha$; the adelic local zeros approach the line $\Re s=1/\alpha$ from the left as $k\to\infty$.

*Proof.* For $k\ge1$ the rational identity of Theorem 3.1(4) gives
$$L_{p,k}(X)=\frac{N_{p,k}(X)}{1-pX},\qquad
N_{p,k}(X):=(1-X)^2-(p-1)^2p^{k-1}X^{k+1}.$$
We have $N_{p,k}(1/p)=0$ and $L_{p,k}(1/p)=\sum_{j=0}^{k}P(p^j)p^{-j}>0$ (for $(p,k)\ne(2,1)$; indeed $P(1)=1$ already gives a positive term), so the denominator $1-pX$ has a simple zero at $X=1/p$ and $X=1/p$ is a removable singularity of $N_{p,k}/(1-pX)=L_{p,k}$, not a zero. Also for $(p,k)\ne(2,1)$ the degree of $N_{p,k}$ is $k+1$: the only case where the leading terms ($X^2$ from $(1-X)^2$ and $(p-1)^2p^{k-1}X^{k+1}$) cancel is $(p-1)^2p^{k-1}=1$, i.e. $p=2,k=1$. Thus $N_{p,k}$ has $k+1$ zeros and $L_{p,k}$ has $k$ zeros.

Set $A(X)=(1-X)^2$ and $C(X)=(p-1)^2p^{k-1}X^{k+1}=(1-1/p)^2(pr)^{k+1}$ for $|X|=r$. For $0<r\le1/p$,
$$|A(X)|=|1-X|^2\ge(1-r)^2\ge(1-1/p)^2\ge |C(X)|,$$
and equality requires simultaneously $r=1/p$ and $|1-X|=1-|X|$, i.e. $X$ positive real, so $X=1/p$. On any circle $|X|=r<1/p$ the inequality is strict and $A$ has no zeros in $|X|<1/p$ (its zeros are at $X=1$), so by Rouché's theorem $N_{p,k}=A-C$ has no zeros in $|X|<1/p$. On $|X|=1/p$ its only zero is $X=1/p$. Hence the remaining $k$ zeros of $N_{p,k}$, which are the zeros of $L_{p,k}$, all satisfy $|X|>1/p$. This proves (2).

For (3), take $r=(1+\varepsilon)/p<1$ and $|X|=r$. Then
$$|A(X)|\le(1+r)^2,\qquad |C(X)|=(1-1/p)^2(1+\varepsilon)^{k+1}.$$
The inequality $|C(X)|>|A(X)|$ holds if
$$(1-1/p)^2(1+\varepsilon)^{k+1}>(1+r)^2
=\Bigl(1+\frac{1+\varepsilon}{p}\Bigr)^2,$$
equivalently
$$(1+\varepsilon)^{k+1}>\left(\frac{p+1+\varepsilon}{p-1}\right)^2.$$
This is exactly the condition $k\ge K(p,\varepsilon)$ in the statement (for $0<\varepsilon<p-1$ we have $r<1$). On $|X|=r$, $C$ has $k+1$ zeros in $|X|<r$ (all at $0$), so $N_{p,k}$ has $k+1$ zeros in $|X|<r$ by Rouché. Since all its zeros except $1/p$ already satisfy $|X|>1/p$, the $k$ zeros of $L_{p,k}$ satisfy $1/p<|X|<r=(1+\varepsilon)/p$. This proves (3).

For (4), write $X=p^{-\alpha s}=e^{-\alpha s\log p}$, so $|X|=p^{-\alpha\Re s}$. The inequality $|X|>1/p$ is $\Re s<1/\alpha$. Given $\delta>0$, choose $0<\varepsilon<\min(1,p-1)$ with $\log(1+\varepsilon)/\log p<\alpha\delta$ (equivalently $\varepsilon<p^{\alpha\delta}-1$). Then for $k\ge K(p,\varepsilon)$, $|X|<(1+\varepsilon)/p$ gives
$$\alpha\Re s=-\frac{\log|X|}{\log p}>1-\frac{\log(1+\varepsilon)}{\log p}>1-\alpha\delta,$$
i.e. $\Re s>1/\alpha-\delta$. The disjointness from the $p$-adic zero line follows from the strict inequality $\Re s<1/\alpha$. $\square$

**Example 3.5.** For $p=3,k=2$, $L_{3,2}(X)=1+X+4X^2$ has zeros $X=(-1\pm i\sqrt{15})/8$ of modulus $1/2$, so $|3X|=3/2>1$ and $\Re s=\log2/\log3\approx0.63093<1$ for $X=3^{-s}$. For $p=3,k=1$, $L_{3,1}(X)=1+X$ has zero $X=-1$, giving $\Re s=0$. For $p=2,k=2$, $L_{2,2}(X)=1+X^2$ has zeros $\pm i$, again $\Re s=0$. All are strictly left of $\Re s=1$; as $k$ grows they move toward the line (see [`checks.txt`](checks.txt), Section 4).

### 3.5 A finite-level quotient obstruction: units versus additive local circles

The product of the finite local additive $p$-adic circles at levels $k_p=v_p(N)$ is
$$\prod_{p^{k_p}\Vert N} C_{k_p},\qquad C_k:=p^{-k}\mathbb Z_p/\mathbb Z_p\cong\mathbb Z/p^k\mathbb Z.$$
It is cyclic of order $N$ (Chinese remainder theorem), hence isomorphic to $\mathbb Z/N\mathbb Z$. One might ask whether the finite-level multiplicative adelic quotient $X_N\cong(\mathbb Z/N\mathbb Z)^\times$ is a quotient of this product of local additive circles. The answer is almost always no.

**Proposition 3.6.** $(\mathbb Z/N\mathbb Z)^\times$ is a quotient of $\mathbb Z/N\mathbb Z$ (equivalently, of $\prod_{p^k\Vert N}C_k$) if and only if
$$N\in\{1,2,4\}\cup\{2\cdot3^j:j\ge1\}.$$

*Proof.* A quotient of the cyclic group $\mathbb Z/N\mathbb Z$ is cyclic and has order dividing $N$. Thus a necessary condition is that $(\mathbb Z/N)^\times$ be cyclic and satisfy $\varphi(N)\mid N$. We use the standard classification of $N$ with $(\mathbb Z/N)^\times$ cyclic:
$$N\in\{1,2,4,p^j,2p^j:\ p\text{ odd prime},\ j\ge1\}.$$
For completeness: by the Chinese remainder theorem $(\mathbb Z/N)^\times\cong\prod_{p^k\Vert N}(\mathbb Z/p^k)^\times$. For odd $p$, $(\mathbb Z/p^k)^\times$ is cyclic (it has order $p^{k-1}(p-1)$ and contains a Teichmüller subgroup of order $p-1$ and a principal-unit subgroup $1+p\mathbb Z_p$ of order $p^{k-1}$, of coprime orders); $(\mathbb Z/2)^\times$ is trivial, $(\mathbb Z/4)^\times\cong C_2$, and $(\mathbb Z/2^k)^\times\cong C_2\times C_{2^{k-2}}$ for $k\ge3$ is not cyclic. A product of cyclic groups of pairwise coprime orders is cyclic; examining the $2$-part shows that at most one odd prime can occur, that the exponent of $2$ is at most $1$ when an odd prime occurs (or $N=2,4$ for the pure $2$-part), giving exactly the stated list. Now:
- $N=1,2,4$ clearly satisfy $\varphi(N)\mid N$ ($\varphi(1)=1$, $\varphi(2)=1$, $\varphi(4)=2$).
- If $N=p^j$ with $p$ odd, then $\varphi(N)=p^{j-1}(p-1)\mid p^j$ would imply $p-1\mid p$, impossible for odd $p$.
- If $N=2p^j$ with $p$ odd, then $\varphi(N)=p^{j-1}(p-1)\mid2p^j$ implies $p-1\mid2$, so $p=3$. Conversely for $N=2\cdot3^j$, $\varphi(N)=2\cdot3^{j-1}\mid2\cdot3^j=N$, and $(\mathbb Z/N)^\times\cong(\mathbb Z/3^j)^\times$ is cyclic of order $2\cdot3^{j-1}$, hence is the unique quotient of $\mathbb Z/N\mathbb Z$ of that order.
This proves the claim. $\square$

For example $N=3$: $|(\mathbb Z/3)^\times|=2\nmid3$; $N=8$: $(\mathbb Z/8)^\times\cong C_2\times C_2$ is not cyclic; $N=12$: $(\mathbb Z/12)^\times\cong C_2\times C_2$ is not cyclic. Thus even as abstract groups the finite-level multiplicative adelic quotient is usually not a quotient of the product of the local additive $p$-adic circles; spectral comparison (Theorem 3.4) shows the mismatch is much stronger than this group-theoretic obstruction.

**Remark 3.7 (heat traces at finite level).** For fixed finite $N$, the additive quotient is a continuous circle and its heat trace $\theta_N(t)$ diverges like $N/(2\sqrt{\pi t})$ as $t\to0^+$, whereas the multiplicative finite-level heat trace $\Theta_{R,N}(t)$ is a finite exponential sum with limit $\varphi(N)$ as $t\to0^+$. The p-adic finite-level full trace $1+\sum_{r=1}^{k}\varphi(p^r)e^{-tp^{\alpha r}}$ also tends to $p^k$ as $t\to0^+$. Thus finite-level additive and multiplicative models have qualitatively different ultraviolet behavior; this is another manifestation of the quotient dichotomy of Theorem 2.1.

---

## 4. Exact Euler products: full local partition functions and the primitive adelic factor

For a prime $p$ write $\zeta_p(z)=(1-p^{-z})^{-1}$ for the Euler factor of the Riemann zeta function. The local compact-circle zeta of m2 is
$$\zeta_{\alpha,p}(s)=\frac{p-1}{p^{\alpha s}-p}.$$
We include the zero mode and define the full local partition function
$$Z_{\alpha,p}^{\mathrm{full}}(s):=1+\zeta_{\alpha,p}(s).$$

**Theorem 4.1 (local identities and global Euler products).** Let $\alpha>0$.
1. For every prime $p$ and $s\in\mathbb C$,
   $$1+\zeta_{\alpha,p}(s)=\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
   =\frac{\zeta_p(\alpha s-1)}{\zeta_p(\alpha s)}.$$
2. For every prime $p$ and $|p^{1-\alpha s}|<1$ (equivalently $\Re(\alpha s)>1$),
   $$\sum_{r\ge0}\varphi(p^r)p^{-\alpha rs}
   =\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
   =1+\zeta_{\alpha,p}(s),$$
   and
   $$\sum_{r\ge0}P(p^r)p^{-\alpha rs}
   =\frac{(1-p^{-\alpha s})^2}{1-p^{1-\alpha s}}
   =(1-p^{-\alpha s})\bigl(1+\zeta_{\alpha,p}(s)\bigr)
   =\frac{\zeta_p(\alpha s-1)}{\zeta_p(\alpha s)^2}.$$
3. For $\Re(\alpha s)>2$, both Euler products converge absolutely and
   $$\prod_p\bigl(1+\zeta_{\alpha,p}(s)\bigr)
   =\prod_p\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
   =\frac{\zeta(\alpha s-1)}{\zeta(\alpha s)}
   =\sum_{n\ge1}\varphi(n)n^{-\alpha s},$$
   and
   $$\prod_p\frac{(1-p^{-\alpha s})^2}{1-p^{1-\alpha s}}
   =\frac{\zeta(\alpha s-1)}{\zeta(\alpha s)^2}
   =\sum_{f\ge1}P(f)f^{-\alpha s}.$$
4. At $\alpha=2$, multiplying by $R^{2s}$ and removing the trivial conductor $f=1$ gives the multiplicative adelic KK zeta
   $$Z_R(s)=R^{2s}\Bigl(\frac{\zeta(2s-1)}{\zeta(2s)^2}-1\Bigr),\qquad \Re s>1.$$

*Proof.* (1) is elementary:
$$1+\frac{p-1}{p^{\alpha s}-p}
=\frac{p^{\alpha s}-1}{p^{\alpha s}-p}
=\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
=\frac{\zeta_p(\alpha s-1)}{\zeta_p(\alpha s)}.$$
(2) The first series is the geometric series $\sum_{r\ge0}\varphi(p^r)X^r$ with $X=p^{-\alpha s}$ and $\varphi(p^r)=(p-1)p^{r-1}$ for $r\ge1$, $\varphi(1)=1$:
$$\sum_{r\ge0}\varphi(p^r)X^r=1+(p-1)X\sum_{r\ge1}(pX)^{r-1}
=1+\frac{(p-1)X}{1-pX}=\frac{1-X}{1-pX}.$$
The second series is $\sum_{r\ge0}P(p^r)X^r=(1-X)\frac{1-X}{1-pX}$ by Theorem 3.3(2). Substituting $X=p^{-\alpha s}$ and using (1) gives the displayed identities.

(3) For $\Re(\alpha s)>2$, put $\sigma=\Re(\alpha s)>2$. For large $p$,
$$\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
=1+O(p^{1-\sigma})$$
Since $\sum_p p^{1-\sigma}<\infty$ for $\sigma>2$, the first product converges absolutely. The second has local factor $1+O(p^{1-\sigma})$ as well (indeed $(1-X)^2/(1-pX)=1+(p-2)X+O(p^{2-2\sigma})=1+O(p^{1-\sigma})$ for $\sigma>2$), so it also converges absolutely. On any finite set of primes, the product of local factors telescopes:
$$\prod_{p\le P}\frac{1-p^{-\alpha s}}{1-p^{1-\alpha s}}
=\frac{\prod_{p\le P}(1-p^{-\alpha s})}{\prod_{p\le P}(1-p^{1-\alpha s})},$$
and the numerator/denominator converge to $1/\zeta(\alpha s)$ and $1/\zeta(\alpha s-1)$ respectively (both absolutely for $\sigma>2$). Hence the limit is $\zeta(\alpha s-1)/\zeta(\alpha s)$. Similarly the second product is $\zeta(\alpha s-1)/\zeta(\alpha s)^2$. The Dirichlet series identities $\sum\varphi(n)n^{-z}=\zeta(z-1)/\zeta(z)$ and $\sum P(f)f^{-z}=\zeta(z-1)/\zeta(z)^2$ follow from the same local factors (the second is m3, Proposition 2.1). (4) is the specialization $\alpha=2$, $z=2s$, with $R^{2s}$ inserted and the $f=1$ term $1$ removed. $\square$

**Corollary 4.2 (no naive local-factor factorization of $Z_R$).** The primitive adelic local factor is not the reduced local compact-circle zeta; rather
$$\frac{(1-p^{-2s})^2}{1-p^{1-2s}}
=(1-p^{-2s})\bigl(1+\zeta_{2,p}(s)\bigr)
=(1-p^{-2s})\frac{\zeta_p(2s-1)}{\zeta_p(2s)}.$$
Consequently, for $\Re s>1$,
$$\frac{\zeta(2s-1)}{\zeta(2s)^2}
=\frac{1}{\zeta(2s)}\prod_p\bigl(1+\zeta_{2,p}(s)\bigr),$$
and $Z_R(s)=R^{2s}\bigl(\zeta(2s)^{-1}\prod_p(1+\zeta_{2,p}(s))-1\bigr)$.
Thus the multiplicative adelic KK zeta is obtained from the product of full local compact-circle partition functions by the single fermionic Euler factor $1/\zeta(2s)=\prod_p(1-p^{-2s})$. Equivalently, the reduced local zeta obeys
$$\zeta_{\alpha,p}(s)=\Bigl(1-\frac1p\Bigr)p^{1-\alpha s}\zeta_p(\alpha s-1),$$
which is the starting point of the renormalized product of direction d1 (m8); the reduced product itself diverges without counterterms (m2, Proposition 14; direction d1). Including the zero mode replaces the divergent reduced product by the absolutely convergent ratio $\zeta(\alpha s-1)/\zeta(\alpha s)$.

**Proposition 4.3 (fractional conductor Laplacians).** For any $\beta>0$ define the translation-invariant operator on $L^2(C_{\mathbb Q}^1)$ by
$$\Delta_{R,\beta}\chi=\begin{cases}0,&\chi=1,\\[1mm] \dfrac{N_\chi^\beta}{R^\beta}\chi,&\chi\ne1.\end{cases}$$
Then $\Delta_{R,\beta}$ has compact resolvent, and its reduced spectral zeta is
$$Z_{R,\beta}(s)=R^{\beta s}\Bigl(\frac{\zeta(\beta s-1)}{\zeta(\beta s)^2}-1\Bigr),\qquad \Re s>\frac{2}{\beta},$$
with local Euler factors $L_p(p^{-\beta s})$. The convergence half-plane is exactly $\Re s>2/\beta$, determined by the pole of $\zeta(\beta s-1)$ at $s=2/\beta$ and the convergence of $\sum_n P(n)n^{-\beta s}$.

*Proof.* Since $\sum_{f\le X}P(f)=O(X^2)$ (from $\sum P(f)f^{-z}=\zeta(z-1)/\zeta(z)^2$ or m3, Proposition 2.1), the number of eigenvalues of $\Delta_{R,\beta}$ at most $T$ is $O(T^{2/\beta})$, hence finite for every $T$; compact resolvent follows. The spectral zeta is, by grouping characters by conductor,
$$\sum_{\chi\ne1}\Bigl(\frac{N_\chi^\beta}{R^\beta}\Bigr)^{-s}
=R^{\beta s}\sum_{f\ge2}P(f)f^{-\beta s}
=R^{\beta s}\Bigl(\frac{\zeta(\beta s-1)}{\zeta(\beta s)^2}-1\Bigr),$$
absolutely convergent for $\Re(\beta s)>2$. The Euler product is Theorem 4.1(3). $\square$

**Remark 4.4 (local-to-global dictionary).** The exact dictionary is:
$$\underbrace{1+\zeta_{\alpha,p}(s)}_{\substack{\text{full local additive}\\ p\text{-adic compact-circle partition}}}
=\frac{\zeta_p(\alpha s-1)}{\zeta_p(\alpha s)}
\quad\stackrel{\text{product over }p}{\Longrightarrow}\quad
\frac{\zeta(\alpha s-1)}{\zeta(\alpha s)}
=\sum\varphi(n)n^{-\alpha s},$$
and the primitive Dirichlet character local factor is obtained by multiplying by $(1-p^{-\alpha s})$:
$$\underbrace{\sum_{r\ge0}P(p^r)p^{-\alpha rs}}_{\substack{\text{local primitive}\\ \text{conductor factor}}}
=(1-p^{-\alpha s})\bigl(1+\zeta_{\alpha,p}(s)\bigr)
=\frac{\zeta_p(\alpha s-1)}{\zeta_p(\alpha s)^2}.$$
Thus the passage from the additive $p$-adic compact circle (which counts all local characters, including imprimitive ones) to primitive global conductors is a Möbius/fermionic exclusion factor $(1-p^{-\alpha s})$, implemented globally by $1/\zeta(\alpha s)$. At finite level the same statement has the single boundary correction of Theorem 3.3(3).

---

## 5. Where the prime-restricted tower sits, and what “unification” can mean

### 5.1 The prime-restricted archimedean tower is not a quotient spectrum

The prime-restricted archimedean tower has spectral zeta
$$Z_P(s)=2R^{2s}P(2s),\qquad P(s)=\sum_p p^{-s}.$$
It is a prime-indexed restriction of the archimedean circle spectrum (modes $|k|\in\mathcal P$). We record why it is not the spectrum of any of the canonical global compact adele-class quotients studied above.

1. **Not a finite-level additive quotient.** Every finite-level quotient of $\mathbb A_{\mathbb Q}/\mathbb Q$ is a circle $\mathbb R/N\mathbb Z$ whose spectrum is the full lattice $k\in\mathbb Z$ with zeta $2(N/2\pi)^{2s}\zeta(2s)$, which is meromorphic on $\mathbb C$ with a single pole at $s=1/2$ and has no natural boundary. By contrast $Z_P(s)=2R^{2s}\sum_p p^{-2s}$ has a natural boundary at $\Re s=0$ and singularities at $s=1/(2k)$ and $\rho/(2k)$ (squarefree $k$) (known from the dossier, Chapter 12; see also m5, Theorem 7.2, and the references there). The mode set $\{k\in\mathbb Z:|k|\text{ prime}\}\cup\{0\}$ is not a subgroup of $\mathbb Z$, so it cannot be the dual of a quotient.
2. **Not a finite-level multiplicative quotient.** Finite-level multiplicative zeta $Z_{R,N}(s)$ is an entire finite exponential sum (or a finite Dirichlet polynomial times $R^{2s}$), whereas $Z_P$ has infinitely many singularities and a natural boundary.
3. **Not the global multiplicative adelic zeta.** $Z_R(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)$ is meromorphic on $\mathbb C$ (ratio of zeta values) and has no natural boundary on $\Re s=0$; its conductor multiplicities average like $f$ with Dirichlet series $\zeta(z-1)/\zeta(z)^2$, not like the prime indicator.
4. **Its correct adelic location.** In the additive renormalized model $\Delta_{E_2}$ of m5, the single-prime stratum is exact:
   $$E_2(\pm p^n)=(p^n-p^{-n})^2,\qquad
   2\sum_p(p-p^{-1})^{-2s}
   =2\sum_{k\ge0}\binom{2s+k-1}{k}P(2s+2k),\qquad \Re s>\tfrac12,$$
   which extends meromorphically to $\Re s>0$ with singularities $1/(2k),\rho/(2k)$ and natural boundary $\Re s=0$ (m5, Theorem 7.2). Thus the prime-restricted tower is a stratum of the product-formula renormalized additive Laplacian, not a local Euler factor or a compact quotient spectrum.
5. **The adelic expression $P(2s)=\sum_p|p|_p^{2s}$** (m8, Section 6) is a sum over places, not a product over places; the Euler product over places of the corresponding local modes diverges (m8, Section 6; direction d1). This reinforces that the prime restriction is a place-indexed diagonal stratum.

### 5.2 What a global adelic framework can and cannot achieve

Collecting Theorems 2.1, 2.4, 2.6, 3.1, 3.3, 3.4, 4.1 and the obstructions above:

**What is possible.**
- A compact **additive** adele-class framework $\mathbb A_{\mathbb Q}/\mathbb Q=\widehat{\mathbb Q}$ exists. It is connected (solenoid), has finite-level quotients $\mathbb R/N\mathbb Z$ with $N\in\mathbb Q_{>0}$, and thereby reproduces archimedean circles with arithmetically quantized circumferences. Its dual modes are $q\in\mathbb Q$; local $p$-adic data appear only through the valuations $v_p(q)$ and the product formula. A compact-resolvent additive Laplacian requires the renormalized weight $E_2(q)=\sum_v(|q|_v^2-1)$ (m5, m8); its heat trace is finite for $t>0$ but its spectral zeta diverges for every $s$.
- A compact **multiplicative** adele-class framework $C_{\mathbb Q}^1\cong\widehat{\mathbb Z}^\times$ exists. It is profinite, has finite-level quotients $(\mathbb Z/N)^\times$, and its conductor Laplacian has compact resolvent and zeta $\zeta(2s-1)/\zeta(2s)^2$. Its local character multiplicities $\varphi(p^r)$ coincide with the $p$-adic compact-circle shell multiplicities; its primitive multiplicities $P(p^r)$ are their Möbius differences. The exact local identity $\sum_{r\ge0}P(p^r)p^{-\alpha rs}=(1-p^{-\alpha s})(1+\zeta_{\alpha,p}(s))$ and the Euler products of Theorem 4.1 give a precise positive unification at the level of partition functions/multiplicities.
- The **full local partition functions** (including zero modes) of the $p$-adic compact circles have an absolutely convergent product for $\Re(\alpha s)>2$ equal to $\zeta(\alpha s-1)/\zeta(\alpha s)$; multiplying by $1/\zeta(\alpha s)$ gives the primitive adelic series $\zeta(\alpha s-1)/\zeta(\alpha s)^2$. At finite level the same relation has the exact boundary term of Theorem 3.3(3).

**What is impossible.**
- No compact quotient of $\mathbb A_{\mathbb Q}/\mathbb Q$ or $C_{\mathbb Q}^1$ has both $S^1$ and additive $\mathbb Z_p$ as quotients (Theorem 2.1, Corollary 2.2).
- No finite-level additive adelic quotient has irrational circumference: $L=N\in\mathbb Q_{>0}$; prescribing arbitrary archimedean and $p$-adic radii requires $L_\infty=\prod_p p^{n_p}$ and the product formula (Theorem 2.4).
- The additive product formula $|q|_{\mathbb A}=1$ forces any Laplacian depending only on $|q|_{\mathbb A}$ (or only on the archimedean momentum in the global dual $\mathbb Q$) to be scalar or to fail compact resolvent (Proposition 2.8; m5, m8).
- The finite-level adelic local zeros $L_{p,k}(p^{-\alpha s})$ lie strictly in $\Re s<1/\alpha$ and approach the line from the left, while finite-level $p$-adic compact-circle zeros lie exactly on $\Re s=1/\alpha$; at the same order $\alpha$ the two zero sets are disjoint (Theorem 3.4). Moreover, a spectral matching with multiplicities would force the geometric ratio of successive eigenvalues to agree (hence $\alpha=2$ and $R=1$), and then $P(p^r)\ne\varphi(p^r)$ for every $r\ge1$ (Theorem 3.3), so the finite-level spectra cannot be matched.
- The finite-level multiplicative quotient $(\mathbb Z/N)^\times$ is usually not even a quotient of the product of local additive $p$-adic circles (Proposition 3.6).
- The prime-restricted archimedean tower is not a quotient spectrum or Euler factor; its natural boundary cannot arise from any of these canonical compact adele-class quotient zetas (Section 5.1).

**The noncompact product caveat.** If one allows quotients of the noncompact $C_{\mathbb Q}\cong C_{\mathbb Q}^1\times\mathbb R_{>0}$ by non-arithmetic lattices $e^{\lambda\mathbb Z}$, one obtains the compact product $\widehat{\mathbb Z}^\times\times S^1$, which topologically carries both local types. This is a direct product of two independent frameworks, with an arbitrary continuous parameter $\lambda$, not a single adele-class quotient by $\mathbb Q^\times$; it gives no canonical unification and its Laplacian spectrum is not the conductor spectrum of $C_{\mathbb Q}^1$. We regard this as the precise boundary of the no-go statement.

---

## 6. Certified and reproducible numerical/symbolic checks

All computations are in [`checks.py`](checks.py), whose saved output is [`checks.txt`](checks.txt). Reproduce with
```bash
python3 checks.py > checks.txt
```
The script uses SymPy for exact integer/polynomial identities and `mpmath` at 70 decimal digits (version 1.3.0) for roots and Euler products. It prints `ALL CHECKS PASSED`. The checks are:

1. **Arithmetic multiplicity identities** (exact integers, Section 1 of `checks.txt`).
   - $P(f)=\sum_{d\mid f}\mu(f/d)\varphi(d)$ for $1\le f\le2000$.
   - $P(p^r)=\varphi(p^r)-\varphi(p^{r-1})$ for primes $p<100$, $1\le r\le6$.
   - $\sum_{d\mid N}P(d)=\varphi(N)$ for $1\le N\le500$.
2. **Exact local polynomial identities** (SymPy, Section 2).
   - $L_{p,k}(X)=[(1-X)^2-(p-1)^2p^{k-1}X^{k+1}]/(1-pX)$ verified as an exact polynomial identity for all primes $p<30$, $1\le k\le6$.
   - $(1-X)\sum_{r=0}^{k}\varphi(p^r)X^r=L_{p,k}(X)-\varphi(p^k)X^{k+1}$ verified for the same range.
3. **Finite-level zeta factorization** (Section 3).
   - For $N=12,30,72,100$ at $z=3.7$, the direct divisor sum $\sum_{d\mid N}P(d)d^{-z}$ and the product $\prod_{p^k\Vert N}L_{p,k}(p^{-z})$ agree to better than $10^{-60}$.
4. **Zero localization** (Section 4; mpmath 70 digits, computed by `mp.polyroots` with high extraprecision).
   - For the pairs
     $$(p,k)=(2,2),(2,3),(2,4),(2,5),(2,6),(2,8),(2,12),(2,13),(3,1),(3,2),(3,4),(3,8),(3,9),(5,3),(5,5),(7,5),(7,4),(11,4),(11,3),(13,6),$$
     all computed zeros satisfy $|pX|>1$ and $\Re s<1$ (for $X=p^{-s}$). Samples:
     - $p=2,k=12$: $|2X|\in[1.0216791288242,1.1942055970775]$, $\Re s\in[0.7439487644,0.9690578291]$;
     - $p=3,k=8$: $|3X|\in[1.0273834597592,1.1739496761771]$, $\Re s\in[0.8540214261,0.975409669]$;
     - $p=7,k=5$: $|7X|\in[1.027311965832,1.1054576164685]$, $\Re s\in[0.9484768699,0.9861526756]$;
     - $p=13,k=6$: $|13X|\in[1.0089770416359,1.0438265154396]$, $\Re s\in[0.9832771347,0.9965157255]$.
   - The script also records the sufficient Rouché thresholds $K(p,0.2)$: $13$ for $p=2$, $9$ for $p=3$, $5$ for $p=5$, $4$ for $p=7$, $3$ for $p=11$; the computed maximal $|pX|$ at these $k$ is below $1.2$, in agreement with Theorem 3.4(3).
5. **$p$-adic finite-level zeros** (Section 5). For $(p,n,\alpha)=(3,2,1),(3,2,2),(5,3,1),(7,4,2)$, the formula $s=\alpha^{-1}(1-2\pi im/(n\log p))$ gives $\Re s=1/\alpha$ to 70 digits; contrast with the strict left half-plane for $L_{p,k}$.
6. **Euler products** (Section 6; primes up to $100000$, 9592 primes; elementary tail bound $4P^{2-z}/(z-2)$ with $P=10^5$, from $\sum_{n>P}n^{1-z}\le P^{2-z}/(z-2)$).
   - At $z=5$:
     $$\prod_{p\le10^5}\frac{1-p^{-z}}{1-p^{1-z}}-\frac{\zeta(z-1)}{\zeta(z)}=-2.92971528373\times10^{-17},$$
     $$\prod_{p\le10^5}\frac{(1-p^{-z})^2}{1-p^{1-z}}-\frac{\zeta(z-1)}{\zeta(z)^2}=-2.8253590101\times10^{-17},$$
     both below the elementary tail bound $1.33333\times10^{-15}$.
   - At $z=6$: errors $-2.15882191427\times10^{-22}$ and $-2.1220025607\times10^{-22}$, below tail bound $1.00000\times10^{-20}$.
   - The local identity $1+\zeta_{\alpha,p}(s)=(1-p^{-\alpha s})/(1-p^{1-\alpha s})$ was also checked at noninteger points $(p,\alpha,s)=(3,2,1.2),(7,3,0.9),(11,1,1.7)$ to 70 digits.
7. **Quotient obstruction** (Section 7). For $1\le N\le1000$, the script checks the standard classification: $(\mathbb Z/N)^\times$ is cyclic and $\varphi(N)\mid N$ exactly for
   $$N\in[1,2,4,6,18,54,162,486],$$
   matching $\{1,2,4\}\cup\{2\cdot3^j:j\ge1\}$ in this range (Proposition 3.6).
8. **Finite-level multiplicity/heat-trace comparison** (Section 8). For $p=3,k=2,R=1,t=1$:
   - adelic finite-level trace $=1+P(3)e^{-9}+P(9)e^{-81}=1.0001234098040866795$ with nonzero multiplicities $[1,4]$;
   - $p$-adic finite-level trace $=1+2e^{-9}+6e^{-81}=1.0002468196081733591$ with multiplicities $[2,6]$.
   The sequences differ as predicted by $P(p^r)=m_p(r)-m_p(r-1)$.

The script uses only exact SymPy integer/polynomial arithmetic and `mpmath`; no random or floating-point heuristic enters the proved identities. Root computations are numerical illustrations of Theorem 3.4, whose proof is analytic (Rouché).

---

## 7. Proved/computed/open ledger

| Item | Status | Where |
|---|---|---|
| $C_{\mathbb Q}^1\cong\widehat{\mathbb Z}^{\times}$, dual $\bigoplus_p\widehat{\mathbb Z_p^\times}$ | Proved | Prop. 1.1 |
| Every compact quotient of $\mathbb A_{\mathbb Q}/\mathbb Q$ is trivial, $S^1$, or a solenoid; no $\mathbb Z_p$ quotient | Proved | Thm. 2.1(a) |
| Every compact quotient of $C_{\mathbb Q}^1$ is profinite; no $S^1$ quotient; $\mathbb Z_p$ occurs via principal units | Proved | Thm. 2.1(b,c) |
| No compact quotient of either canonical group has both $S^1$ and $\mathbb Z_p$ | Proved | Cor. 2.2 |
| Finite-level additive quotient $\mathbb A_{\mathbb Q}/(\mathbb Q+K)\cong\mathbb R/N\mathbb Z$, $K=N\widehat{\mathbb Z}$ | Known (m5, Thm. 3.2); used | Thm. 2.4 |
| Arithmetic quantization $L=N\in\mathbb Q_{>0}$ and local scale product formula $L=\prod_p L_p$ | Proved (corollary of m5) | Thm. 2.4 |
| Finite-level multiplicative quotient $C_{\mathbb Q}^1/U_N\cong(\mathbb Z/N)^\times$, order $\varphi(N)$ | Proved | Thm. 2.6 |
| Additive mode rank-one rigidity; failure of compact resolvent for archimedean momentum | Proved | Prop. 2.8 |
| Finite-level multiplicative spectrum and zeta factorization into $L_{p,k}$ | Proved | Thm. 3.1 |
| Multiplicity identities $m_p(r)=\varphi(p^r)$, $P(p^r)=\varphi(p^r)-\varphi(p^{r-1})$, $\sum_{d\mid N}P(d)=\varphi(N)$ | Proved | Thm. 3.3 |
| Finite-level boundary identity $(1-X)\Phi_{p,k}=L_{p,k}-\varphi(p^k)X^{k+1}$ | Proved | Thm. 3.3(3) |
| One-sided zero localization for $L_{p,k}$ via Rouché; disjointness from p-adic zeros on $\Re s=1/\alpha$ | Proved | Thm. 3.4 |
| Quotient obstruction $(\mathbb Z/N)^\times$ vs product of local additive $p$-adic circles; exceptions $N\in\{1,2,4\}\cup\{2\cdot3^j\}$ | Proved | Prop. 3.6 |
| Exact local identity $1+\zeta_{\alpha,p}(s)=\zeta_p(\alpha s-1)/\zeta_p(\alpha s)$ and primitive factor $\zeta_p(\alpha s-1)/\zeta_p(\alpha s)^2$ | Proved | Thm. 4.1 |
| Global Euler products $\prod_p(1+\zeta_{\alpha,p})=\zeta(\alpha s-1)/\zeta(\alpha s)$ and $\prod_p\Psi_p=\zeta(\alpha s-1)/\zeta(\alpha s)^2$ | Proved | Thm. 4.1 |
| Fractional conductor Laplacians $\Delta_{R,\beta}$, zeta and convergence half-plane $\Re s>2/\beta$ | Proved | Prop. 4.3 |
| Prime-restricted tower not a quotient spectrum; located as single-prime stratum of $E_2$ | Known/assembled (m5, m8; dossier) | Sec. 5.1 |
| Numerical checks of identities, roots, Euler products, quotient classification | Computed (70 digits / exact) | Sec. 6, `checks.py`, `checks.txt` |
| Existence of a canonical compact adele-class group carrying both $S^1$ and $\mathbb Z_p$ as quotients | Proved impossible for canonical quotients; noncompact product caveat described | Thm. 2.1, Cor. 2.2, Rem. 2.3 |
| Spectral zeta / determinant of the non-arithmetic compact product $C_{\mathbb Q}/e^{\lambda\mathbb Z}\cong\widehat{\mathbb Z}^\times\times S^1$ | Open (not pursued; product spectrum with continuous $\lambda$ parameter) | — |
| Exact functional equation for the finite-level local polynomial $L_{p,k}$ (beyond zero localization) | Open; no simple $X\mapsto1/(pX)$ symmetry because of the boundary term | — |
| Naive product of the reduced compact-circle zetas $\zeta_{\alpha,p}$ (without zero mode) as a factorization of $Z_R$ | Diverges / needs renormalization (m2 Prop. 14; d1); exact full-partition alternative proved | Thm. 4.1, Cor. 4.2 |
| RH or zero-free regions for $\zeta$ used | None used | — |

**Inputs used.** We use standard Pontryagin duality for locally compact abelian groups, the structure of $\mathbb Z_p^\times$ and the logarithm on principal units, the Euler product for $\zeta$, and the standard classification of $N$ with $(\mathbb Z/N)^\times$ cyclic. We cite and build on accepted results:
- m2 (`smxvenfuf`): $p$-adic compact-circle spectrum, heat trace, zeta, finite-level zeros on $\Re s=1/\alpha$ (Theorem 6 there).
- m3 (`smxvenfuf`): $C_{\mathbb Q}^1$ character group, $P(f)$ and Dirichlet series $\zeta(z-1)/\zeta(z)^2$.
- m5 (`smxvenfuf`): additive product-formula obstruction, finite-level collapse $\mathbb A_{\mathbb Q}/(\mathbb Q+K)\cong\mathbb R/N\mathbb Z$, renormalized additive Laplacian $E_2$, prime-restricted stratum.
- m8 (`smxveokvc`): product-formula mass theorem, local KK radii and momenta, additive spectral-zeta divergence, Poisson--Connes trace formula.
- Direction d1 (`smxvgo1ze`): renormalized products of reduced local compact-circle zetas $\zeta_{\alpha,p}$; our Theorem 4.1 is the complementary full-partition identity including the zero mode.

No claim about the Riemann hypothesis, zero-free regions, or the precise asymptotic count of primitive characters beyond the standard pole/absolute-convergence statements is made.

---

## References (dossier and swarm files)

- Dossier/known results: `results/kk_findings/primetower_deep_dive/report.md`, `results/prime_tower_deep_dive.md`, `results/padic_prime_zeta_note.md`.
- `.ultramath/smxvenfuf/m2/report.md` ($p$-adic compact-circle KK, spectral zeta, finite-level zeros).
- `.ultramath/smxvenfuf/m3/report.md` (multiplicative adelic KK on $C_{\mathbb Q}^1$, conductor counting).
- `.ultramath/smxvenfuf/m5/report.md` (additive product-formula obstruction, finite-level collapse, renormalized $E_2$).
- `.ultramath/smxveokvc/m8/report.md` (product-formula mass theorem, additive spectral zeta divergence, Poisson--Connes trace).
- `.ultramath/smxvday9w/m2/report.md` ($p$-adic/adelic arithmetic of the prime-restricted tower).
