# Local-global factorization and sharp obstructions for multiplicative Kaluza--Klein spectral zetas over number fields

**Swarm `smxvgr9e1`, member m7, direction d2.**

All claimed theorems below are proved in this file unless explicitly marked
*computed*, *standard*, or *open*.  Every exact or numerical claim has a
reproducible script and saved output in `work/` (see the script index at the
end).  The companion results from `smxvenfuf/m3` (case $K=\mathbb Q$) are used
as a benchmark and are recovered in Theorem 4.3 and Corollary 2.4 below.

---

## 0. Executive summary and ledger

Let $K$ be a number field with ring of integers $\mathcal O_K$, places $v$, ring of adeles $\mathbb A_K$, and normalized absolute values
$|\cdot|_v$, so that the product formula is $|k|_{\mathbb A_K}=1$ for
$k\in K^\times$.  Put
$$
C_K^1:=\mathbb A_K^1/K^\times,\qquad
\mathbb A_K^1:=\{x\in\mathbb A_K^\times:\ |x|_{\mathbb A_K}=1\}.
$$
It is a compact abelian group.  Its torsion character group is the group of
finite-order Hecke characters $\chi$ of $K^\times\backslash\mathbb A_K^\times$;
each has a finite conductor ideal $\mathfrak f_\chi$ and norm
$N\mathfrak f_\chi$.  The torsion spectral zeta of the multiplicative
adelic KK operator is
$$
Z_{K,R}^{\mathrm{tor}}(s)
 :=\sum_{\chi\ne 1,\ \chi\ \mathrm{torsion}}
   \left(\frac{N\mathfrak f_\chi^{\,2}}{R^2}\right)^{-s}
 =R^{2s}\bigl(D_K(2s)-1\bigr),
\qquad
D_K(z):=\sum_{\mathfrak f}P_K(\mathfrak f)\,N\mathfrak f^{-z},
\tag{0.1}
$$
where $P_K(\mathfrak f)$ counts finite-order Hecke characters of exact
finite conductor $\mathfrak f$.

**Main results.**

1. **Exact global conductor count** (Theorem 2.2).
   $$
   A_K(\mathfrak f):=\#\{\chi:\mathfrak f_\chi\mid\mathfrak f\}
    =\frac{h_K\,2^{r_1}\,\Phi_K(\mathfrak f)}
           {[\mathcal O_K^\times:U_{\mathfrak f,+}]},
   \qquad
   P_K=\mu_K*A_K,
   $$
   with $\Phi_K(\mathfrak f)=|(\mathcal O_K/\mathfrak f)^\times|$ and
   $U_{\mathfrak f,+}$ the units $\equiv1\pmod{\mathfrak f}$ and totally
   positive.  Consequently
   $D_K(z)=\bigl(\sum_{\mathfrak f}A_K(\mathfrak f)N\mathfrak f^{-z}\bigr)/\zeta_K(z)$.

2. **Universal finite-place local factors** (Theorem 3.1).  At a prime ideal
   $\mathfrak p$ of norm $q=N\mathfrak p$, the local conductor zeta is
   $$
   F_{\mathfrak p}(z)
    :=\sum_{k\ge0}P_{\mathfrak p}(k)q^{-kz}
    =\frac{(1-q^{-z})^2}{1-q^{1-z}},
   \qquad P_{\mathfrak p}(0)=1,\quad P_{\mathfrak p}(1)=q-2,\quad
   P_{\mathfrak p}(k)=q^{k-2}(q-1)^2\ (k\ge2),
   $$
   and the naive product over places is
   $$
   \prod_{\mathfrak p}F_{\mathfrak p}(z)
    =\frac{\zeta_K(z-1)}{\zeta_K(z)^2}.
   \tag{0.2}
   $$
   For $K=\mathbb Q$ this equals $D_{\mathbb Q}(z)$ (the theorem of
   `smxvenfuf/m3`), but for every $K\ne\mathbb Q$ it does **not**.

3. **Sharp global obstruction** (Theorem 4.1).  For every number field
   $K\ne\mathbb Q$,
   $$
   D_K(z)\ne\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
   \tag{0.3}
   $$
   as meromorphic functions (indeed already the Dirichlet coefficients
   differ).  Hence the canonical product of placewise local conductor
   factors (3.1) cannot reproduce the global KK spectral zeta over
   $K\ne\mathbb Q$.  For every quadratic field $K\ne\mathbb Q$ (and for
   the explicit cyclotomic fields below) $P_K$ is not even multiplicative,
   which rules out *any* Euler product over prime ideals.  The obstruction
   comes from the global unit lattice and class group, which are invisible
   to the local conductor filtrations.

4. **Exact renormalized product identity in unit rank $0$** (Theorem 4.3).
   If $K=\mathbb Q$ or $K$ is imaginary quadratic, put
   $w_K=|\mathcal O_K^\times|$, $c_K=h_K2^{r_1}/w_K$ (so $c_{\mathbb Q}=1$),
   and let
   $$
   E_K:=\{\mathfrak f:\ U_{\mathfrak f,+}\ne\{1\}\},\qquad
   U_{\mathfrak f,+}:=\{u\in\mathcal O_K^\times:\ u\equiv1\pmod{\mathfrak f},\
     \sigma(u)>0\ \forall\ \text{real }\sigma\},
   $$
   which is a finite set of integral ideals, and
   $\delta_K(\mathfrak f):=A_K(\mathfrak f)-c_K\Phi_K(\mathfrak f)$.
   Then, first for $\Re z>2$ and then by meromorphic continuation on
   $\mathbb C$,
   $$
   D_K(z)=c_K\,\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
          +\frac{\delta_K(z)}{\zeta_K(z)},
   \qquad
   \delta_K(z):=\sum_{\mathfrak f\in E_K}
                 \delta_K(\mathfrak f)\,N\mathfrak f^{-z}.
   \tag{0.4}
   $$
   The defect $\delta_K(z)$ is a finite Dirichlet polynomial, so (0.4)
   is a canonical renormalized product identity.  With
   $\kappa_K:=\operatorname*{Res}_{s=1}\zeta_K(s)
    =\frac{2^{r_1}(2\pi)^{r_2}h_KR_K}{w_K\sqrt{|D_K|}}$,
   it yields a simple pole of $D_K$ at $z=2$ with residue
   $c_K\kappa_K/\zeta_K(2)^2$, hence
   $$
   \operatorname*{Res}_{s=1}Z_{K,R}^{\mathrm{tor}}(s)
     =\frac{R^2c_K\kappa_K}{2\zeta_K(2)^2},
   \tag{0.5}
   $$
   and for $K=\mathbb Q$ (where $E_{\mathbb Q}=\varnothing$) it is exactly
   the formula $Z_{\mathbb Q,R}(s)=R^{2s}(\zeta(2s-1)/\zeta(2s)^2-1)$ of
   `smxvenfuf/m3`.

5. **Nonmultiplicativity for all quadratic fields $K\ne\mathbb Q$**
   (Theorems 4.5 and 4.4).  For every imaginary quadratic field and every
   real quadratic field, the function $P_K$ is not multiplicative under
   multiplication of coprime ideals in the sense that
   $P_K(\mathfrak f\mathfrak g)\ne P_K(\mathfrak f)P_K(\mathfrak g)$ for
   explicit coprime ideals.  For real quadratic fields this failure occurs
   at infinitely many pairs of split primes, so it is not a finite-prime
   phenomenon and no modification of finitely many local factors can repair
   the naive Euler product.  For imaginary quadratic fields the exact
   global formula (0.4) still has a finite defect supported on $E_K$.  For
   cyclotomic fields $\mathbb Q(\zeta_5),\mathbb Q(\zeta_8),
   \mathbb Q(\zeta_{12})$ explicit witnesses are listed in §5.

6. **Tate--Hecke local-global factorization** (Theorem 6.1 and Corollary
   6.2).  For a fixed unitary Hecke character $\chi$ and a test function
   $f_\chi=\prod_v f_{\chi,v}$ adapted to its conductor, the Tate integral
   factorizes exactly as
   $$
   \int_{\mathbb A_K^\times} f_\chi(x)\chi(x)|x|_{\mathbb A_K}^s\,d^\times x
     =\prod_v Z_v(s,\chi_v)
     =\Bigl(\prod_{v\mid\infty}\Gamma_v(s,\chi_v)\Bigr)L_K(s,\chi)
   \qquad(\Re s>1),
   $$
   with explicit local factors: $Z_v=L_v(s,\chi_v)$ at unramified finite
   $v$, $Z_v=1$ at ramified finite $v$ for the adapted indicator of
   $1+\mathfrak p_v^{a_v}$, and Gaussian gamma factors at real and complex
   places.  For $\chi=1$ this gives
   $Z_K(f_1,1,s)=\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}
   \zeta_K(s)$.
   Thus **weighted** Hecke integrals have a canonical Euler product over
   places, whereas the **unweighted** KK spectral zeta over all characters
   does not: summing local characters by conductor imposes the global
   condition $\prod_v\chi_v(k)=1$ for all $k\in K^\times$, which produces
   the unit index in (2.2) and destroys multiplicativity.  This is the
   precise sense in which the KK local-global identity is obstructed.

The script index is at the end.  The main computational checks are:
`work/verify_identity.py` (exact coefficient verification of (0.4) for six
imaginary quadratic fields up to norm $120$), `work/certify_constants.py`
(250-bit residues/functional equations), `work/witness.out`
(nonmultiplicativity witnesses), `work/ray_crosscheck.gp` and
`work/ray_crosscheck.out` (independent PARI/GP ray-class cross-checks).

---

## 1. The multiplicative adelic KK object over a number field

Let $n=[K:\mathbb Q]=r_1+2r_2$.  We use normalized absolute values:
at a real place $|x|_v=|x|$; at a complex place $|z|_v=|z|^2$; at a finite
place $v=\mathfrak p$ with uniformizer $\varpi_{\mathfrak p}$,
$|\varpi_{\mathfrak p}|_{\mathfrak p}=N\mathfrak p^{-1}$.  The product
formula says $|k|_{\mathbb A_K}:=\prod_v|k|_v=1$ for $k\in K^\times$.

### Lemma 1.1 (compactness and torsion dual)

(a) $C_K^1=\mathbb A_K^1/K^\times$ is compact and abelian.

(b) The torsion subgroup $X_K^{\mathrm{tors}}$ of the Pontryagin dual
$\widehat{C_K^1}$ is canonically isomorphic to the group of finite-order
unitary Hecke characters $K^\times\backslash\mathbb A_K^\times\to\mathbb U(1)$.

(c) The identity component of $C_K^1$ is a real torus of dimension $n-1$:
$$
(C_K^1)^0\cong
 \bigl(\mathbb R^{r_1+r_2-1}/\ell(\mathcal O_{K,+}^\times)\bigr)
 \times \mathbb T^{r_2}
 \cong \mathbb T^{\,n-1},
\tag{1.1}
$$
where $\ell(u)=(\log|\sigma_1(u)|,\dots,\log|\sigma_{r_1}(u)|,
2\log|\tau_1(u)|,\dots,2\log|\tau_{r_2}(u)|)$ projected to
$\sum_j \log|x_j|=0$, and $\mathcal O_{K,+}^\times$ is the totally positive
unit group.  In particular $\widehat{C_K^1}$ has free part of rank $n-1$
and torsion part $X_K^{\mathrm{tors}}$.

*Proof.* (a) is the standard compactness of the norm-one idele class group
(Chevalley's theorem; equivalently class number finiteness and Dirichlet's
unit theorem).  For (b), every finite-order character of $C_K^1$ is a
character of $\mathbb A_K^1$ trivial on $K^\times$; by Pontryagin extension
it extends to a unitary Hecke character $\widetilde\chi$ on
$\mathbb A_K^\times$ trivial on $K^\times$.  The group
$C_K/C_K^1\cong\mathbb R_{>0}$ has characters $|\cdot|^{it}$; multiplying
by one of these makes the extension restrict trivially to the positive
archimedean directions, hence finite-order.  Uniqueness follows because a
finite-order character trivial on $C_K^1$ would factor through
$\mathbb R_{>0}$ and be both finite-order and continuous, hence trivial.
Conversely restriction of a finite-order Hecke character gives a finite-order
character of $C_K^1$, injectively.

For (c), quotient first by the compact open subgroup
$U_f=\prod_{v\nmid\infty}\mathcal O_{K,v}^\times$ of the finite ideles.
Using the ideal group $I_K$ and the class group, the quotient
$C_K/\operatorname{im}(U_f)\cong
 (K_\infty^\times\times I_K)/K^\times$ is an extension of the finite
class group $\mathrm{Cl}_K$ by $K_\infty^\times/\mathcal O_K^\times$
(indeed the kernel of the map to $\mathrm{Cl}_K$ is obtained by adjusting
a principal ideal generator by a unit).  Hence its identity component is
the identity component of $K_\infty^\times/\mathcal O_K^\times$.
Now
$$
K_\infty^{\times,0}\cong
 \mathbb R_{>0}^{\,r_1+r_2}\times(\mathbb S^1)^{r_2},
$$
and the image of $\mathcal O_{K,+}^\times$ under the logarithmic modulus
map is a full lattice of rank $r_1+r_2-1$ in the hyperplane
$\sum_{v\mid\infty}\log|x_v|=0$ (Dirichlet's unit theorem; roots of
unity give only a finite subgroup in the phase torus).  Therefore
$$
(K_\infty^\times/\mathcal O_K^\times)^0
 \cong \mathbb R_{>0}\times
 \bigl(\mathbb R^{r_1+r_2-1}/\ell(\mathcal O_{K,+}^\times)\bigr)
 \times(\mathbb S^1)^{r_2}
 \cong \mathbb R_{>0}\times\mathbb T^{\,n-1}.
$$
The norm map $|\cdot|_{\mathbb A_K}$ on this group is the projection to the
$\mathbb R_{>0}$ factor (with kernel the torus), so taking the kernel
$C_K^1$ gives $(C_K^1)^0\cong\mathbb T^{\,n-1}$, proving (1.1).  $\square$

**Remark 1.2 (two sectors).**  For $K=\mathbb Q$ one has $n-1=0$ and
$C_{\mathbb Q}^1$ is totally disconnected, so its dual is torsion; this is
why the one-dimensional conductor formula of `smxvenfuf/m3` is complete.
For $K\ne\mathbb Q$ the dual has both the free part
$\mathbb Z^{\,n-1}$ (archimedean/unit-lattice modes) and the torsion part
$X_K^{\mathrm{tors}}$ (finite-order Hecke characters of all conductors).
The present report studies the canonical torsion spectral zeta (0.1); the
archimedean/free sector is only touched in §6 via its local Tate factors.
This definition is intrinsic: torsion characters are exactly those with
finite order in $\widehat{C_K^1}$.

### 1.1 Conductor and exact character counts

For a finite-order Hecke character $\chi$, there are local characters
$\chi_v$ of $K_v^\times$, almost all trivial on $\mathcal O_{K,v}^\times$.
At a finite place $\mathfrak p$ the local conductor is
$\mathfrak p^{a_{\mathfrak p}(\chi)}$ with $a_{\mathfrak p}(\chi)\ge0$
least such that $\chi_{\mathfrak p}$ is trivial on
$1+\mathfrak p^{a_{\mathfrak p}(\chi)}$; at a real place $\chi_v$ is either
$1$ or $\operatorname{sgn}$; at a complex place $\chi_v$ is trivial because
$\mathbb C^\times$ is connected.  The finite conductor ideal is
$$
\mathfrak f_\chi=\prod_{\mathfrak p}\mathfrak p^{a_{\mathfrak p}(\chi)}.
$$
The condition that $\chi$ is a character of $K^\times\backslash
\mathbb A_K^\times$ is $\chi(k)=\prod_{v\mid\infty}\chi_v(k)\prod_{\mathfrak p}
\chi_{\mathfrak p}(k)=1$ for every $k\in K^\times$.

For an integral ideal $\mathfrak f$ define
$$
A_K(\mathfrak f):=\#\{\chi\text{ finite-order Hecke characters}:
                     \mathfrak f_\chi\mid\mathfrak f\},
\qquad
P_K(\mathfrak f):=\#\{\chi:\mathfrak f_\chi=\mathfrak f\}.
\tag{1.2}
$$
Then $A_K(\mathfrak f)=\sum_{\mathfrak d\mid\mathfrak f}P_K(\mathfrak d)$,
so by ideal Möbius inversion
$$
P_K(\mathfrak f)=\sum_{\mathfrak d\mid\mathfrak f}
  \mu_K(\mathfrak f/\mathfrak d)\,A_K(\mathfrak d),
\tag{1.3}
$$
where $\mu_K$ is the ideal-theoretic Möbius function.

---

## 2. Ray-class formula for the conductor counts

Let
$$
U_{\mathfrak f}:=\{u\in\mathcal O_K^\times:\ u\equiv1\pmod{\mathfrak f}\},
\qquad
U_{\mathfrak f,+}:=\{u\in U_{\mathfrak f}:\
  \sigma(u)>0\ \text{for every real embedding }\sigma\}.
\tag{2.1}
$$
Put
$$
\Phi_K(\mathfrak f):=|(\mathcal O_K/\mathfrak f)^\times|
 =N\mathfrak f\prod_{\mathfrak p\mid\mathfrak f}
   \left(1-\frac1{N\mathfrak p}\right),
\qquad \Phi_K(\mathcal O_K)=1.
\tag{2.2}
$$

### Theorem 2.2 (exact character counts)

For every integral ideal $\mathfrak f\neq0$ of $K$,
$$
A_K(\mathfrak f)
 =\frac{h_K\,2^{r_1}\,\Phi_K(\mathfrak f)}
        {[\mathcal O_K^\times:U_{\mathfrak f,+}]}.
\tag{2.3}
$$
In particular
$$
P_K(\mathcal O_K)=A_K(\mathcal O_K)
 =\frac{h_K\,2^{r_1}}{[\mathcal O_K^\times:
   \mathcal O_{K,+}^\times]},
\tag{2.4}
$$
and for every prime ideal $\mathfrak p$
$$
P_K(\mathfrak p)
 =A_K(\mathcal O_K)\left(\frac{N\mathfrak p-1}{d_{\mathfrak p}}-1\right),
\qquad
d_{\mathfrak p}:=[\mathcal O_{K,+}^\times:
                  U_{\mathfrak p,+}]
\tag{2.5}
$$
(note $d_{\mathfrak p}=\operatorname{ord}_{(\mathcal O_K/\mathfrak p)^\times}
(\varepsilon)$ is the order of the image of a generator when the totally
positive unit group has rank $1$).

*Proof.*  Let
$$
U_f(\mathfrak f):=\prod_{\mathfrak p\mid\mathfrak f}
 (1+\mathfrak p^{e_{\mathfrak p}})\prod_{\mathfrak p\nmid\mathfrak f}
 \mathcal O_{K,\mathfrak p}^\times,\qquad
K_\infty^{0}:=\prod_{v\mid\mathbb R}\mathbb R_{>0}\times
              \prod_{v\mid\mathbb C}\mathbb C^\times.
$$
A finite-order character with conductor dividing $\mathfrak f$ is exactly a
character of the finite quotient
$$
G_{\mathfrak f}:=
 \mathbb A_K^\times\big/\bigl(K^\times U_f(\mathfrak f)K_\infty^0\bigr).
$$
Indeed, at finite places triviality on $1+\mathfrak p^{e_{\mathfrak p}}$
and on units at $\mathfrak p\nmid\mathfrak f$ is the conductor condition;
at complex places continuity forces triviality on connected
$\mathbb C^\times$, and at real places allowed characters are trivial on
$\mathbb R_{>0}$, i.e. trivial on the identity component, leaving the sign
character.  Hence $A_K(\mathfrak f)=|G_{\mathfrak f}|$.

We compute $|G_{\mathfrak f}|$ by the standard ray-class exact sequence
(with modulus $\mathfrak f$ and all real places included).  Reduction modulo
$\mathfrak f$ and signs at the real places give a map
$$
(\mathcal O_K/\mathfrak f)^\times\times\{\pm1\}^{r_1}
 \longrightarrow G_{\mathfrak f}\longrightarrow \mathrm{Cl}_K\longrightarrow1,
\tag{2.6}
$$
where the left map sends $(a,\epsilon)\in
(\mathcal O_K/\mathfrak f)^\times$ (lifted to an idele with finite
components units and archimedean component $1$) and signs; its image is
the kernel of the class group map.  The kernel of the left map consists of
classes of global units $u\in\mathcal O_K^\times$ with
$u\equiv1\pmod{\mathfrak f}$ and positive at all real places, i.e. exactly
$U_{\mathfrak f,+}$ (the class of $u$ in the quotient is trivial precisely
when it is in $K^\times$ itself, and the lift of $u$ differs from $1$ by
the diagonal unit).  Thus the image has order
$\Phi_K(\mathfrak f)2^{r_1}/[\mathcal O_K^\times:U_{\mathfrak f,+}]$,
and exactness gives (2.3).  Formula (2.4) is $\mathfrak f=\mathcal O_K$
(where $\Phi_K(\mathcal O_K)=1$ and
$U_{\mathcal O_K,+}=\mathcal O_{K,+}^\times$).  For
$\mathfrak f=\mathfrak p$, formula (1.3) gives
$P_K(\mathfrak p)=A_K(\mathfrak p)-A_K(\mathcal O_K)$; since
$[\mathcal O_K^\times:U_{\mathfrak p,+}]
 =[\mathcal O_K^\times:\mathcal O_{K,+}^\times]\,
  [\mathcal O_{K,+}^\times:U_{\mathfrak p,+}]$, substitution in (2.3)
gives (2.5).  $\square$

### Corollary 2.3 (conductor Dirichlet series)

For $\Re z>2$,
$$
D_K(z):=\sum_{\mathfrak f}P_K(\mathfrak f)N\mathfrak f^{-z}
 =\frac{1}{\zeta_K(z)}\sum_{\mathfrak f}A_K(\mathfrak f)N\mathfrak f^{-z}.
\tag{2.7}
$$
The series converges absolutely for $\Re z>2$.

*Proof.*  Equation (1.3) and multiplicativity of ideal norms give
$D_K(z)=\bigl(\sum_{\mathfrak g}\mu_K(\mathfrak g)N\mathfrak g^{-z}\bigr)
 \bigl(\sum_{\mathfrak f}A_K(\mathfrak f)N\mathfrak f^{-z}\bigr)
 =\zeta_K(z)^{-1}\sum_{\mathfrak f}A_K(\mathfrak f)N\mathfrak f^{-z}$,
since $\sum_{\mathfrak g}\mu_K(\mathfrak g)N\mathfrak g^{-z}
=\prod_{\mathfrak p}(1-N\mathfrak p^{-z})=\zeta_K(z)^{-1}$.
The bound $A_K(\mathfrak f)\le h_K2^{r_1}\Phi_K(\mathfrak f)
\le h_K2^{r_1}N\mathfrak f$ from (2.3) gives absolute convergence of the
$A_K$-series for $\Re z>2$, and $|\mu_K|\le1$ gives the same for
$D_K$.  $\square$

### Corollary 2.4 (values at conductor $1$ and first prime coefficients)

For $K=\mathbb Q$ one has $r_1=1$, $h=1$, $w=2$,
$[\mathcal O^\times:\mathcal O_+^\times]=2$, and (2.3) gives
$A_{\mathbb Q}(f)=\varphi(f)$, $P_{\mathbb Q}(f)=\sum_{d\mid f}
\mu(f/d)\varphi(d)$; this is the conductor count of `smxvenfuf/m3`.
For an imaginary quadratic field $r_1=0$ and
$P_K(\mathcal O_K)=h_K$.  For a real quadratic field $r_1=2$:
$P_K(\mathcal O_K)=4h_K/t_K$ with
$t_K=|\operatorname{sgn}(\mathcal O_K^\times)|\in\{2,4\}$.
Thus e.g. $P_{\mathbb Q(i)}(\mathcal O_K)=1$,
$P_{\mathbb Q(\sqrt{-5})}(\mathcal O_K)=2$,
$P_{\mathbb Q(\sqrt2)}(\mathcal O_K)=1$,
$P_{\mathbb Q(\sqrt3)}(\mathcal O_K)=2$,
$P_{\mathbb Q(\sqrt{26})}(\mathcal O_K)=2$ (computed and cross-checked
against PARI/GP in `work/ray_crosscheck.gp`).

---

## 3. Local conductor factors at finite places

### 3.1 Local character counts and their zeta

Fix a finite place $\mathfrak p$ with $q=N\mathfrak p$.  Consider
continuous characters of $\mathcal O_{K,\mathfrak p}^\times$ (finite order)
and define $\mathcal P_{\mathfrak p}(k)$ as the number of characters of
exact conductor exponent $k\ge0$, where $k=0$ means trivial on
$\mathcal O_{K,\mathfrak p}^\times$, and for $k\ge1$ the least $k$ with
triviality on $1+\mathfrak p^k$ is exactly $k$.

### Theorem 3.1 (local conductor zeta)

With $P_{\mathfrak p}(0)=1$, $P_{\mathfrak p}(1)=q-2$ and
$P_{\mathfrak p}(k)=q^{k-2}(q-1)^2$ for $k\ge2$,
$$
F_{\mathfrak p}(z):=\sum_{k\ge0}P_{\mathfrak p}(k)q^{-kz}
 =\frac{(1-q^{-z})^2}{1-q^{1-z}}.
\tag{3.1}
$$
Consequently, for $\Re z>2$,
$$
\prod_{\mathfrak p}F_{\mathfrak p}(z)
 =\frac{\zeta_K(z-1)}{\zeta_K(z)^2}.
\tag{3.2}
$$

*Proof.*  A character of exact conductor exponent $k$ factors through
$(\mathcal O_K/\mathfrak p^k)^\times$ and is nontrivial on
$1+\mathfrak p^{k-1}$; the number of all characters of
$(\mathcal O_K/\mathfrak p^k)^\times$ is
$\varphi(q^k)=q^k-q^{k-1}$ for $k\ge1$, and $\varphi(1)=1$.  Hence
$P_{\mathfrak p}(1)=\varphi(q)-1=q-2$, and for $k\ge2$
$$
P_{\mathfrak p}(k)=\varphi(q^k)-\varphi(q^{k-1})
 =(q^k-q^{k-1})-(q^{k-1}-q^{k-2})
 =q^{k-2}(q-1)^2.
$$
Putting $X=q^{-z}$, the sum is
$$
1+(q-2)X+\frac{(q-1)^2X^2}{1-qX}
 =\frac{(1-X)^2}{1-qX},
$$
which gives (3.1).  Taking the product over all prime ideals and using the
Euler products for $\zeta_K(z-1)$ and $\zeta_K(z)$ gives (3.2).  $\square$

**Comparison with the p-adic KK spectral zeta.**  The local factor
$F_{\mathfrak p}(z)$ is rational in $q^{-z}$ and has poles where
$1-q^{1-z}=0$, i.e. $z=1+2\pi i k/\log q$, and double zeros at
$z=2\pi i k/\log q$.  This is not the Vladimirov/Kaluza--Klein local
spectral zeta of a compact $p$-adic circle
$\zeta_{\alpha,L}(s)=(p-1)|L|_p^{\alpha s}/(p^{\alpha s}-p)$ of
`smxvenfuf/m2` and `smxvenfuf/m4`: the latter has a single pole line
$\Re s=1/\alpha$ with vertical period $2\pi/(\alpha\log p)$, and arises
from the spectrum of a pseudodifferential operator on $\mathbb Q_p$,
whereas $F_{\mathfrak p}$ arises from the conductor filtration of local
multiplicative characters of $\mathcal O_{K,\mathfrak p}^\times$.  Both are
local objects but they encode different data; in particular neither can be
obtained from the other by a change of variable.

---

## 4. The local-global obstruction and its renormalization

### Theorem 4.1 (global obstruction for every $K\ne\mathbb Q$)

For every number field $K\ne\mathbb Q$, the global Dirichlet series
$D_K(z)=\sum_{\mathfrak f}P_K(\mathfrak f)N\mathfrak f^{-z}$ is not equal
to the naive Euler product
$$
D_K^{\mathrm{naive}}(z):=\prod_{\mathfrak p}F_{\mathfrak p}(z)
 =\frac{\zeta_K(z-1)}{\zeta_K(z)^2}.
\tag{4.1}
$$
More precisely, either $P_K(\mathcal O_K)\ne1$, or there are infinitely many
prime ideals $\mathfrak p$ with
$P_K(\mathfrak p)\ne N\mathfrak p-2$, the coefficient of
$D_K^{\mathrm{naive}}$ at $\mathfrak p$.  Thus the equality
$D_K=D_K^{\mathrm{naive}}$ holds if and only if $K=\mathbb Q$.

*Proof.*  Let $A_1:=A_K(\mathcal O_K)=P_K(\mathcal O_K)
=h_K2^{r_1}/[\mathcal O_K^\times:\mathcal O_{K,+}^\times]$.
The coefficient of $D_K^{\mathrm{naive}}$ at the unit ideal is $1$.
If $A_1\ne1$, the coefficients at $\mathcal O_K$ already differ.
Assume therefore $A_1=1$; then $h_K=1$ and every sign pattern at the real
places is realized by a unit.

**Case 1: unit rank $0$.**  Then $K=\mathbb Q$ or $K$ is imaginary
quadratic.  For $K=\mathbb Q$, equality is exactly the computation of
`smxvenfuf/m3`: $D_{\mathbb Q}(z)=\zeta(z-1)/\zeta(z)^2$.  For imaginary
quadratic $K\ne\mathbb Q$, Theorem 4.3 below gives
$D_K=c_K\zeta_K(z-1)/\zeta_K(z)^2+\delta_K(z)/\zeta_K(z)$ with
$c_K=h_K/w_K$ and $E_K\ni\mathcal O_K$.  If $D_K=D_K^{\mathrm{naive}}$,
comparing residues at the simple pole $z=2$ gives $c_K=1$, hence
$w_K=h_K$; then
$\delta_K(\mathcal O_K)=A_K(\mathcal O_K)-c_K\Phi_K(\mathcal O_K)
=h_K-1=w_K-1>0$, so $\delta_K(z)$ is a nonzero finite Dirichlet
polynomial and $D_K-D_K^{\mathrm{naive}}=\delta_K(z)/\zeta_K(z)\ne0$,
a contradiction.  Thus (4.1) fails for $K\ne\mathbb Q$.

**Case 2: unit rank $>0$.**  Choose $u\in\mathcal O_{K,+}^\times$ with
$u\ne1$ (which exists because the totally positive unit group is infinite
of positive rank).  For a prime ideal $\mathfrak p$, put
$d_{\mathfrak p}=[\mathcal O_{K,+}^\times:U_{\mathfrak p,+}]$.
By (2.5) and $A_1=1$,
$$
P_K(\mathfrak p)=\frac{N\mathfrak p-1}{d_{\mathfrak p}}-1.
\tag{4.2}
$$
If $d_{\mathfrak p}=1$, then every totally positive unit is
$\equiv1\pmod{\mathfrak p}$, in particular $u\equiv1\pmod{\mathfrak p}$,
so $\mathfrak p$ divides the nonzero principal ideal $(u-1)$.  There are
only finitely many such prime ideals.  For all other $\mathfrak p$,
$d_{\mathfrak p}>1$, and therefore
$P_K(\mathfrak p)<N\mathfrak p-2$, which is the coefficient of
$D_K^{\mathrm{naive}}$ at $\mathfrak p$ by (3.2) and the local factor
(3.1).  Hence the Dirichlet series differ at infinitely many prime
coefficients.  $\square$

*Remark 4.2.*  The proof isolates the two global obstructions: the factor
$A_1=h_K2^{r_1}/[\mathcal O_K^\times:\mathcal O_{K,+}^\times]$ contains
the class number $h_K$ and the sign index of units, and the prime
coefficient contains the reduction order $d_{\mathfrak p}$ of global units.
Neither is visible to the local conductor factors $F_{\mathfrak p}$.  For
$K=\mathbb Q$ one has $A_1=1$ and $d_p=1$ for every $p$ because
$\mathcal O_{\mathbb Q,+}^\times=\{1\}$, so the obstruction disappears;
this explains why the one-dimensional formula is exceptional.

### Theorem 4.3 (exact renormalized identity in unit rank $0$)

Assume $K=\mathbb Q$ or $K$ is an imaginary quadratic field.  Let
$w_K=|\mathcal O_K^\times|$, $c_K:=h_K2^{r_1}/w_K$ (so $c_{\mathbb Q}=1$),
$U_{\mathfrak f,+}:=\{u\in\mathcal O_K^\times:\ u\equiv1\pmod{\mathfrak f},\
 \sigma(u)>0\ \forall\ \text{real }\sigma\}$,
$$
E_K:=\{\mathfrak f\text{ integral ideal}:\ U_{\mathfrak f,+}\ne\{1\}\},
\tag{4.3}
$$
and
$$
\delta_K(\mathfrak f):=A_K(\mathfrak f)-c_K\Phi_K(\mathfrak f),
\qquad
\delta_K(z):=\sum_{\mathfrak f\in E_K}\delta_K(\mathfrak f)N\mathfrak f^{-z}.
\tag{4.4}
$$
Then $E_K$ is finite and, as meromorphic functions on $\mathbb C$,
$$
D_K(z)=c_K\,\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
       +\frac{\delta_K(z)}{\zeta_K(z)}.
\tag{4.5}
$$
In particular $D_K$ has a simple pole at $z=2$ with residue
$c_K\kappa_K/\zeta_K(2)^2$, and $Z_{K,R}^{\mathrm{tor}}(s)$ has a simple
pole at $s=1$ with residue $R^2c_K\kappa_K/(2\zeta_K(2)^2)$, where
$\kappa_K=\operatorname*{Res}_{s=1}\zeta_K(s)$.  By the class number
formula, $c_K=\kappa_K\sqrt{|D_K|}/((2\pi)^{r_2}R_K)$ with the convention
$R_K=1$ in unit rank $0$, so (4.5) is an exact expression in terms of
$\zeta_K$, its residue and its values at $z-1$ and $z$.

*Proof.*  For $K=\mathbb Q$, $w_{\mathbb Q}=2$, $r_1=1$, $h=1$,
$c_{\mathbb Q}=1$, and for every $f$ we have
$U_{f,+}=\{1\}$ (because $-1$ is not positive), so
$A_{\mathbb Q}(f)=\Phi_{\mathbb Q}(f)=\varphi(f)$; hence $E_{\mathbb Q}
=\varnothing$ and $\delta_{\mathbb Q}=0$, and (4.5) reduces to
$D_{\mathbb Q}(z)=\zeta(z-1)/\zeta(z)^2$.

Now let $K$ be imaginary quadratic.  Here $r_1=0$, no positivity condition
occurs, $U_{\mathfrak f,+}=U_{\mathfrak f}:=\{u\in\mathcal O_K^\times:u\equiv1\pmod{\mathfrak f}\}$, and (2.3) reads
$A_K(\mathfrak f)=h_K\Phi_K(\mathfrak f)/
[\mathcal O_K^\times:U_{\mathfrak f}]$.  If $\mathfrak f\notin E_K$ then
$U_{\mathfrak f}=\{1\}$, so
$A_K(\mathfrak f)=h_K\Phi_K(\mathfrak f)/w_K=c_K\Phi_K(\mathfrak f)$.
The set $E_K$ is finite: for $u\in\mathcal O_K^\times\setminus\{1\}$,
$u\equiv1\pmod{\mathfrak f}$ means $\mathfrak f\mid(u-1)$; there are
finitely many units $u$ and each nonzero ideal $(u-1)$ has finitely many
ideal divisors.  Therefore
$$
\sum_{\mathfrak f}A_K(\mathfrak f)N\mathfrak f^{-z}
 =c_K\sum_{\mathfrak f}\Phi_K(\mathfrak f)N\mathfrak f^{-z}
  +\sum_{\mathfrak f\in E_K}\delta_K(\mathfrak f)N\mathfrak f^{-z}.
$$
For every integral ideal $\mathfrak f$,
$$
\sum_{\mathfrak f}\Phi_K(\mathfrak f)N\mathfrak f^{-z}
 =\frac{\zeta_K(z-1)}{\zeta_K(z)}\qquad(\Re z>2),
\tag{4.6}
$$
because at a prime ideal of norm $q$,
$$
1+\sum_{k\ge1}\Phi_K(\mathfrak p^k)X^k
 =1+(1-q^{-1})\sum_{k\ge1}q^kX^k
 =\frac{1-X}{1-qX}
 =\frac{1-q^{-z}}{1-q^{1-z}},
\qquad X=q^{-z},
$$
and taking the product over $\mathfrak p$ gives (4.6).  Dividing the
previous identity by $\zeta_K(z)$ using Corollary 2.3 yields (4.5) for
$\Re z>2$.  Both sides are meromorphic on $\mathbb C$ (the first term is a
quotient of meromorphic zeta functions, the second is a finite Dirichlet
polynomial over $\zeta_K$), so (4.5) extends meromorphically.  At $z=2$,
$\zeta_K(z-1)$ has a simple pole with residue
$\kappa_K=\operatorname*{Res}_{w=1}\zeta_K(w)\ne0$,
$\zeta_K(2)\ne0$ finite, and $\delta_K(z)/\zeta_K(z)$ is holomorphic at
$z=2$ because $\zeta_K(2)\ne0$ and the pole of $\zeta_K$ is at $1$; hence
$\operatorname{Res}_{z=2}D_K=c_K\kappa_K/\zeta_K(2)^2$.  For
$Z_{K,R}^{\mathrm{tor}}(s)=R^{2s}(D_K(2s)-1)$, the simple pole at
$s=1$ has residue $R^2\cdot\frac12\operatorname{Res}_{z=2}D_K
=R^2c_K\kappa_K/(2\zeta_K(2)^2)$.  $\square$

### Theorem 4.4 (nonmultiplicativity of $P_K$ for imaginary quadratic fields)

Let $K$ be imaginary quadratic with class number $h$ and
$w=|\mathcal O_K^\times|\ge2$.  Let $\mathfrak p,\mathfrak q$ be distinct
prime ideals not dividing $\prod_{u\in\mathcal O_K^\times\setminus\{1\}}(u-1)$.
Put $X_{\mathfrak p}=\Phi_K(\mathfrak p)/w=(N\mathfrak p-1)/w\in\mathbb Z_{>0}$
and similarly $X_{\mathfrak q}$.  Then
$$
P_K(\mathfrak p\mathfrak q)-P_K(\mathfrak p)P_K(\mathfrak q)
 =h\Bigl((w-h)X_{\mathfrak p}X_{\mathfrak q}
      +(h-1)(X_{\mathfrak p}+X_{\mathfrak q}-1)\Bigr).
\tag{4.7}
$$
For a suitable choice of distinct $\mathfrak p,\mathfrak q$ the right side
is nonzero; in fact if $h\le w$ it is positive for all such pairs, and if
$h>w$ it is negative for all pairs with $X_{\mathfrak p},X_{\mathfrak q}$
sufficiently large.  Hence $P_K$ is not multiplicative.

*Proof.*  By the defining property of the excluded finite set, reduction
modulo $\mathfrak p$ and modulo $\mathfrak q$ is injective on
$\mathcal O_K^\times$, and modulo $\mathfrak p\mathfrak q$ has kernel
$\{1\}$.  Thus $A_K(\mathfrak p)=h\Phi_K(\mathfrak p)/w=hX_{\mathfrak p}$,
and similarly for $\mathfrak q$,
while $A_K(\mathfrak p\mathfrak q)=h\Phi_K(\mathfrak p)\Phi_K(\mathfrak q)/w
=h\,w\,X_{\mathfrak p}X_{\mathfrak q}$.  Using (1.3) for squarefree
$\mathfrak p\mathfrak q$,
$$
P_K(\mathfrak p\mathfrak q)
 =A_K(\mathfrak p\mathfrak q)-A_K(\mathfrak p)-A_K(\mathfrak q)+h,
$$
and $P_K(\mathfrak p)=h(X_{\mathfrak p}-1)$,
$P_K(\mathfrak q)=h(X_{\mathfrak q}-1)$.  Subtracting the product gives
(4.7) after simplification.  There are infinitely many prime ideals
outside the finite excluded set, with $N\mathfrak p\to\infty$, hence
$X_{\mathfrak p}\to\infty$ and $X_{\mathfrak q}\to\infty$ (for instance
take split primes $\mathfrak p,\mathfrak q$ above rational primes, or
inert prime ideals with norm $p^2$).  For $h=1$ the expression is
$(w-1)X_{\mathfrak p}X_{\mathfrak q}>0$; for $h\ge2$ and $h\le w$ both
terms are nonnegative and the second is positive; for $h>w$ the quadratic
term dominates negatively as $X_{\mathfrak p},X_{\mathfrak q}\to\infty$.
$\square$

### Theorem 4.5 (nonmultiplicativity for every real quadratic field)

Let $K$ be real quadratic, with class number $h$, and let
$t=[\mathcal O_K^\times:\mathcal O_{K,+}^\times]
=|\operatorname{sgn}(\mathcal O_K^\times)|\in\{2,4\}$, so
$A_1:=A_K(\mathcal O_K)=4h/t$.  Let $\varepsilon$ be a generator of
$\mathcal O_{K,+}^\times$.  For a prime ideal $\mathfrak p$ put
$d_{\mathfrak p}=\operatorname{ord}_{(\mathcal O_K/\mathfrak p)^\times}
(\bar\varepsilon)$; then
$$
P_K(\mathfrak p)=A_1\left(\frac{N\mathfrak p-1}{d_{\mathfrak p}}-1\right).
\tag{4.8}
$$
If $p$ is a rational prime splitting in $K$ with prime ideals
$\mathfrak p,\mathfrak p'$, then $d_{\mathfrak p}=d_{\mathfrak p'}=:d$,
and with $X=(p-1)/d\in\mathbb Z_{\ge1}$,
$$
P_K(\mathfrak p\mathfrak p')-P_K(\mathfrak p)P_K(\mathfrak p')
 =A_1\Bigl((d-A_1)X^2+2(A_1-1)X-(A_1-1)\Bigr).
\tag{4.9}
$$
For all sufficiently large split primes $p$, $d\ge A_1$ and the right side
is strictly positive; hence $P_K$ is not multiplicative, even after
deleting any prescribed finite set of ideals.

*Proof.*  Since $r_1=2$ and $\mathcal O_{K,+}^\times=\langle\varepsilon\rangle$
has rank $1$, $U_{\mathfrak p,+}=\langle\varepsilon^d\rangle$ where
$d=d_{\mathfrak p}$ is the order of $\bar\varepsilon$ modulo
$\mathfrak p$.  Hence (2.5) gives (4.8) with
$A_1=h2^{2}/t=4h/t$.
For a split split $p$, the two primes $\mathfrak p,\mathfrak p'$ are
conjugate under the nontrivial automorphism $\sigma$ of $K$; since
$\sigma(\varepsilon)=\varepsilon^{-1}$ (both are totally positive and have
norm $1$), their multiplicative orders agree.  Moreover
$U_{\mathfrak p\mathfrak p',+}=U_{\mathfrak p,+}\cap U_{\mathfrak p',+}$,
and the image of the cyclic group
$\mathcal O_{K,+}^\times=\langle\varepsilon\rangle$ in
$(\mathcal O_K/\mathfrak p\mathfrak p')^\times
 \cong(\mathcal O_K/\mathfrak p)^\times\times
       (\mathcal O_K/\mathfrak p')^\times$
is cyclic generated by $(\bar\varepsilon,\bar\varepsilon^{\sigma})$, of
order $d$.  Thus
$A_K(\mathfrak p\mathfrak p')
 =A_1 (p-1)^2/d=A_1(p-1)X$ (since $(p-1)/d=X$), and
$$
P_K(\mathfrak p\mathfrak p')
 =A_K(\mathfrak p\mathfrak p')-2A_K(\mathfrak p)+A_1
 =A_1\bigl(X(p-3)+1\bigr).
$$
Subtracting
$P_K(\mathfrak p)P_K(\mathfrak p')
 =A_1^2(X-1)^2$ gives (4.9) after using $p-1=dX$.

It remains to justify that split primes $p$ with $d\ge A_1$ exist infinitely
often.  There are infinitely many split primes by the Chebotarev density
theorem applied to the quadratic extension $K/\mathbb Q$ (or Dirichlet's
theorem on primes represented by the norm form; this is a standard input
we use explicitly).  For each fixed integer $d\ge1$, the condition
$d_{\mathfrak p}=d$ implies $p\mid N_{K/\mathbb Q}(\varepsilon^d-1)$
because $\varepsilon^d\equiv1\pmod{\mathfrak p}$ and
$\varepsilon^d\not\equiv1\pmod{\mathfrak p}$ for $d$ minimal; the integer
$N(\varepsilon^d-1)\ne0$ for $\varepsilon^d\ne1$, so only finitely many
rational primes can have a given $d$ (in fact the order can only grow as
$p\to\infty$, since the finitely many primes dividing all $N(\varepsilon^d-1)$
for $d\le D$ are finite).  Hence $d\to\infty$ along split primes.

For $d\ge A_1$, write
$$
\frac{1}{A_1}\bigl(P_K(\mathfrak p\mathfrak p')
 -P_K(\mathfrak p)P_K(\mathfrak p')\bigr)
 =(d-A_1)X^2+(A_1-1)(2X-1).
$$
If $A_1=1$ this is $(d-1)X^2>0$ because $d>1$ for all but finitely many
$p$; if $A_1\ge2$ it is $\ge(A_1-1)(2X-1)>0$ because $X\ge1$.
Finally, for any finite set of ideals we may choose split $p$ large enough
so that $\mathfrak p\mathfrak p'$ avoids that set; hence the defect occurs
at arbitrarily large primes and no modification of finitely many local
factors of $D_K^{\mathrm{naive}}$ can restore the true coefficients.  $\square$

### Examples of exact renormalized identities (Theorem 4.3)

For imaginary quadratic $K$, $\zeta_K(s)=\zeta(s)L(s,\chi_{D_K})$ with
the quadratic Dirichlet character $\chi_{D_K}$.  Evaluating (4.5) gives
the following exact identities (verified coefficient-by-coefficient for all
integral ideals of norm $\le120$ in `work/verify_identity.py`, output
`work/verify_identity.out`; zero mismatches):

$$
\begin{aligned}
K=\mathbb Q(i),\quad &D_K(z)=\frac14\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
 +\frac{\frac34+\frac34\,2^{-z}+\frac12\,4^{-z}}{\zeta_K(z)},\\
K=\mathbb Q(\sqrt{-3}),\quad &D_K(z)=\frac16\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
 +\frac{\frac56+\frac23\,3^{-z}+\frac12\,4^{-z}}{\zeta_K(z)},\\
K=\mathbb Q(\sqrt{-2}),\quad &D_K(z)=\frac12\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
 +\frac{\frac12+\frac12\,2^{-z}+4^{-z}}{\zeta_K(z)},\\
K=\mathbb Q(\sqrt{-5}),\quad &D_K(z)=\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
 +\frac{1+2^{-z}+2\cdot4^{-z}}{\zeta_K(z)},\\
K=\mathbb Q(\sqrt{-7}),\quad &D_K(z)=\frac12\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
 +\frac{\frac12+2^{-z}+\frac12\,4^{-z}}{\zeta_K(z)},\\
K=\mathbb Q(\sqrt{-11}),\quad &D_K(z)=\frac12\frac{\zeta_K(z-1)}{\zeta_K(z)^2}
 +\frac{\frac12+\frac32\,4^{-z}}{\zeta_K(z)}.
\end{aligned}
\tag{4.10}
$$
In each line the denominator on the right is $\zeta_K(z)$; for
$\mathbb Q(\sqrt{-5})$, note $c_K=h/w=2/2=1$, but the defect
$\delta_K$ is nonzero (in particular $\delta_K(\mathcal O_K)=1$), so the
naive product still fails.

### Numerical residue table (unit rank $0$)

All values were computed at 250-bit precision with `work/certify_constants.py`
(output `work/certify_constants.out`).  For each field we list
$c_K=h_K2^{r_1}/w_K$, $\zeta_K(2)$, and
$\rho_K:=\operatorname{Res}_{s=1}Z_{K,1}^{\mathrm{tor}}(s)
 =c_K\kappa_K/(2\zeta_K(2)^2)$ with
$\kappa_K=\operatorname*{Res}_{s=1}\zeta_K(s)$ (i.e. $R=1$).

| $K$ | $c_K$ | $\zeta_K(2)$ | $\rho_K$ |
|---|---:|---:|---:|
| $\mathbb Q$ | $1$ | $1.6449340668482264364724151666460251892$ | $0.1847876805843180334047500988081364946$ |
| $\mathbb Q(i)$ | $\tfrac14$ | $1.5067030099229850308865650481820713960$ | $0.0432458644434325038782272298982978512$ |
| $\mathbb Q(\sqrt{-3})$ | $\tfrac16$ | $1.2851909554841494029175117986995746040$ | $0.0305036229086290347614033516279075898$ |
| $\mathbb Q(\sqrt{-2})$ | $\tfrac12$ | $1.751417510086865133639619512638790731$ | $0.0905243704530093046072384489554704195$ |
| $\mathbb Q(\sqrt{-5})$ | $1$ | $1.855556893747120634762713411651096614$ | $0.2040263804714046416587218474808618202$ |
| $\mathbb Q(\sqrt{-7})$ | $\tfrac12$ | $1.894841448968806528971348074053833149$ | $0.0826789797750341259321110804498344988$ |
| $\mathbb Q(\sqrt{-11})$ | $\tfrac12$ | $1.496131859477913378213491119038807949$ | $0.1057922360278531081158016405368619607$ |

For $\mathbb Q$, $\kappa_{\mathbb Q}=1$ and
$c\kappa/(2\zeta(2)^2)=18/\pi^4$, recovering the residue $18R^2/\pi^4$
of `smxvenfuf/m3`.  For $R\ne1$ multiply the last column
by $R^2$.

For real quadratic fields (unit rank $1$, where Theorem 4.3 does not
apply), the Dedekind zeta still satisfies
$\zeta_K(s)=\zeta(s)L(s,\chi_{D_K})$; in particular for
$K=\mathbb Q(\sqrt{26})$ (class number $2$, $\chi_{104}$) this is the
same quadratic Hecke $L$-function that appears in the partial-zeta
factorization $S_{10}=(\zeta(3)L(3,\chi_{104})+
L(3,\chi_8)L(3,\chi_{13}))/2$ of `smxvday9w/m1`, although that identity
concerns a principal-class partial zeta rather than the conductor-counting
series $D_K$.  The same script computes
$\zeta_K(2)$ and checks the Dedekind functional equation:
$\zeta_{\mathbb Q(\sqrt2)}(2)=1.4349714337366843693113228954425118705$,
$\zeta_{\mathbb Q(\sqrt3)}(2)=1.5621990258332796845160673535794981916$,
$\zeta_{\mathbb Q(\sqrt5)}(2)=1.1616711956186385497585826363320589131$,
$\zeta_{\mathbb Q(\sqrt{13})}(2)=1.3854574848892912474288267577791732106$,
$\zeta_{\mathbb Q(\sqrt{26})}(2)=1.5307287228294945926712339584007083635$.
For these fields $P_K(\mathcal O_K)=4h/t$ equals respectively
$1,2,1,1,2$ (using $t=|\operatorname{sgn}(\mathcal O_K^\times)|$).
For all tested fields, the numeric class-number residue formula
$$
\operatorname*{Res}_{s=1}\zeta_K(s)
 =\frac{2^{r_1}(2\pi)^{r_2}h_KR_K}{w_K\sqrt{|D_K|}}
\tag{4.11}
$$
and the functional equation
$\Lambda_K(s)=|D_K|^{s/2}\Gamma_{\mathbb R}(s)^{r_1}
 \Gamma_{\mathbb C}(s)^{r_2}\zeta_K(s)=\Lambda_K(1-s)$
were confirmed to $<10^{-14}$ (residue, limited by the finite-difference
evaluation at $s=1+10^{-15}$) and $<10^{-73}$ (functional equation at
$s=0.3,0.7$) in the same output.  These are standard inputs used as
consistency checks of the local normalization.

---

## 5. Explicit nonmultiplicativity witnesses and PARI cross-checks

The following table is extracted from `work/witness.out` (Sage) and was
independently checked via ray-class groups in `work/ray_crosscheck.out`
(PARI/GP `bnrinit`).  In every line, $P_K(\mathfrak p\mathfrak q)$ is
computed by (1.3), using (2.3) for $A_K$.

| $K$ | coprime ideals | $N(\cdot)$ | $P_K$ values | $P_K(\mathfrak p\mathfrak q)$ | $P_K(\mathfrak p)P_K(\mathfrak q)$ |
|---|---|---:|---|---:|---:|
| $\mathbb Q(i)$ | $(3),(2+i)$ | $9,5$ | $1,0$ | $6$ | $0$ |
| $\mathbb Q(\sqrt2)$ | primes above $7$ | $7,7$ | $1,1$ | $9$ | $1$ |
| $\mathbb Q(\sqrt5)$ | primes above $11$ | $11,11$ | $1,1$ | $17$ | $1$ |
| $\mathbb Q(\sqrt{26})$ | primes above $11$ | $11,11$ | $2,2$ | $34$ | $4$ |
| $\mathbb Q(\zeta_5)$ | primes above $101$ | $101,101$ | $1,1$ | $17$ | $1$ |
| $\mathbb Q(\zeta_8)$ | primes above $7$ | $49,49$ | $1,1$ | $45$ | $1$ |
| $\mathbb Q(\zeta_{12})$ | primes above $73$ | $73,73$ | $1,1$ | $33$ | $1$ |

For the Gaussian example the two ideals are $(3)$ of norm $9$ and
$(2+i)$ of norm $5$; for the quadratic fields the two ideals are the two
conjugates above a split rational prime.  The cyclotomic fields
$\mathbb Q(\zeta_5),\mathbb Q(\zeta_8),\mathbb Q(\zeta_{12})$ have degree
$4$, unit rank $1$, class number $1$ and roots of unity of orders
$10,8,12$; the same computation gives the listed witnesses, so the
nonmultiplicativity phenomenon is not confined to quadratic fields.

**PARI/GP cross-check of the ray-class counts.**  The script
`work/ray_crosscheck.gp` computes `bnrinit` orders (with archimedean
modulus $[1,1]$ included for real quadratic fields, and no archimedean
places for imaginary/cyclotomic fields).  It returns

```
Q(i):      A(1)=1, A(3)=2, A(2+x)=1, A((3)(2+x))=8, A(2)=1
Q(sqrt2):  A(1,arch)=1, A(p7,arch)=2, A(p7*p7',arch)=12
Q(sqrt26): A(1,arch)=2, A(p11,arch)=4, A(p11*p11',arch)=40
Q(zeta5):  A(1)=1, A(p101)=2, A(p101*p101')=20
Q(zeta8):  A(1)=1, A(p7)=2, A(p7*p7')=48
Q(zeta12): A(1)=1, A(p73)=2, A(p73*p73')=36
```

in exact agreement with Theorem 2.2 (e.g. for $\mathbb Q(\zeta_8)$,
$\Phi(p_7\cdot p_7')=(49-1)^2=2304$, units image order $48$, so
$A=2304/48=48$).

---

## 6. Tate/Hecke zeta integrals and the exact local-global identity

The obstruction in §4 is not a failure of Tate's theory.  Tate's unfolding
gives an exact local-global factorization for integrals **weighted by a
fixed Hecke character**.  We write it in a form adapted to the KK local
data.

### 6.1 Normalizations

For each finite place $v=\mathfrak p$ choose a multiplicative Haar measure
$d^\times x_v$ on $K_v^\times$ normalized by
$\int_{\mathcal O_{K,v}^\times}d^\times x_v=1$.  (With additive Haar
normalized by $\int_{\mathcal O_{K,v}}dx_v=1$, this is
$d^\times x_v=\frac{q}{q-1}\frac{dx_v}{|x_v|_v}$.)  At a real place take
$d^\times x=dx/|x|$; at a complex place identify the archimedean local
absolute value with $|z|_{\mathbb C}=|z|^2$ and take
$d^\times z=\frac{2}{\pi}\frac{dx\,dy}{|z|^2}$, so that the local integrals
below take the standard values.

### Theorem 6.1 (Tate factorization for a fixed Hecke character)

Let $\chi=\prod_v\chi_v$ be a unitary Hecke character of
$K^\times\backslash\mathbb A_K^\times$.  Let $a_v=a_{\mathfrak p}(\chi)$
be the finite conductor exponents.  Define local test functions
$f_{\chi,v}$ as follows:

* at a finite place $\mathfrak p$,
  $$
  f_{\chi,\mathfrak p}=
  \begin{cases}
   \mathbf 1_{\mathcal O_{K,\mathfrak p}}, & a_{\mathfrak p}=0,\\[1mm]
   (N\mathfrak p-1)(N\mathfrak p)^{a_{\mathfrak p}-1}
      \mathbf 1_{1+\mathfrak p^{a_{\mathfrak p}}},
      & a_{\mathfrak p}\ge1;
  \end{cases}
  \tag{6.1}
  $$
* at a real place $v$, if $\chi_v=1$ take $f_{\chi,v}(x)=e^{-\pi x^2}$;
  if $\chi_v=\operatorname{sgn}$ take
  $f_{\chi,v}(x)=x\,e^{-\pi x^2}$;
* at a complex place take $f_{\chi,v}(z)=e^{-2\pi|z|^2}$ (recall
  $\chi_v=1$ for every finite-order Hecke character).

Then $f_\chi=\prod_v f_{\chi,v}$ is a factorizable Schwartz function on
$\mathbb A_K$, and for $\Re s>1$,
$$
Z_K(f_\chi,\chi,s)
 :=\int_{\mathbb A_K^\times}f_\chi(x)\chi(x)|x|_{\mathbb A_K}^s\,d^\times x
 =\prod_v Z_v(s,\chi_v)
 =\Bigl(\prod_{v\mid\infty}\Gamma_v(s,\chi_v)\Bigr)L_K(s,\chi),
\tag{6.2}
$$
where
$$
Z_v(s,\chi_v):=\int_{K_v^\times}f_{\chi,v}(x)\chi_v(x)|x|_v^s\,d^\times x_v,
\tag{6.3}
$$
and the finite local factors are
$$
Z_{\mathfrak p}(s,\chi_{\mathfrak p})=
\begin{cases}
(1-\chi_{\mathfrak p}(\varpi_{\mathfrak p})
     N\mathfrak p^{-s})^{-1}, & a_{\mathfrak p}=0,\\
1, & a_{\mathfrak p}\ge1,
\end{cases}
\tag{6.4}
$$
while
$$
\Gamma_v(s,\chi_v)=
\begin{cases}
\Gamma_{\mathbb R}(s):=\pi^{-s/2}\Gamma(s/2), &
  v\mid\mathbb R,\ \chi_v=1,\\
\Gamma_{\mathbb R}^-(s):=\pi^{-(s+1)/2}\Gamma((s+1)/2),&
  v\mid\mathbb R,\ \chi_v=\operatorname{sgn},\\
\Gamma_{\mathbb C}(s):=2(2\pi)^{-s}\Gamma(s),&
  v\mid\mathbb C.
\end{cases}
\tag{6.5}
$$
In (6.2), $L_K(s,\chi)=\prod_{\mathfrak p}
(1-\chi_{\mathfrak p}(\varpi_{\mathfrak p})
 N\mathfrak p^{-s})^{-1}$ is the Hecke $L$-function with ramified local
factors normalized to $1$.

*Proof.*  The convergence of the local product of absolute integrals for
$\Re s>1$ follows from
$\prod_{\mathfrak p}\int_{\mathcal O_{K,\mathfrak p}}|x|^s d^\times x
=\prod_{\mathfrak p}(1-N\mathfrak p^{-s})^{-1}=\zeta_K(s)<\infty$,
and the archimedean integrals converge for $\Re s>0$; hence Fubini/Tonelli
(unfolding over the restricted product) gives
$Z_K(f_\chi,\chi,s)=\prod_vZ_v(s,\chi_v)$.

At an unramified finite place, the shells
$\{x:v_{\mathfrak p}(x)=k\}$ all have $d^\times x_v$-measure $1$ (by
normalization on units), and on the shell $\chi_{\mathfrak p}(x)
|x|_v^s=\chi_{\mathfrak p}(\varpi_{\mathfrak p})^k
 N\mathfrak p^{-ks}$; summing $k\ge0$ gives the first line of (6.4).
At a ramified place, $f_{\chi,\mathfrak p}$ is supported on
$1+\mathfrak p^{a_{\mathfrak p}}\subset\mathcal O_{K,\mathfrak p}^\times$;
there $|x|_v=1$ and $\chi_{\mathfrak p}(x)=1$ by definition of the
conductor exponent.  Moreover
$[\mathcal O_{K,\mathfrak p}^\times:1+\mathfrak p^a]
=(q-1)q^{a-1}$, so the measure of $1+\mathfrak p^a$ is
$1/((q-1)q^{a-1})$; the normalization factor in (6.1) therefore gives
$Z_v=1$.

At a real place with $\chi_v=1$,
$$
Z_v(s,1)=\int_{\mathbb R^\times}e^{-\pi x^2}|x|^s\frac{dx}{|x|}
 =2\int_0^\infty e^{-\pi x^2}x^{s-1}\,dx
 =\pi^{-s/2}\Gamma(s/2).
$$
With $\chi_v=\operatorname{sgn}$ and $f(x)=x e^{-\pi x^2}$,
$$
Z_v(s,\operatorname{sgn})
 =\int_{\mathbb R^\times}x e^{-\pi x^2}\operatorname{sgn}(x)|x|^s
   \frac{dx}{|x|}
 =2\int_0^\infty e^{-\pi x^2}x^s\,dx
 =\pi^{-(s+1)/2}\Gamma((s+1)/2).
$$
At a complex place with $|z|_{\mathbb C}=|z|^2$,
$$
Z_v(s,1)
 =\int_{\mathbb C^\times}e^{-2\pi|z|^2}|z|^{2s}
   \frac{2}{\pi}\frac{dx\,dy}{|z|^2}
 =\frac{2}{\pi}\cdot2\pi\int_0^\infty e^{-2\pi r^2}r^{2s-1}\,dr
 =2(2\pi)^{-s}\Gamma(s).
$$
Multiplying the finite local factors gives
$\prod_{\mathfrak p}Z_{\mathfrak p}(s,\chi_{\mathfrak p})
=\prod_{a_{\mathfrak p}=0}(1-\chi_{\mathfrak p}(\varpi_{\mathfrak p})
N\mathfrak p^{-s})^{-1}=L_K(s,\chi)$, and multiplying the archimedean
factors gives the first product in (6.2).  $\square$

### Corollary 6.2 (Dedekind zeta and comparison with KK local data)

For the trivial Hecke character $\chi=1$, all real signs are $+1$ and
Theorem 6.1 gives
$$
\int_{\mathbb A_K^\times}f_1(x)|x|_{\mathbb A_K}^s\,d^\times x
 =\Gamma_{\mathbb R}(s)^{r_1}\Gamma_{\mathbb C}(s)^{r_2}\zeta_K(s)
 \qquad(\Re s>1),
\tag{6.6}
$$
where $f_1=\prod_{\mathfrak p}\mathbf 1_{\mathcal O_{K,\mathfrak p}}
 \cdot\prod_{v\mid\infty}e^{-2\pi|x|^2\text{ etc.}}$ is the standard
factorizable Schwartz function.  This is an exact Euler product over all
places, and its finite local factors are $L_{\mathfrak p}(s,1)
=(1-N\mathfrak p^{-s})^{-1}$.

By contrast, the local conductor factor $F_{\mathfrak p}(z)$ of (3.1) is
not a Tate local $L$-factor for a fixed character: it sums over all local
characters of $\mathcal O_{K,\mathfrak p}^\times$ with weight
$N\mathfrak p^{-kz}$ on the conductor exponent.  The global KK spectral
zeta (0.1) is the sum over **all** finite-order global Hecke characters
with weight $N\mathfrak f_\chi^{-2s}$, and the global condition
$\prod_v\chi_v(k)=1$ for every $k\in K^\times$ prevents the local character
choices from factoring.  Quantitatively, the discrepancy between the
naive product and the true count is
$$
A_K(\mathfrak f)
 =\frac{\Phi_K(\mathfrak f)2^{r_1}}{[\mathcal O_K^\times:U_{\mathfrak f,+}]}
 \qquad\text{versus}\qquad
\Phi_K(\mathfrak f)2^{r_1}
\tag{6.7}
$$
(the factor $h_K$ from the class group is also global), and it produces
Theorems 4.1--4.5.  Thus:
* **weighted** Tate/Hecke integrals admit a canonical local-global
  factorization into Hecke $L$-values (Theorem 6.1);
* **unweighted** KK spectral zeta does not, except for $K=\mathbb Q$;
* for unit rank $0$ the canonical replacement is the renormalized identity
  (4.5), while for real quadratic (and more generally positive unit rank)
  even finite Euler corrections cannot restore multiplicativity (Theorem
  4.5).

**Archimedean comparison.**  The archimedean Tate factors
$\Gamma_{\mathbb R}(s),\Gamma_{\mathbb R}^-(s),\Gamma_{\mathbb C}(s)$
are gamma factors of Hecke $L$-functions; they are not the spectral zeta
$2R^{2s}\zeta(2s)$ of an archimedean circle $S^1(R)$ (of
`results/kk_findings/primetower_deep_dive/report.md`), which has a pole at
$s=1/2$ and encodes the momentum lattice $k/R$, whereas
$\Gamma_{\mathbb R}(s)$ has a pole at $s=0$ and no discrete momentum
lattice.  In the number-field idele class group $C_K^1$ the archimedean
identity component is the torus (1.1) of dimension $n-1$; its free
character lattice contributes a separate spectral sector (not the torsion
sector (0.1)), and its covolume is governed by the regulator/unit lattice.
The local-global obstruction above concerns the torsion sector; the free
sector is where the archimedean Hecke $L$-factors and unit-lattice theta
series live.

---

## 7. Proof-status ledger and failed attempts

### Proved / computed / open ledger

| Item | Status |
|---|---|
| Lemma 1.1 (compactness, torsion dual, identity component torus) | Proved (standard compactness + Dirichlet) |
| Theorem 2.2 (ray class formula for $A_K,P_K$) | Proved; checked by Sage and PARI/GP |
| Corollary 2.3 ($D_K=A_K$-series/$\zeta_K$) | Proved |
| Theorem 3.1 (local conductor zeta $F_{\mathfrak p}$, product $\zeta_K(z-1)/\zeta_K(z)^2$) | Proved |
| Theorem 4.1 ($D_K\ne D_K^{\mathrm{naive}}$ for all $K\ne\mathbb Q$) | Proved |
| Theorem 4.3 (exact renormalized identity in unit rank $0$) | Proved; coefficient-verified for 6 imaginary quadratic fields, all ideals $N\le120$ |
| Theorem 4.4 (nonmultiplicativity, all imaginary quadratic) | Proved |
| Theorem 4.5 (nonmultiplicativity, all real quadratic; no finite correction) | Proved (uses Chebotarev/Dirichlet for split primes) |
| Explicit cyclotomic witnesses | Computed (Sage); ray-class counts cross-checked by PARI/GP |
| Residue/functional equation numerics | Computed at 250 bits; residues checked to $10^{-14}$, functional equations to $10^{-73}$ |
| Theorem 6.1 (Tate factorization for fixed $\chi$) | Proved; local integrals computed explicitly |
| Nonmultiplicativity for all $K\ne\mathbb Q$ of unit rank $\ge2$ | **Open** (proved for all quadratic fields and tested cyclotomic fields) |
| Meromorphic continuation of $D_K$ for unit rank $>0$ | **Open** (absolute convergence for $\Re z>2$ proved; pole structure open) |
| Free/archimedean torus spectral sector | Structure (1.1) proved; detailed zeta/theta factorization not developed here |

### Failed attempts and corrections (recorded as required)

1. **Treating $\widehat{C_K^1}$ as purely finite-order.**  For $K\ne\mathbb Q$
   the identity component (1.1) is a torus of dimension $n-1$, so the dual
   has a free part $\mathbb Z^{n-1}$ (archimedean/unramified-character
   modes).  Only for $K=\mathbb Q$ is the dual purely torsion.  We corrected
   the setup by defining the intrinsic torsion spectral zeta (0.1); the
   free sector is separated in Remark 1.2 and §6.
2. **Naive local-global product.**  Trying to extend the $\mathbb Q$
   formula by replacing $\zeta$ with $\zeta_K$ in the local factors
   produces $\zeta_K(z-1)/\zeta_K(z)^2$, which agrees with $D_K$ only for
   $K=\mathbb Q$ (Theorem 4.1).  The failure is already visible at the unit
   ideal when $P_K(\mathcal O_K)>1$, and at prime ideals through the global
   unit reduction order $d_{\mathfrak p}$.
3. **Finite correction for real quadratic fields.**  Unlike imaginary
   quadratic fields (where the unit group is finite and the defect $E_K$ is
   finite), real quadratic unit groups are infinite of rank $1$; the defect
   $P_K(\mathfrak p\mathfrak p')-P_K(\mathfrak p)P_K(\mathfrak p')$ is
   positive at infinitely many split primes and cannot be supported on a
   finite set (Theorem 4.5).  Thus no finite Euler-factor renormalization
   exists in positive unit rank.
4. **Using local Tate $L$-factors as KK local factors.**  The finite Tate
   factor $(1-\chi_{\mathfrak p}(\varpi)N\mathfrak p^{-s})^{-1}$ is
   character-dependent and equals $1$ at ramified places for adapted tests,
   while the conductor zeta $F_{\mathfrak p}(z)$ counts all local
   characters by conductor.  The two local objects are not interchangeable;
   the Tate factorization is exact for fixed $\chi$ but does not sum over
   characters to the KK zeta.

---

## 8. Script index and reproducibility

All paths are relative to `.ultramath/smxvgr9e1/m7/`.

| File | Purpose |
|---|---|
| `work/verify_identity.py`, `work/verify_identity.out` | Sage: computes $A_K(\mathfrak f),P_K(\mathfrak f)$ from (2.3)/(1.3); verifies (4.5) for all ideals of norm $\le120$ in $\mathbb Q(i),\mathbb Q(\sqrt{-3}),\mathbb Q(\sqrt{-2}),\mathbb Q(\sqrt{-5}),\mathbb Q(\sqrt{-7}),\mathbb Q(\sqrt{-11})$; zero mismatches |
| `work/witness.py`, `work/witness.out` | Sage: explicit nonmultiplicativity witnesses for $\mathbb Q(i),\mathbb Q(\sqrt2),\mathbb Q(\sqrt5),\mathbb Q(\sqrt{26}),\mathbb Q(\zeta_5),\mathbb Q(\zeta_8),\mathbb Q(\zeta_{12})$ |
| `work/certify_constants.py`, `work/certify_constants.out` | Sage 250-bit: $\zeta_K(2)$, $\kappa_K=\operatorname{Res}\zeta_K(1)$, spectral residues $c_K\kappa_K/(2\zeta_K(2)^2)$, class-number formula residues, Dedekind functional equations |
| `work/ray_crosscheck.gp`, `work/ray_crosscheck.out` | PARI/GP: independent `bnrinit` ray-class group orders for the same examples |
| `work/tables.py`, `work/tables.out` | Sage: coefficient tables of $A_K,P_K$ for ideals of norm $\le25$ in $\mathbb Q(i),\mathbb Q(\sqrt2),\mathbb Q(\sqrt5),\mathbb Q(\sqrt{26})$ |
| `work/find_exc.py`, `work/find_exc.out` | Sage: enumeration of the exceptional sets $E_K$ and defects $\delta_K(\mathfrak f)$ for six imaginary quadratic fields |
| `work/explore.py`, `work/explore.out`, `work/cyclo.py`, `work/cyclo.out`, `work/search_cyclo.py`, `work/search_cyclo.out` | exploratory searches for prime ideals and unit-reduction orders (inputs to witnesses/tables) |

All Sage scripts are run with `sage <script>` (SageMath 10.8 in this VM);
the GP script with `gp -q work/ray_crosscheck.gp`.  No files outside the
member directory are modified.
