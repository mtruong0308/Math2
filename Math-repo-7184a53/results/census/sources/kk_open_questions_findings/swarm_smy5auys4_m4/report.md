# Absolute RR-1-form normalization from 11D and D6/KK-monopole charge quantization

**Swarm:** `smy5auys4`, member `m4`  
**Direction:** `d3` (Cluster G: M-theory / type IIA circle)  
**Settled open item:** `G1` of `results/kk_roadmap.md` (T1), equivalently `O7` of
`results/kk_findings/d7_mtheory_iia_circle/report.md`.

## 0. Result in one paragraph

We derive from the 11D bosonic supergravity action, including the Chern--Simons term, the exact
reduction dictionary for the type IIA RR fields on the M-theory circle and fix the absolute
normalization that the archived D6 equation-of-motion audit could only determine up to a
combination. In the normalization where the 10D string-frame metric asymptotes $\eta_{1,9}$ and
the dilaton asymptotes $\log g_s$, with $2\kappa_{11}^2=(2\pi)^8l_P^9$,
$2\kappa_{10}^2=(2\pi)^7l_s^8g_s^2$ and $l_P=g_s^{1/3}l_s$:

1. the KK vector $C_1$ of the 11D metric ansatz is exactly the IIA RR 1-form, with kinetic term
   $-\tfrac12|F_2|^2$ inside $1/(2\kappa_{10}^2)$ in string frame and no dilaton prefactor;
2. the smooth unit 11D KK-monopole/ Taub--NUT solution reduces at arbitrary $g_s$ to the IIA D6
   solution with
   $$Q=\frac12 g_s^2l_s,\qquad \lambda=g_s^{-1/2},\qquad c=\frac{Q}{g_s}=\frac12 g_sl_s,$$
   where $H=1+Q/r$, $g^E=\lambda[H^{-1/8}\eta_{1,6}+H^{7/8}dx_3^2]$ and
   $F_{2,\theta\phi}=-c\sin\theta$; the archived equation-of-motion condition
   $Q^2\lambda=c^2g_s^{3/2}$ is then an identity, not an extra constraint;
3. the magnetic flux is $\int_{S^2}F_2=-2\pi g_sl_s$ per unit KK-monopole charge, and the
   absolute charge-quantization rule is
   $$m=\frac{1}{2\pi R_z}\int_{S^2}F_2\in\mathbb Z,\qquad R_z=g_sl_s,$$
   equivalently $\int_{S^2}F_2\in 2\pi g_sl_s\,\mathbb Z$; the standard D0--D6 Dirac pairing
   with $\mu_0=(g_sl_s)^{-1}$ is $2\pi m\in 2\pi\mathbb Z$. The unit smooth Taub--NUT bundle has
   $|m|=1$ (in our orientation $m=-1$).

All identities are verified symbolically and deterministically in `verify.py` (39 checks); the
saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`.

---

## 1. Conventions and the 11D/IIA reduction ansatz

### 1.1 11D action

We use the bosonic 11D supergravity action
$$S_{11}=\frac{1}{2\kappa_{11}^2}\int d^{11}x\,\sqrt{-g_{11}}
\left(R_{11}-\frac12|G_4|^2\right)
-\frac{1}{12\kappa_{11}^2}\int C_3\wedge G_4\wedge G_4,$$
with $G_4=dC_3$,
$$|G_4|^2=\frac{1}{4!}G_{MNPQ}G^{MNPQ},\qquad
2\kappa_{11}^2=(2\pi)^8l_P^9.$$
The sign of the Chern--Simons term is a convention; with the minus sign above the 10D
Chern--Simons term obtained below has the standard coefficient $-1/(4\kappa_{10}^2)$.

### 1.2 Kaluza--Klein ansatz and Newton constants

Let $z\simeq z+2\pi R_z$ be the M-theory circle coordinate. We reduce with
$$ds_{11}^2=e^{-2\Phi/3}g^s_{\mu\nu}dx^\mu dx^\nu
+e^{4\Phi/3}(dz+C_1)^2, \tag{1}$$
where $\mu,\nu=0,\dots,9$, $g^s_{\mu\nu}$ is the 10D string-frame metric, $\Phi$ is the string
dilaton, and $C_1=C_{1\mu}dx^\mu$ is a 10D one-form. At infinity
$g^s_{\mu\nu}\to\eta_{\mu\nu}$ and $e^\Phi\to g_s$.

Integrating over $z$ in the 11D Einstein--Hilbert term gives the 10D string-frame prefactor
$$2\kappa_{10}^2=\frac{2\kappa_{11}^2}{2\pi R_z},\qquad
2\kappa_{10}^2=(2\pi)^7l_s^8g_s^2. \tag{2}$$
Together with $l_P=g_s^{1/3}l_s$ (the standard M2/D2 tension relation) this gives
$$R_z=\frac{l_P^9}{l_s^8g_s^2}=g_sl_s. \tag{3}$$
Equation (3) is the coordinate radius of the $z$-circle in the ansatz (1); it is the parameter
that enters the KK mass and the flux normalization.

### 1.3 11D three-form decomposition

Write the 11D three-form in the coordinate basis $z$ as
$$\hat C_3=C_3+B_2\wedge dz, \tag{4}$$
where $C_3$ and $B_2$ are 10D forms. Define
$$H_3=dB_2,\qquad F_2=dC_1,\qquad g_4=dC_3,\qquad E=dz+C_1. \tag{5}$$
Then
$$\hat G_4=d\hat C_3=g_4+H_3\wedge dz
=\widetilde F_4+H_3\wedge E,\qquad
\widetilde F_4:=g_4-H_3\wedge C_1. \tag{6}$$
The decomposition is orthogonal with respect to the 11D metric (1): the 10D form
$\widetilde F_4$ contains no $E$ leg, whereas $H_3\wedge E$ contains exactly one $E$ leg.

---

## 2. Exact reduction of the bosonic action

### 2.1 Einstein--Hilbert term and the RR 1-form kinetic term

For $z$-independent fields, the standard KK reduction of the Einstein--Hilbert term with the
ansatz (1) is
$$\sqrt{-g_{11}}\,R_{11}
=\sqrt{-g^s}\left(e^{-2\Phi}\bigl[R^s+4(\partial\Phi)^2\bigr]
-\frac14 F_{2,\mu\nu}F_2^{\mu\nu}\right)+\text{total derivative}. \tag{7}$$
Here $F_{2,\mu\nu}=\partial_\mu C_{1\nu}-\partial_\nu C_{1\mu}$. Since
$|F_2|^2=\tfrac12F_{2,\mu\nu}F_2^{\mu\nu}$, the vector term is
$-\tfrac12|F_2|^2$ inside $1/(2\kappa_{10}^2)$. The coefficient is fixed by the same 11D
Einstein--Hilbert normalization that produces the 10D graviton and dilaton terms; in
particular, there is no dilaton factor in front of $F_2^2$ in string frame and no freedom to
rescale $C_1$ without changing the ratio of the vector and graviton kinetic terms.

Equation (7) is verified in `verify.py` for the general one-coordinate ansatz
$C_1=C_1(x)dx$, $\Phi=\Phi(x)$:
$$\sqrt{-g_{11}}R_{11}=4e^{-2\Phi}\Phi'^2-\tfrac12 C_1'^2
+\frac{d}{dx}\!\left(\frac{14}{3}e^{-2\Phi}\Phi'\right). \tag{8}$$

### 2.2 Kinetic term for $\widetilde F_4$ and $H_3$

In the orthonormal frame
$e^a=e^{-\Phi/3}e^a_s$ $(a=0,\dots,9)$, $e^{11}=e^{2\Phi/3}E$, one has
$$|\widetilde F_4|^2_{11}=e^{8\Phi/3}|\widetilde F_4|^2_s,\qquad
|H_3\wedge E|^2_{11}=e^{2\Phi/3}|H_3|^2_s. \tag{9}$$
Multiplying by $\sqrt{-g_{11}}=e^{-8\Phi/3}\sqrt{-g^s}$ gives
$$\sqrt{-g_{11}}\,|\hat G_4|^2_{11}
=\sqrt{-g^s}\left(|\widetilde F_4|^2_s+e^{-2\Phi}|H_3|^2_s\right). \tag{10}$$
Thus, with $S_{G}=-\frac{1}{4\kappa_{11}^2}\int \hat G_4\wedge *_{11}\hat G_4$,
the 10D terms are
$$-\frac{1}{4\kappa_{10}^2}\int\sqrt{-g^s}
\left(|\widetilde F_4|^2_s+e^{-2\Phi}|H_3|^2_s\right). \tag{11}$$
The dilaton exponents $e^{0}$ for $\widetilde F_4$ and $e^{-2\Phi}$ for $H_3$ are exactly the
standard string-frame IIA weights.

### 2.3 Chern--Simons term

Using (4) and (6), and integrating over $z$ over a period $\Delta z=2\pi R_z$, a direct exterior
algebra expansion gives
$$\hat C_3\wedge \hat G_4\wedge\hat G_4
=\left(2C_3\wedge g_4\wedge H_3+B_2\wedge g_4\wedge g_4\right)\wedge dz. \tag{12}$$
The identity
$$d(B_2\wedge C_3\wedge g_4)
=H_3\wedge C_3\wedge g_4+B_2\wedge g_4\wedge g_4$$
together with $H_3\wedge C_3\wedge g_4=-C_3\wedge g_4\wedge H_3$ implies
$$B_2\wedge g_4\wedge g_4
=C_3\wedge g_4\wedge H_3+d(B_2\wedge C_3\wedge g_4). \tag{13}$$
Since $dg_4=0$, dropping the total derivative gives
$$\hat C_3\wedge\hat G_4\wedge\hat G_4
\equiv 3\,C_3\wedge g_4\wedge H_3\wedge dz\pmod{d(\cdot)}. \tag{14}$$
Integrating over $z$ and using $2\kappa_{10}^2=2\kappa_{11}^2/\Delta z$:
$$-\frac{1}{12\kappa_{11}^2}\int_{11}\hat C_3\wedge\hat G_4\wedge\hat G_4
=-\frac{\Delta z}{4\kappa_{11}^2}\int_{10}C_3\wedge g_4\wedge H_3
=-\frac{1}{4\kappa_{10}^2}\int_{10}C_3\wedge g_4\wedge H_3. \tag{15}$$
Finally, $g_4=\widetilde F_4+H_3\wedge C_1$ and $C_3\wedge H_3\wedge C_1\wedge H_3=0$ (the
three-form $H_3$ is odd), so (15) equals
$$-\frac{1}{4\kappa_{10}^2}\int_{10}C_3\wedge\widetilde F_4\wedge H_3. \tag{16}$$

### 2.4 The reduced 10D action

Combining (7), (11) and (16), the 11D action reduces exactly to the massless IIA bosonic action
in string frame:
$$\begin{aligned}
S_{10}=\frac{1}{2\kappa_{10}^2}\int d^{10}x\,\sqrt{-g^s}\Bigl\{&
e^{-2\Phi}\bigl[R^s+4(\partial\Phi)^2-\tfrac12|H_3|^2\bigr]\\
&-\tfrac12|F_2|^2-\tfrac12|\widetilde F_4|^2\Bigr\}
-\frac{1}{4\kappa_{10}^2}\int C_3\wedge\widetilde F_4\wedge H_3 .
\end{aligned} \tag{17}$$
In particular, the RR 1-form of type IIA is $C_1$ itself (the KK vector of (1)), and its
normalization is absolute relative to the 11D action and to $2\kappa_{10}^2$.

---

## 3. The general-$g_s$ KK-monopole / D6 dictionary

### 3.1 Smooth 11D KK-monopole

The smooth Euclidean Taub--NUT metric of a single-center KK monopole (its M-circle
bundle has unit Chern number, independent of $Q$) is
$$ds_{11}^2=g_s^{-2/3}\left[
\eta_{1,6}+H\,dx_3^2+H^{-1}\bigl(d\psi+Q\cos\theta\,d\phi\bigr)^2\right],
\quad H=1+\frac{Q}{r}, \tag{18}$$
with $\psi\simeq\psi+4\pi Q$. Its 4D transverse block is
$$H\,dx_3^2+c\,H^{-1}\bigl(d\psi+a\cos\theta\,d\phi\bigr)^2,
\qquad a=Q,\quad c=1. \tag{19}$$
A direct symbolic Ricci computation gives the Ricci-flatness condition $Q^2=a^2c$; hence (19)
is Ricci flat, and the overall constant Weyl factor $g_s^{-2/3}$ in (18) is also Ricci flat
($R_{MN}$ is invariant under constant rescalings). Regularity at the nut is checked by setting
$r=\rho^2/(4Q)$ and $\psi=Q\varphi$: the leading metric is
$$d\rho^2+\frac{\rho^2}{4}\left[d\theta^2+\sin^2\theta\,d\phi^2
+(d\varphi+\cos\theta\,d\phi)^2\right], \tag{20}$$
which is smooth when $\varphi\simeq\varphi+4\pi$, i.e. when $\psi$ has period $4\pi Q$.

### 3.2 Reduction to the D6 solution

Set
$$z=\frac{\psi}{g_s}. \tag{21}$$
Then (18) becomes
$$ds_{11}^2=g_s^{-2/3}\left(\eta_{1,6}+H\,dx_3^2\right)
+g_s^{4/3}H^{-1}\left(dz+\frac{Q}{g_s}\cos\theta\,d\phi\right)^2. \tag{22}$$
Comparing with (1) gives the 10D string-frame fields
$$g^s=H^{-1/2}\eta_{1,6}+H^{1/2}dx_3^2,\qquad
e^{2\Phi}=g_s^2H^{-3/2},\qquad
C_1=\frac{Q}{g_s}\cos\theta\,d\phi. \tag{23}$$
Thus
$$F_2=dC_1=-\frac{Q}{g_s}\sin\theta\,d\theta\wedge d\phi,\qquad
c:=\frac{Q}{g_s}. \tag{24}$$
The 10D Einstein-frame metric is
$$g^E=e^{-\Phi/2}g^s
=g_s^{-1/2}\left[H^{-1/8}\eta_{1,6}+H^{7/8}dx_3^2\right], \tag{25}$$
so in the archived notation $g^E=\lambda[H^{-1/8}\eta_{1,6}+H^{7/8}dx_3^2]$ one has
$$\lambda=g_s^{-1/2}. \tag{26}$$
With $\Phi=\log g_s-\tfrac34\log H$, the five Einstein-frame metric equations and the dilaton
equation of the action
$$\sqrt{-g}\left[R-\frac12(\partial\Phi)^2
-\frac14e^{3\Phi/2}F_{2,\mu\nu}F_2^{\mu\nu}\right] \tag{27}$$
(here $F_{2,\mu\nu}F_2^{\mu\nu}$ is the full contraction; equivalently
$-\tfrac14e^{3\Phi/2}|F_2|^2$ with $|F_2|^2=\tfrac12F_{2,\mu\nu}F_2^{\mu\nu}$)
all vanish identically after substituting $\lambda=g_s^{-1/2}$ and $c=Q/g_s$; in particular
the archived combination is
$$Q^2\lambda-c^2g_s^{3/2}
=Q^2g_s^{-1/2}-\frac{Q^2}{g_s^2}g_s^{3/2}=0. \tag{28}$$
Equation (28) therefore does not leave a free normalization: once $g^E=e^{-\Phi/2}g^s$ is used
to define $\lambda$ and $C_1$ is identified with the KK vector, both $\lambda$ and $c$ are
fixed functions of $g_s$ and $Q$.

### 3.3 Fixing $Q$ from periodicity and $2\kappa$ matching

From (21), a period $\Delta\psi=4\pi Q$ corresponds to
$$\Delta z=\frac{4\pi Q}{g_s}. \tag{29}$$
On the other hand the KK circle in (1) has $\Delta z=2\pi R_z=2\pi g_sl_s$ by (3). Hence
$$\frac{4\pi Q}{g_s}=2\pi g_sl_s
\quad\Longrightarrow\quad
Q=\frac12 g_s^2l_s. \tag{30}$$
Therefore
$$c=\frac{Q}{g_s}=\frac12g_sl_s. \tag{31}$$
At $g_s=1$ and $l_s=2N$, (30)--(31) reproduce the archived values $Q=N$, $c=N$ and period
$\Delta z=4\pi N$ of `d7` D2, as they must.

---

## 4. Absolute normalization and D6 charge quantization

The RR 2-form flux of (24) is
$$\int_{S^2}F_2
=\int_0^{2\pi}\!\!\int_0^\pi
\left(-\frac{Q}{g_s}\sin\theta\right)d\theta\wedge d\phi
=-\frac{4\pi Q}{g_s}=-2\pi g_sl_s \quad\text{(unit charge)}. \tag{32}$$
The circle bundle of the M-theory circle has fiber period $2\pi R_z=2\pi g_sl_s$. Its canonical
$2\pi$-period connection is
$$A_{\rm std}=\frac{C_1}{R_z}=\frac{Q}{g_s^2l_s}\cos\theta\,d\phi
=\frac12\cos\theta\,d\phi \quad\bigl(\text{using (30)}\bigr), \tag{33}$$
so
$$F_{\rm std}=dA_{\rm std}=-\frac12\sin\theta\,d\theta\wedge d\phi,
\qquad
\frac{1}{2\pi}\int_{S^2}F_{\rm std}=-1. \tag{34}$$
Thus the first Chern number of the unit smooth M-circle bundle is $-1$ in our orientation
($|m|=1$). Restoring the normalization of the RR 1-form,
$$\boxed{\displaystyle
m=\frac{1}{2\pi R_z}\int_{S^2}F_2
=\frac{1}{2\pi g_sl_s}\int_{S^2}F_2\in\mathbb Z,\qquad
\int_{S^2}F_2\in 2\pi g_sl_s\,\mathbb Z.} \tag{35}$$
Equivalently, the D0--D6 Dirac pairing with the standard D0 tension/charge
$\mu_0=(g_sl_s)^{-1}$ (the archived D1 value) is
$$\mu_0\int_{S^2}F_2=-2\pi m\in 2\pi\mathbb Z. \tag{36}$$
For charge $m$ units, (35) gives $\int F_2=2\pi m g_sl_s$ (with our orientation
$\int F_2=-2\pi m g_sl_s$ for positive $m$).

This settles the normalization question: the RR 1-form is exactly the KK vector of (1) (no
dilaton prefactor or rescaling in string frame), the unit D6 solution has harmonic parameter
$Q=\tfrac12g_s^2l_s$ and flux coefficient $c=\tfrac12g_sl_s$, and flux quantization is (35).
Equivalently, in terms of the canonical $2\pi$-period connection $A_{\rm std}=C_1/R_z$,
$m=(1/2\pi)\int dA_{\rm std}$ is the first Chern number of the M-circle bundle; the factor
$R_z$ in (35) is the conversion between $C_1$ and the string-frame RR 1-form of (17).
The combination $Q^2\lambda=c^2g_s^{3/2}$ of the archived EOM check is an identity under these
absolute assignments.

---

## 5. Proof summary and verification map

The proof has four steps:

1. **Reduction of the 11D action** (Section 2): direct KK reduction of the Einstein--Hilbert
   term yields the RR 1-form kinetic term with coefficient $-\tfrac12|F_2|^2$; the orthogonal
   split of $\hat G_4$ yields the standard string-frame weights for $H_3$ and $\widetilde F_4$;
   the exterior-algebra identity (12)--(14) fixes the 10D Chern--Simons coefficient to
   $-1/(4\kappa_{10}^2)$.
2. **General-$g_s$ uplift** (Section 3.1--3.2): the smooth Taub--NUT metric (18) is Ricci flat
   for all $g_s$ (constant Weyl factor of a Ricci-flat metric) and regular for
   $\Delta\psi=4\pi Q$; setting $z=\psi/g_s$ gives $C_1=(Q/g_s)\cos\theta d\phi$ and
   $g^E=g_s^{-1/2}[H^{-1/8}\eta+H^{7/8}dx^2]$.
3. **Absolute fixing** (Section 3.3): periodicity $\Delta z=4\pi Q/g_s$ matched to
   $\Delta z=2\pi g_sl_s$ fixes $Q=\tfrac12g_s^2l_s$ and $c=\tfrac12g_sl_s$.
4. **Charge quantization** (Section 4): the flux integral and the canonical $2\pi$-period
   connection give $m=-1$ for the smooth unit KK monopole and the quantization rule (35).

`verify.py` implements 39 exact symbolic checks covering:
- dictionary $2\kappa_{10}^2=2\kappa_{11}^2/(2\pi R_z)$ and $R_z=g_sl_s$ (Checks 1--3);
- Ricci flatness of the general-$g_s$ Taub--NUT block, all components, the near-nut
  expansion and the period $\Delta\psi=4\pi Q$ (Checks 4--12);
- the 11D Einstein--Hilbert reduction identity (8) and the $F_2$ coefficient (Checks 13--15);
- the $G_4$ kinetic-term weights (9)--(10) (Checks 16--18);
- the Chern--Simons exterior-algebra identities on all ordered basis partitions and the
  coefficient $-1/(4\kappa_{10}^2)$ (Checks 19--24);
- the five 10D Einstein-frame EOMs, the dilaton EOM, and $Q^2\lambda=c^2g_s^{3/2}$ after
  substituting $\lambda=g_s^{-1/2}$, $c=Q/g_s$ (Checks 25--28);
- the period matching $Q=\tfrac12g_s^2l_s$, the flux integral, the Chern numbers, the
  quantization rule and the D0--D6 pairing (Checks 29--36);
- consistency of the 11D uplift in $z=\psi/g_s$ coordinates (Checks 37--39).

---

## 6. Scope, limitations, and relation to archived work

**What is proved here.** Exact identities for the bosonic two-derivative 11D supergravity action
reduced on a circle, including the Chern--Simons term; the absolute normalization of the IIA
RR 1-form relative to the KK vector; the general-$g_s$ uplift of the D6/KK-monopole solution;
and the resulting flux/charge quantization rule (35). The theorem is self-contained given the
standard 11D action and the ansatz (1), and all formulas are checked by `verify.py`.

**Relation to the archive.**
- `d7` D1 (`01_kk_dictionary_d0.py`) already verified the length/Newton dictionary, the
  $g_s=1$ one-coordinate Einstein--Hilbert reduction, and the D0/KK momentum identification.
- `d7` D2 (`02_kk_monopole_d6.py`) verified the $g_s=1$ Taub--NUT Ricci flatness and
  regularity, the D6 field exponents, the 10D EOM condition $Q^2\lambda=c^2g_s^{3/2}$ at
  $a=3/2$, and the mass/tension identities. Its `O7` explicitly left the absolute
  normalization of the RR 1-form relative to the KK vector at general $g_s$ underived.
- The present report supplies the missing general-$g_s$ derivation: the CS reduction (12)--(16),
  the identification $C_1=A_{\rm KK}$ in the string-frame action (17), the exact values
  $\lambda=g_s^{-1/2}$, $c=Q/g_s$, $Q=\tfrac12g_s^2l_s$, and the flux quantization (35).
  No result of `d7` is contradicted; at $g_s=1$ all formulas reduce to `d7` D2.

**What is not claimed.** We work in the massless IIA sector ($F_0=0$ in the 11D circle
reduction) and in the two-derivative bosonic supergravity regime; no $\alpha'$/$R^4$
corrections, fermions, Romans mass, or massive IIA are included. The quantization statement
(35) is the classical Chern-number quantization of the smooth M-circle bundle; no claim is
made about nonperturbative twisted K-theory/Freed--Witten refinements or about the D6
worldvolume theory. No statement is made about higher-derivative redefinitions of $C_1$ or
about the 2024--2026 global flux-quantization proposals, which are outside the scope of this
calculation. No literature-priority claim is made. Only the member's own directory was modified.
