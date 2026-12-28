# Exact zeta determinant, constant-Weyl anomaly, and spectral-fractional mismatch of the conformal fractional Laplacian $P_{1/2}$ on $S^2$

**Swarm `smy50crzj`, member `m2`, direction `d2` (target N2).**

**Status.** Complete proofs of Theorems 1–4 and Proposition 6 below, with deterministic numerical verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`). Imported classical and archived facts are identified in §1 and detailed in `sources.md`. The spectrum and conformal covariance of the Branson–Graham–Zworski family $P_s^{S^d}$ are imported from the archived report `results/fractional_qft_string_findings/swarm_smy45encj_m5/` and are not re-proved here; the new content is the exact heat trace, zeta function and zeta determinant at $s=1/2$, the constant-Weyl (conformal) anomaly, a determinant-level obstruction to replacing $P_{1/2}$ by the spectral fractional Laplacian $(-\Delta_{S^2})^{1/2}$, and the exact critical-dimension kernel dimension at integer order.

---

## 0. Summary of results

On the unit round sphere $(S^2,g)$ with area $4\pi$, Laplacian eigenvalues $k(k+1)$ (multiplicity $2k+1$, $k\ge 0$), let
$$\mathcal A:=\sqrt{-\Delta_{S^2}+\tfrac14},\qquad
P_s^{S^2}:=\frac{\Gamma(\mathcal A+\tfrac12+s)}{\Gamma(\mathcal A+\tfrac12-s)} .$$
The family $P_s^{S^2}$ is the Branson–Graham–Zworski conformal fractional Laplacian of order $2s$ (in the archived notation of `swarm_smy45encj_m5`, $P_s^{S^d}$ is the operator of order $2s$; thus the prompt's $P_{2s}$ is our $P_s$, with $s=1/2$ of order $1$ and $s=2$ of order $4$). At $s=1/2$,
$$P:=P_{1/2}^{S^2}=\mathcal A=\sqrt{-\Delta_{S^2}+\tfrac14},\qquad
P Y_k=(k+\tfrac12)Y_k .$$

The main results are:

1. **Exact heat trace and zeta function (Theorem 1).** For $k\ge0$ the eigenvalues $k+\tfrac12$ have multiplicity $2k+1$; the heat trace is
   $$K_P(t)=\operatorname{Tr}e^{-tP}=\frac12\operatorname{csch}\!\frac t2\,\coth\!\frac t2
     =\frac{2}{t^2}+\frac{1}{12}+O(t^2)\quad(t\downarrow0),$$
   and, for $\operatorname{Re}w>2$,
   $$\zeta_P(w)=\sum_{k\ge0}(2k+1)\Bigl(k+\frac12\Bigr)^{-w}
     =2\,\zeta_H\!\left(w-1,\frac12\right)
     =2\,(2^{w-1}-1)\,\zeta(w-1),$$
   continued meromorphically to $\mathbb C$, with a simple pole at $w=2$ of residue $2$ and
   $\zeta_P(0)=\tfrac1{12}$.

2. **Exact zeta determinant (Theorem 2).**
   $$\boxed{\ \det\nolimits_\zeta P_{1/2}^{S^2}
     =\frac{2^{1/12}\,e^{1/12}}{A_G}\approx 0.897933848596131331\ }$$
   where $A_G$ is the Glaisher–Kinkelin constant, equivalently
   $$\zeta_P'(0)=\log A_G-\frac{1+\log 2}{12}.$$

3. **Constant-Weyl anomaly and area law (Theorem 3).** For $g_\lambda=\lambda^2 g$ ($\lambda>0$, area $A_\lambda=4\pi\lambda^2$),
   $P_{1/2}^{g_\lambda}=\lambda^{-1}P_{1/2}^{g}$ and
   $$\det\nolimits_\zeta P_{1/2}^{g_\lambda}
     =\lambda^{-1/12}\det\nolimits_\zeta P_{1/2}^{g}
     =\left(\frac{A_\lambda}{4\pi}\right)^{-1/24}
       \frac{2^{1/12}e^{1/12}}{A_G}.$$
   Thus the integrated constant-Weyl anomaly coefficient of the determinant is $\zeta_P(0)=1/12$; for a real scalar partition function $Z=(\det_\zeta P)^{-1/2}$ one has $Z(g_\lambda)=\lambda^{1/24}Z(g)$.

4. **Determinant-level mismatch with the spectral fractional Laplacian (Theorem 4).** For $B:=(-\Delta_{S^2})^{1/2}$ (zero mode on constants removed in the primed determinant),
   $$\det\nolimits_\zeta' B^{g_\lambda}=\lambda^{2/3}\det\nolimits_\zeta' B^{g},
   \qquad
   \zeta_B(0)=-\frac23\neq \frac1{12}=\zeta_P(0),$$
   so the ratio $\det_\zeta P/\det_\zeta' B$ scales as $\lambda^{-3/4}=(A_\lambda/4\pi)^{-3/8}$ and cannot be made constant by any $\lambda$-independent normalization. The two operators share the leading heat coefficient $2/t^2$ and the same zeta pole residue $2/(w-2)$, but have different subleading heat invariants. Explicitly
   $$\det\nolimits_\zeta' B=\exp\!\left(-\tfrac12\zeta_L'(0)\right)\approx 1.787543422146490427,$$
   with the exact convergent representation of Lemma 5.1 below, and
   $\det_\zeta P/\det_\zeta'B\approx 0.502328411982232131$.

5. **Critical-dimension obstruction (Proposition 6).** For every integer $m\ge1$ the spectral continuation factorizes locally,
   $$P_m^{S^2}=\prod_{j=0}^{m-1}\bigl(-\Delta_{S^2}-j(j+1)\bigr),$$
   with kernel $\bigoplus_{j=0}^{m-1}\mathcal H_j$ of dimension $m^2$. In particular $P_2^{S^2}=(-\Delta)(-\Delta-2)$ has a $4$-dimensional kernel, matching the non-existence of a local GJMS operator of order $4>d=2$; the unprimed Gaussian determinant is singular. For $1<s<2$ the constant mode is the unique negative mode, with the explicit value $\lambda_0(3/2)=-3/8$; at $s=1/2$ all eigenvalues are positive and the boundary dimension $\Delta=1-s=1/2$ satisfies the $2d$ unitarity bound.

---

## 1. Setup and imported facts

Let $S^2\subset\mathbb R^3$ be the unit round sphere. Spherical harmonics of degree $k\ge0$ satisfy
$$-\Delta_{S^2}Y_k=k(k+1)Y_k,\qquad \dim\mathcal H_k=2k+1,\qquad |S^2|=4\pi .$$
Set
$$\mathcal A:=\sqrt{-\Delta_{S^2}+\frac14},\qquad
\mathcal A Y_k=\Bigl(k+\frac12\Bigr)Y_k .$$

**(I1) Archived spectrum and conformal covariance.** From `swarm_smy45encj_m5` (proof.md §1.1, eqs. (1.1)–(1.4)): for $d\ge1$ and $s$ away from poles,
$$P_s^{S^d}:=\frac{\Gamma(\mathcal A_d+\tfrac12+s)}{\Gamma(\mathcal A_d+\tfrac12-s)},
\qquad \mathcal A_d:=\sqrt{-\Delta_{S^d}+\Bigl(\frac{d-1}{2}\Bigr)^2},$$
has eigenvalues
$$\lambda_k(s)=\frac{\Gamma(k+\frac d2+s)}{\Gamma(k+\frac d2-s)} .$$
For $d=2$ this is
$$\lambda_k(s)=\frac{\Gamma(k+1+s)}{\Gamma(k+1-s)}. \tag{1.1}$$
It is the Branson–Graham–Zworski conformal fractional Laplacian, satisfying the conformal covariance law (archived eq. (1.3)): for $h_u=u^{4/(d-2s)}h$,
$$P_s^{h_u}(\varphi)=u^{-(d+2s)/(d-2s)}\,P_s^{h}(u\varphi). \tag{1.2}$$
We import (1.1)–(1.2); their proofs are in the archived report and in Branson (1995), Graham–Zworski (2003).

**(I2) Positivity and kernel facts (archived).** From the same archived report (Prop. 1.1) and `swarm_smy45encj_m8` §3.4: $\lambda_k(s)>0$ for all $k$ when $-d/2<s<d/2$; for $d/2<s<d/2+1$ exactly the constant mode is negative; at $s=d/2+\ell$ ($\ell\in\mathbb Z_{\ge0}$) the modes $k=0,\dots,\ell$ vanish. For $d=2$: $P_s>0$ for $0<s<1$, at $s=1$ the kernel is the constants, for $1<s<2$ only $k=0$ is negative, and at $s=2$ the kernel is $\mathcal H_0\oplus\mathcal H_1$. The archived sharp no-go states that among spectral powers $(-\Delta_{S^d})^s$ conformal covariance holds only at $(d,s)=(1,1/2)$ and $(2,1)$; in particular $(-\Delta_{S^2})^{1/2}$ is not conformally covariant.

**(I3) Classical zeta and special-function inputs.** We use:
- the zeta-regularized determinant $\det_\zeta A=\exp(-\zeta_A'(0))$ for a positive self-adjoint operator $A$ with zeta function $\zeta_A(w)=\sum \lambda_n^{-w}$ (analytic continuation); if $A^s$ is the spectral power, $\zeta_{A^s}(w)=\zeta_A(sw)$ and $\det_\zeta(A^s)=(\det_\zeta A)^s$;
- the Hurwitz zeta identities (DLMF 25.11)
  $$\zeta_H(s,\tfrac12)=(2^s-1)\zeta(s),\qquad
    \zeta_H(-1,\tfrac32)=-\frac{11}{24},\qquad
    \zeta_H(1+\varepsilon,\tfrac32)=\frac1\varepsilon-\psi(\tfrac32)+O(\varepsilon),$$
  with $\psi(\tfrac32)=2-\gamma-2\log2$;
- the classical value (Glaisher 1878; DLMF 25.6)
  $$\zeta'(-1)=\frac1{12}-\log A_G,\qquad
    A_G=1.2824271291006226368753\ldots$$
  and $\zeta(-1)=-1/12$;
- the reciprocal-gamma zeros $1/\Gamma(-n)=0$ for $n=0,1,2,\dots$;
- the $s=1/2$ special value $P_{1/2}^{S^2}=\mathcal A=\sqrt{-\Delta_{S^2}+1/4}$, which follows from (1.1) and $k+\tfrac12=\Gamma(k+\tfrac32)/\Gamma(k+\tfrac12)$.

For comparison we use the archived heat-kernel constant for the scalar Laplacian on a surface, $\zeta_{\mathrm{primed}}(0)=\chi/6-1$ (`swarm_smy45encj_m4`), which on $S^2$ gives $-2/3$; §5 also gives an independent derivation for $(-\Delta_{S^2})^{1/2}$.

---

## 2. Heat trace and zeta function of $P_{1/2}$ on $S^2$

### Theorem 1
On the unit round $S^2$:
**(a)** $P:=P_{1/2}^{S^2}=\sqrt{-\Delta_{S^2}+1/4}$ is positive self-adjoint of order $1$, with
$$P Y_k=\Bigl(k+\frac12\Bigr)Y_k,\qquad k=0,1,2,\dots,\quad \operatorname{mult}=2k+1,$$
and $P^2=-\Delta_{S^2}+1/4$.
**(b)** Its heat trace is
$$K_P(t):=\sum_{k=0}^{\infty}(2k+1)e^{-t(k+1/2)}
 =\frac12\operatorname{csch}\!\frac t2\,\coth\!\frac t2
 =\frac{2}{t^2}+\frac{1}{12}-\frac{7}{960}t^2+O(t^4)\qquad(t\downarrow0).$$
**(c)** Its spectral zeta function is analytic for $\operatorname{Re}w>2$ and extends meromorphically to $\mathbb C$ by
$$\zeta_P(w)=\sum_{k=0}^{\infty}(2k+1)\Bigl(k+\frac12\Bigr)^{-w}
 =2\,\zeta_H\!\left(w-1,\frac12\right)
 =2\,(2^{w-1}-1)\,\zeta(w-1). \tag{2.1}$$
It has a simple pole at $w=2$ with residue $2$ and no other poles; in particular
$$\zeta_P(0)=\frac1{12}. \tag{2.2}$$

**Proof.**
(a) is (1.1) at $s=1/2$ together with $-\Delta Y_k=k(k+1)Y_k$; indeed $\Gamma(k+3/2)/\Gamma(k+1/2)=k+1/2$ and $(k+1/2)^2=k(k+1)+1/4$.

(b) Let $x=t/2$ and $q=e^{-x}$. Then
$$K_P(t)=\sum_{k\ge0}(2k+1)q^{2k+1}=q\frac{d}{dq}\frac{q}{1-q^2}
 =q\frac{1+q^2}{(1-q^2)^2}.$$
Since $q/(1-q^2)=1/(2\sinh x)$ and $q\,d/dq=-d/dx$,
$$K_P(t)=-\frac{d}{dx}\frac{1}{2\sinh x}=\frac12\operatorname{csch}x\,\coth x.$$
Using $\operatorname{csch}x=x^{-1}-x/6+7x^3/360+O(x^5)$ and
$\coth x=x^{-1}+x/3-x^3/45+O(x^5)$ gives
$$\frac12\operatorname{csch}x\,\coth x=\frac{1}{2x^2}+\frac1{12}-\frac{7}{240}x^2+O(x^4),$$
and substituting $x=t/2$ yields the expansion in (b).

(c) For $\operatorname{Re}w>2$ the sum converges absolutely, and $2k+1=2(k+\frac12)$ gives
$$\zeta_P(w)=2\sum_{k\ge0}\Bigl(k+\frac12\Bigr)^{1-w}
 =2\,\zeta_H(w-1,\tfrac12).$$
The relation $\zeta_H(s,\frac12)=(2^s-1)\zeta(s)$ gives (2.1) for $\operatorname{Re}w>2$. The right-hand side is meromorphic on $\mathbb C$; $\zeta(w-1)$ has a unique simple pole at $w=2$, with residue $1$, while $2(2^{w-1}-1)$ equals $2$ at $w=2$. Hence the residue is $2$. At $w=0$,
$$\zeta_P(0)=2(2^{-1}-1)\zeta(-1)=2(-\tfrac12)(-\tfrac1{12})=\frac1{12}. \qquad\square$$

**Remark 2.1 (consistency of the heat constant).** By the Mellin representation $\zeta_P(w)=\Gamma(w)^{-1}\int_0^\infty t^{w-1}K_P(t)\,dt$, continued across $w=0$, the constant term $1/12$ in the small-$t$ expansion of $K_P$ is exactly $\zeta_P(0)$, in agreement with (2.2). The leading term $2/t^2$ gives the pole at $w=2$ of residue $2$.

**Remark 2.2 (analyticity at $w=1$).** The factor $2^{w-1}-1$ vanishes at $w=1$, where $\zeta(0)=-1/2$ is finite, so $\zeta_P(1)=0$; $\zeta_P$ has no pole at $w=1$. This is consistent with the absence of a Seeley–DeWitt $t^{-1}$ term in the even heat trace $K_P(t)$.

---

## 3. Exact zeta determinant of $P_{1/2}$ on $S^2$

### Theorem 2
With $A_G$ the Glaisher–Kinkelin constant,
$$\zeta_P'(0)=\log A_G-\frac{1+\log 2}{12}, \tag{3.1}$$
and therefore
$$\boxed{\ \det\nolimits_\zeta P_{1/2}^{S^2}
 =\exp(-\zeta_P'(0))
 =\frac{2^{1/12}\,e^{1/12}}{A_G}
 \approx 0.8979338485961313311234\ }. \tag{3.2}$$
Equivalently,
$$\det\nolimits_\zeta\bigl(-\Delta_{S^2}+\tfrac14\bigr)
 =\det\nolimits_\zeta\bigl(P^2\bigr)
 =\bigl(\det\nolimits_\zeta P\bigr)^2
 =\frac{2^{1/6}\,e^{1/6}}{A_G^2}. \tag{3.3}$$

**Proof.** Differentiate (2.1) at $w=0$:
$$\zeta_P'(0)
=2\left[(\log2)\,2^{w-1}\zeta(w-1)+(2^{w-1}-1)\zeta'(w-1)\right]_{w=0}
=(\log2)\,\zeta(-1)-\zeta'(-1).$$
Using $\zeta(-1)=-1/12$ and the classical value $\zeta'(-1)=1/12-\log A_G$ gives
$$\zeta_P'(0)=-\frac{\log2}{12}-\frac1{12}+\log A_G
=\log A_G-\frac{1+\log2}{12},$$
which is (3.1). Exponentiating gives (3.2). Since $P$ is positive self-adjoint with spectrum $\{k+\frac12\}$ and $P^2=-\Delta_{S^2}+\frac14$, the spectral-power identity $\zeta_{P^2}(w)=\zeta_P(2w)$ gives
$\zeta_{P^2}'(0)=2\zeta_P'(0)$ and hence $\det_\zeta(P^2)=(\det_\zeta P)^2$; this yields (3.3). $\square$

**Remark 3.1 (no multiplicative anomaly).** The equality $\det_\zeta(P^2)=(\det_\zeta P)^2$ is exact here because $P^2$ is the spectral square of the same positive self-adjoint operator $P$; it is not an instance of a general multiplicative-anomaly formula for products of distinct pseudodifferential operators.

---

## 4. Constant-Weyl conformal anomaly and area law

### Theorem 3
Let $g_\lambda=\lambda^2 g$ be the round metric of radius $\lambda>0$ (area $A_\lambda=4\pi\lambda^2$) in the conformal class of the unit round sphere. Then
$$P_{1/2}^{g_\lambda}=\lambda^{-1}P_{1/2}^{g}, \tag{4.1}$$
and for every $w\in\mathbb C$
$$\zeta_{P^{g_\lambda}}(w)=\lambda^{w}\zeta_{P^{g}}(w),\qquad
\zeta_{P^{g_\lambda}}(0)=\frac1{12}. \tag{4.2}$$
Consequently
$$\boxed{\ \det\nolimits_\zeta P_{1/2}^{g_\lambda}
 =\lambda^{-1/12}\det\nolimits_\zeta P_{1/2}^{g}
 =\left(\frac{A_\lambda}{4\pi}\right)^{-1/24}
   \frac{2^{1/12}e^{1/12}}{A_G}\ }. \tag{4.3}$$
Equivalently, writing $g_\sigma=e^{2\sigma}g$ for constant $\sigma$,
$$\left.\frac{d}{d\sigma}\log\det\nolimits_\zeta P_{1/2}^{e^{2\sigma}g}\right|_{\sigma=0}
 =-\frac1{12}. \tag{4.4}$$
For the real-scalar one-loop partition function $Z=(2\pi\text{-normalization})\cdot(\det_\zeta P)^{-1/2}$,
$Z(g_\lambda)=\lambda^{1/24}Z(g)$; the integrated constant-Weyl anomaly coefficient is $\zeta_P(0)=1/12$ for the determinant (and $1/24$ for $Z$).

**Proof.** In $d=2,s=1/2$, the conformal covariance law (1.2) has $4/(d-2s)=4$ and $(d+2s)/(d-2s)=3$. Writing $\lambda^2=u^4$ gives $u=\lambda^{1/2}$, so for every test function $\varphi$
$$P^{g_\lambda}(\varphi)=u^{-3}P^g(u\varphi)
 =\lambda^{-3/2}P^g(\lambda^{1/2}\varphi)=\lambda^{-1}P^g(\varphi),$$
which is (4.1). The eigenvalues of $P^{g_\lambda}$ are therefore $\lambda^{-1}(k+\frac12)$ with the same multiplicities $2k+1$, so for $\operatorname{Re}w>2$
$$\zeta_{P^{g_\lambda}}(w)=\sum_{k\ge0}(2k+1)\bigl(\lambda^{-1}(k+\tfrac12)\bigr)^{-w}
 =\lambda^{w}\zeta_{P^g}(w).$$
Meromorphic continuation gives (4.2), and differentiating at $w=0$ yields
$$\log\det\nolimits_\zeta P^{g_\lambda}
 =-\zeta_{P^{g_\lambda}}'(0)
 =-\bigl(\log\lambda\cdot\zeta_P(0)+\zeta_P'(0)\bigr)
 =\log\det\nolimits_\zeta P^g-\frac{\log\lambda}{12},$$
which is (4.3) after using $A_\lambda=4\pi\lambda^2$. Equation (4.4) is the infinitesimal form $\lambda=e^\sigma$. $\square$

**Remark 4.1 (contrast with local operators).** The local conformal Laplacian $P_1^{S^2}=-\Delta_{S^2}$ (order $2$) has primed zeta value $\zeta'_{P_1}(0)=\zeta_{\mathrm{primed}}(-\Delta)(0)=\chi/6-1=-2/3$ (imported archived heat-kernel value). Under $g_\lambda=\lambda^2g$ it scales as $\lambda^{-2}$, so its primed determinant scales as $\lambda^{-2(-2/3)}=\lambda^{4/3}$. Thus the order-$1$ conformal fractional operator $P_{1/2}$ and the order-$2$ local operator $P_1$ have different sign and magnitude of the constant-Weyl anomaly, as expected from their different orders and zero-mode structures. The exact fractional determinant (4.3) is the new closed-form result.

**Remark 4.2 (flat torus vs. sphere).** On a flat two-torus $(T^2,g_{\tau,A})$ with metric $g_{\tau,A}=\frac{A}{4\pi^2 y}|d\sigma^1+\tau d\sigma^2|^2$, the conformal fractional Laplacian of order $2s$ has constant (zero) local curvature data and coincides with the spectral fractional Laplacian $(-\Delta_{g_{\tau,A}})^s$. Its primed determinant is the archived exact formula
$\det'(A_{g_{\tau,A}}^s)=(A\,y\,|\eta(\tau)|^4)^s$ and its modular anomaly is the archived raw/full anomaly (`swarm_smy4zfn80_m5`). Thus all of the curvature-sensitive anomaly computed in Theorem 3 is specific to the sphere; on the flat torus no new independent conformal anomaly arises beyond the archived modular one.

---

## 5. Comparison with the spectral fractional Laplacian on $S^2$

Let
$$B:=(-\Delta_{S^2})^{1/2},$$
the spectral fractional square root of the round Laplacian. Its spectrum is
$$\mu_0=0\quad(\text{constants, multiplicity }1),\qquad
 \mu_k=\sqrt{k(k+1)}\quad(k\ge1,\ \operatorname{mult}=2k+1).$$
We denote primed quantities by excluding the simple zero mode $k=0$ of $B$.

### Theorem 4
**(a) Ordering and exact square relation.** $B^2=-\Delta_{S^2}$ and
$$P^2-B^2=\frac14\,\mathrm{Id}. \tag{5.1}$$
For every $k\ge0$, with $\lambda_k=k+\frac12$ and $\mu_k=\sqrt{k(k+1)}$ (so $\mu_0=0$),
$$\lambda_k>\mu_k,\qquad
 \lambda_k-\mu_k=\frac{1}{4(\lambda_k+\mu_k)}>0. \tag{5.2}$$
Hence $P>B\ge0$ as quadratic forms; the eigenvalue gap decays as $\lambda_k-\mu_k\sim(8k)^{-1}$.

**(b) Zeta functions and heat coefficients.** Define
$$\zeta_L(u):=\sum_{k=1}^{\infty}(2k+1)\,[k(k+1)]^{-u},\qquad \operatorname{Re}u>1. \tag{5.3}$$
Then, with meromorphic continuation,
$$\zeta_B(w)=\zeta_L(w/2),\qquad
 \zeta_B(0)=\zeta_L(0)=-\frac23, \tag{5.4}$$
and $\zeta_B$ has a simple pole at $w=2$ with residue $2$, the same residue as $\zeta_P$. Thus $P$ and $B$ have the same principal symbol/leading heat coefficient ($2/t^2$) but different $\zeta(0)$:
$$\zeta_P(0)-\zeta_B(0)=\frac1{12}+\frac23=\frac34. \tag{5.5}$$

**(c) Determinant-level Weyl-anomaly mismatch.** Under $g_\lambda=\lambda^2g$,
$$B^{g_\lambda}=\lambda^{-1}B^g,\qquad
 \zeta_{B^{g_\lambda}}(w)=\lambda^{w}\zeta_B(w), \tag{5.6}$$
and because $\zeta_B(0)=-2/3$,
$$\det\nolimits_\zeta' B^{g_\lambda}
 =\lambda^{2/3}\det\nolimits_\zeta' B^{g}
 =\left(\frac{A_\lambda}{4\pi}\right)^{1/3}\det\nolimits_\zeta' B^{g}. \tag{5.7}$$
Consequently the ratio of the two zeta determinants obeys
$$\boxed{\ \frac{\det_\zeta P_{1/2}^{g_\lambda}}{\det_\zeta' B^{g_\lambda}}
 =\lambda^{-3/4}\,
  \frac{\det_\zeta P_{1/2}^{g}}{\det_\zeta' B^{g}}
 =\left(\frac{A_\lambda}{4\pi}\right)^{-3/8}
  \frac{\det_\zeta P_{1/2}^{g}}{\det_\zeta' B^{g}}\ }. \tag{5.8}$$
In particular no $\lambda$-independent (or $A_\lambda$-independent) multiplicative constant can make the two determinants agree on all round spheres. This is a determinant-level obstruction to replacing $P_{1/2}$ by the spectral power $B$: the two operators already have inequivalent constant-Weyl anomalies.

**(d) Exact value of $\det'_\zeta B$.** With the convergent representation of Lemma 5.1 below,
$$\zeta_L'(0)=2\log A_G+\frac{\gamma}{2}-\frac76-\frac76\log2
 +\sum_{j=2}^{\infty}\frac{2}{j\,4^j}\,
   \zeta_H\!\left(2j-1,\frac32\right)
 \approx -1.161684574801803717, \tag{5.9}$$
so
$$\det\nolimits_\zeta' B=\exp\!\left(-\frac12\zeta_L'(0)\right)
 \approx 1.787543422146490427, \tag{5.10}$$
and
$$\frac{\det_\zeta P_{1/2}^{S^2}}{\det_\zeta' B}
 =\frac{2^{1/12}e^{1/12}/A_G}{\exp(-\frac12\zeta_L'(0))}
 \approx 0.502328411982232131. \tag{5.11}$$

**Proof of (a),(b),(c) before Lemma 5.1.**
(a) $B^2=-\Delta$ because $B=(-\Delta)^{1/2}$ is the positive spectral square root, and $P^2=-\Delta+\frac14$ by Theorem 1(a); hence (5.1). On the $k$-th eigenspace, $\lambda_k^2-\mu_k^2=\frac14$, and since both are nonnegative, $(\lambda_k-\mu_k)(\lambda_k+\mu_k)=\frac14$, giving (5.2); in particular $\lambda_k>\mu_k$ for every $k\ge0$.
(b) For $\operatorname{Re}w>2$,
$$\zeta_B(w)=\sum_{k\ge1}(2k+1)\bigl(\sqrt{k(k+1)}\bigr)^{-w}
 =\sum_{k\ge1}(2k+1)[k(k+1)]^{-w/2}=\zeta_L(w/2).$$
The value $\zeta_L(0)=-2/3$ and the residue follow from the analytic continuation in Lemma 5.1 (or from the archived heat-kernel constant $\chi/6-1=-2/3$ on $S^2$ since $B^2=-\Delta$ and $\zeta_B(0)=\zeta_{-\Delta,\mathrm{primed}}(0)$). For the residue, the large-$k$ behaviour $(2k+1)[k(k+1)]^{-u}\sim2k^{1-2u}$ gives $\zeta_L(u)\sim 1/(u-1)$; hence $\zeta_L(w/2)\sim2/(w-2)$, residue $2$. The same residue $2$ for $\zeta_P$ is Theorem 1(c).
(c) Since $-\Delta_{g_\lambda}=\lambda^{-2}(-\Delta_g)$ and $B$ is its positive square root, $B^{g_\lambda}=\lambda^{-1}B^g$; therefore (5.6) holds and differentiating at $w=0$ gives, using $\zeta_B(0)=-2/3$,
$\log\det'_\zeta B^{g_\lambda}=-\log\lambda\cdot(-2/3)+\log\det'_\zeta B^g
 =\frac23\log\lambda+\log\det'_\zeta B^g$, i.e. (5.7). Dividing (4.3) by (5.7) gives (5.8). $\square$

### Lemma 5.1 (analytic continuation of $\zeta_L$ and derivatives at $0$)
For $\operatorname{Re}w>1$,
$$\zeta_L(w)=2\sum_{j=0}^{\infty}\frac{(w)_j}{j!\,4^j}\,
 \zeta_H\!\left(2w+2j-1,\frac32\right), \tag{5.12}$$
where $(w)_j=\Gamma(w+j)/\Gamma(w)$ is the rising factorial. The right-hand side continues meromorphically to $\{\operatorname{Re}w>-\frac14\}$ (in particular it is holomorphic at $w=0$: the apparent pole of the $j=1$ Hurwitz-zeta factor is cancelled by $(w)_1=w$), and
$$\zeta_L(0)=-\frac23, \tag{5.13}$$
$$\zeta_L'(0)=2\log A_G+\frac{\gamma}{2}-\frac76-\frac76\log2
 +\sum_{j=2}^{\infty}\frac{2}{j\,4^j}\,
   \zeta_H\!\left(2j-1,\frac32\right). \tag{5.14}$$

**Proof.** Put $n=k+\frac12$ for $k\ge1$. Then $n\ge3/2$ and
$k(k+1)=n^2-\frac14=n^2(1-\frac{1}{4n^2})$ with $0<\frac{1}{4n^2}\le\frac19$. For $\operatorname{Re}w>1$, the binomial series
$$\left(1-\frac{1}{4n^2}\right)^{-w}
 =\sum_{j=0}^{\infty}\frac{(w)_j}{j!\,4^j}\,n^{-2j}$$
converges absolutely, and summing against $2n\cdot n^{-2w}$ is justified by absolute convergence (for $w$ in a compact subset of $\operatorname{Re}w>1$, the sum over $j$ is bounded by the convergent series defining $(1-\frac{1}{4n^2})^{-\operatorname{Re}w}$). Since $2k+1=2n$,
$$\zeta_L(w)=2\sum_{j=0}^{\infty}\frac{(w)_j}{j!\,4^j}
 \sum_{k=1}^{\infty}\Bigl(k+\frac12\Bigr)^{-(2w+2j-1)}
 =2\sum_{j=0}^{\infty}\frac{(w)_j}{j!\,4^j}\,
 \zeta_H\!\left(2w+2j-1,\frac32\right).$$
For $j\ge2$ and $|w|\le\delta<\frac14$, $(w)_j/j!=\Gamma(w+j)/(\Gamma(w)\Gamma(j+1))=O(|w|\,j^{-1/2})$ uniformly, while
$\zeta_H(2w+2j-1,\frac32)=O((3/2)^{-(2j-1)})$ as $j\to\infty$ (dominated by the $k=1$ term of the Hurwitz series). Hence the $j\ge2$ tail converges uniformly with its derivative near $w=0$. The $j=0$ term $2\zeta_H(2w-1,\frac32)$ is regular at $w=0$, with value $2\zeta_H(-1,\frac32)=-11/12$. The $j=1$ term is
$$T_1(w)=2\,\frac{w}{1!\,4}\,\zeta_H(2w+1,\tfrac32)
 =\frac{w}{2}\,\zeta_H(1+2w,\tfrac32).$$
Using $\zeta_H(1+\varepsilon,\frac32)=\frac1\varepsilon-\psi(\frac32)+O(\varepsilon)$ with $\varepsilon=2w$,
$$T_1(w)=\frac{w}{2}\left(\frac1{2w}-\psi(\tfrac32)+O(w)\right)
 =\frac14-\frac{w}{2}\psi(\tfrac32)+O(w^2).$$
The terms $j\ge2$ vanish at $w=0$. Therefore
$$\zeta_L(0)=2\zeta_H(-1,\tfrac32)+\frac14
 =2\left(-\frac{11}{24}\right)+\frac14
 =-\frac{11}{12}+\frac3{12}=-\frac23.$$
Differentiation at $w=0$ gives:
- from $j=0$: $4\zeta_H'(-1,\frac32)$. Since $\zeta_H(s,\frac32)=(2^s-1)\zeta(s)-2^s$,
  $$\zeta_H'(-1,\tfrac32)=\frac{\log2}{2}\zeta(-1)-\frac12\zeta'(-1)-\frac{\log2}{2}
   =-\frac{\log2}{24}-\frac12\left(\frac1{12}-\log A_G\right)-\frac{\log2}{2},$$
  so $4\zeta_H'(-1,\frac32)=2\log A_G-\frac16-\frac{13}{6}\log2$;
- from $j=1$: $-\frac12\psi(\frac32)=-1+\frac{\gamma}{2}+\log2$;
- from $j\ge2$: $\sum_{j\ge2}\frac{2}{j\,4^j}\zeta_H(2j-1,\frac32)$.

Adding the three contributions gives (5.14). $\square$

**Remark 5.2 (why the ratio in (5.8) is nonconstant).** The pole residues of $\zeta_P$ and $\zeta_B$ at $w=2$ agree, so the leading heat coefficients and the leading small-$t$ behaviour of $K_P$ and the primed heat trace of $B$ agree. The difference is in the constant term of the (primed) heat trace, $\zeta_P(0)=+1/12$ versus $\zeta_B(0)=-2/3$, equivalently in the $O(t^0)$ heat coefficient; this makes the constant-Weyl anomaly and therefore the area dependence of the determinant different. Numerically, at the unit sphere the two determinants differ by the factor $0.5023\ldots$, but the mismatch cannot be absorbed into a constant because its area dependence is $A^{-3/8}$.

---

## 6. Positivity, unitarity, and the critical-dimension obstruction

### Proposition 6
**(a) Integer order and kernel dimension.** For every integer $m\ge1$ and every $k\ge0$,
$$\lambda_k(m)=\frac{\Gamma(k+m+1)}{\Gamma(k-m+1)}
 =\prod_{j=0}^{m-1}\bigl(k(k+1)-j(j+1)\bigr)
 =\prod_{j=0}^{m-1}(k-j)(k+1+j), \tag{6.1}$$
with the convention that the product vanishes when one factor vanishes (equivalently $1/\Gamma=0$). Consequently, as operators on $S^2$,
$$P_m^{S^2}=\prod_{j=0}^{m-1}\bigl(-\Delta_{S^2}-j(j+1)\bigr), \tag{6.2}$$
and
$$\ker P_m^{S^2}=\bigoplus_{j=0}^{m-1}\mathcal H_j,\qquad
 \dim\ker P_m^{S^2}=\sum_{j=0}^{m-1}(2j+1)=m^2. \tag{6.3}$$
On the orthogonal complement of the kernel, $P_m^{S^2}$ is strictly positive. In particular:
- $m=1$: $P_1=-\Delta$ has a $1$-dimensional kernel (constants);
- $m=2$: $P_2=(-\Delta)(-\Delta-2)$ has kernel $\mathcal H_0\oplus\mathcal H_1$ of dimension $1+3=4$, and is not invertible; the Gaussian integral $\int e^{-\frac12\langle\varphi,P_2\varphi\rangle}\,d\varphi$ diverges along the kernel and the unprimed zeta determinant is singular (one must remove the $4$ zero modes to define a primed determinant).
- For every $m\ge2$, order $2m>d=2$ is supercritical; the non-existence of local GJMS operators of order $2k>d$ for even $d$ (Dowker 2011; archived `m5` §1.1) is reflected here in the growing kernel $\dim=m^2$.

**(b) Noninteger orders $1<s<2$.** The constant-mode eigenvalue is
$$\lambda_0(s)=\frac{\Gamma(1+s)}{\Gamma(1-s)}<0\qquad(1<s<2), \tag{6.4}$$
while $\lambda_k(s)>0$ for all $k\ge1$. Explicitly,
$$\lambda_0(3/2)=\frac{\Gamma(5/2)}{\Gamma(-1/2)}=-\frac38. \tag{6.5}$$
Hence $P_s^{S^2}$ has exactly one negative eigenvalue for $1<s<2$; it is not a positive kinetic operator and the constant-mode Gaussian factor has a wrong-sign quadratic form. The boundary conformal dimension $\Delta=d/2-s=1-s$ is negative for $s>1$, violating the $2d$ scalar unitarity bound $\Delta\ge(d-2)/2=0$.

**(c) The allowed window at $s=1/2$.** For $0<s<1$ all $\lambda_k(s)>0$; at $s=1/2$, $\lambda_k=k+\frac12>0$ and $\Delta=1/2\ge0$. Thus $s=1/2$ lies strictly inside both the positivity window and the unitarity window, and Theorems 1–3 apply without obstruction.

**Proof.**
(a) From (1.1) and the gamma functional equation, for $k\ge m$,
$$\lambda_k(m)=\frac{\Gamma(k+m+1)}{\Gamma(k-m+1)}
 =\prod_{r=0}^{2m-1}(k-m+1+r)
 =\prod_{j=0}^{m-1}(k-j)(k+1+j).$$
This recovers the $d=2$ case of the imported Branson factorization; the product form is convenient for the kernel count. For $0\le k<m$, the denominator $\Gamma(k-m+1)$ is at a nonpositive integer and $1/\Gamma(k-m+1)=0$, while the product contains the factor $k-j=0$ at $j=k$; both sides vanish. Identifying $k(k+1)$ with the eigenvalue of $-\Delta$ on $\mathcal H_k$ gives (6.2) on each spherical harmonic space: both $P_m$ and the product in (6.2) are diagonal in the basis $\{Y_k\}$ with the same eigenvalue on $\mathcal H_k$, and the product is a polynomial in $-\Delta$. A product $\prod_{j=0}^{m-1}(k(k+1)-j(j+1))$ vanishes exactly when $k(k+1)=j(j+1)$ for some $0\le j\le m-1$; since $k,j\ge0$ and $k(k+1)$ is strictly increasing, this means $k=j\in\{0,\dots,m-1\}$. The dimension is $\sum_{j=0}^{m-1}(2j+1)=m^2$. For $k\ge m$, all factors $k(k+1)-j(j+1)>0$.
(b) For $1<s<2$, $\Gamma(1+s)>0$ while $1-s\in(-1,0)$, where $\Gamma$ is negative; hence (6.4). For $k\ge1$ and $1<s<2$, the denominator argument satisfies $k+1-s>k-1\ge0$ (strictly positive even at $k=1$ because $2-s>0$), while the numerator argument $k+1+s>0$; hence $\lambda_k(s)>0$ for all $k\ge1$. The special value (6.5) follows from $\Gamma(5/2)=3\sqrt\pi/4$ and $\Gamma(-1/2)=-2\sqrt\pi$, giving $-3/8$.
(c) For $0<s<1$, the archived positivity strip gives $\lambda_k(s)>0$ for all $k$; at $s=1/2$, Theorem 1 gives the explicit values and $\Delta=1-s=1/2$. $\square$

**Remark 6.1 (consistency at $m=1$).** At $m=1$, (6.2) gives $P_1=-\Delta$, with $\lambda_0(1)=0$ and $\lambda_k(1)=k(k+1)$; the primed heat-kernel constant is $\zeta_{\mathrm{primed}}(0)=\chi/6-1=-2/3$ on $S^2$, matching the value of $\zeta_B(0)$ in Theorem 4 because $B^2=-\Delta$ and the nonzero spectra agree up to the square-root reparametrization $u=w/2$.

---

## 7. Verification

`verify.py` uses `mpmath` at fixed precision (`mp.dps = 60`) and `sympy` for exact series checks, with fixed finite loops and fixed summation ranges. It checks:

1. **Spectrum and square.** $\Gamma(k+\frac32)/\Gamma(k+\frac12)=k+\frac12$ and $(k+\frac12)^2=k(k+1)+\frac14$ for $k=0,\dots,200$; $P^2=-\Delta+\frac14$.
2. **Heat trace.** Exact identity $K_P(t)=\frac12\operatorname{csch}(t/2)\coth(t/2)$ against direct summation at four $t$ values; symbolic small-$t$ expansion $2t^{-2}+1/12-7t^2/960+O(t^4)$ via `sympy`; numerical check of the $1/12$ constant term at small $t$.
3. **Zeta function.** $\zeta_P(w)=2\zeta_H(w-1,1/2)=2(2^{w-1}-1)\zeta(w-1)$ at $w=3,4,5$ against direct summation; $\zeta_P(0)=1/12$; residue at $w=2$ equal to $2$; derivative $\zeta_P'(0)=\log A_G-(1+\log2)/12$.
4. **Determinant.** $\det_\zeta P=2^{1/12}e^{1/12}/A_G$ against $\exp(-\zeta_P'(0))$; $\det_\zeta(P^2)=(\det_\zeta P)^2=2^{1/6}e^{1/6}/A_G^2$.
5. **Weyl scaling.** $\zeta_{P^{g_\lambda}}(w)=\lambda^w\zeta_P(w)$ for $\lambda=2,3,5$ and $w=3,4$; $\det P^{g_\lambda}=\lambda^{-1/12}\det P$; area law $(A/4\pi)^{-1/24}$; one-loop partition weight $\lambda^{1/24}$.
6. **Comparison.** $\lambda_k>\mu_k$ and $(\lambda_k-\mu_k)(\lambda_k+\mu_k)=1/4$ for $k=0,\dots,200$; $\zeta_L(w)$ series identity at $w=1.5,2$; analytic continuation giving $\zeta_L(0)=-2/3$ and $\zeta_B(0)=-2/3$; an independent Richardson-extrapolated heat-trace check that $K_B(t)-2/t^2\to-2/3$; $\zeta_B$ pole residue $2$; exact series (5.14) against numerical derivative of the analytic continuation; $\det'_\zeta B\approx1.787543422146490427$; ratio $\det P/\det'B\approx0.502328411982232131$; Weyl weights $\lambda^{-1/12}$ vs $\lambda^{2/3}$ and ratio $\lambda^{-3/4}$.
7. **Critical dimension and positivity.** Integer-order product formula (6.1) for $m=1,\dots,6$ and $k=0,\dots,20$; kernel dimension $m^2$ for $m=1,\dots,10$; $P_2=(-\Delta)(-\Delta-2)$ eigenvalues $24,120,\dots$ at $k=2,3,\dots$; $\lambda_0(3/2)=-3/8$ and $\lambda_k(3/2)>0$ for $k\ge1$; $\lambda_0(s)<0$ for sampled $s\in(1,2)$ and $\lambda_k(1/2)>0$.

The saved output is in `verify_output.txt` and ends with `ALL CHECKS PASSED`.

---

## 8. What is new, what is imported, and what is not claimed

**New in this report.**
1. The exact heat trace $K_P(t)=\frac12\operatorname{csch}(t/2)\coth(t/2)$ and zeta function $\zeta_P(w)=2(2^{w-1}-1)\zeta(w-1)$ for $P_{1/2}^{S^2}$ (Theorem 1).
2. The closed-form zeta determinant $\det_\zeta P_{1/2}^{S^2}=2^{1/12}e^{1/12}/A_G$ (Theorem 2).
3. The exact constant-Weyl anomaly and area law for the zeta determinant, including the sign and coefficient $\zeta_P(0)=1/12$ (Theorem 3).
4. The determinant-level no-go comparing $P_{1/2}$ with $B=(-\Delta)^{1/2}$: same pole residue but $\zeta(0)$ differing by $3/4$, causing a relative Weyl weight $A^{-3/8}$ that no constant normalization can cancel (Theorem 4).
5. The explicit convergent Hurwitz-zeta representation of $\zeta_L'(0)$ and the numerical value of $\det'_\zeta B$ (Lemma 5.1 and Theorem 4(d)).
6. The explicit kernel dimension $m^2$ (with the supercritical $m=2$ four-dimensional kernel) obtained from the imported Branson factorization, and the exact negative eigenvalue $-3/8$ at $s=3/2$ (Proposition 6).

**Imported or archived.**
- Definition, spectrum (1.1), positivity strip, conformal covariance (1.2), and Branson factorization (6.2) of $P_s^{S^d}$; the archived no-go for spectral powers $(-\Delta_{S^d})^s$ (archived `swarm_smy45encj_m5`; Branson 1995, Graham–Zworski 2003).
- The heat-kernel constant $\zeta_{\mathrm{primed}}(0)=\chi/6-1$ (archived `swarm_smy45encj_m4`); used only as a cross-check and for contrast in Remark 4.1 and Remark 6.1.
- Classical special values $\zeta(-1)$, $\zeta'(-1)=1/12-\log A_G$, Hurwitz zeta identities, $\psi(3/2)=2-\gamma-2\log2$, and the zeta-determinant definition (DLMF; Glaisher).
- The non-existence of supercritical GJMS operators of order $2k>d$ for even $d$ (Dowker 2011, arXiv:1010.0566) is quoted as context; Proposition 6 proves the round-sphere kernel statement directly from (1.1).

**Not claimed.**
- No claim is made about full local conformal anomalies for nonconstant conformal factors (we compute the exact constant-Weyl/homothety anomaly and the area law in the round conformal class); no claim about interacting fractional theories or about a physical fractional string.
- No claim of first publication is made; the determinant formula is an exact mathematical statement checked against its zeta-function derivation and numerics, and prior work on integer GJMS determinants on spheres (Dowker) and fractional Laplacians on spheres is acknowledged.
- The flat-torus modular anomaly of the spectral fractional worldsheet is archived (`swarm_smy4zfn80_m5`) and is not re-derived here; on a flat torus the conformal fractional operator of order $2s$ coincides with the spectral fractional one, so the new sphere-specific effect is the curvature/zero-mode anomaly computed above.
