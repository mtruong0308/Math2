# Fractional Kaluza--Klein circle: exact tower, one-loop vacuum energy, and sharp thresholds

**Member:** `m7` — **swarm:** `smy59k4c7` — **direction:** `d1` (fractional spectral KK tower on the internal circle).
**Date:** 27 December 2026.
**Status:** complete proofs of Propositions 1--2 and Theorems 1--3 below, with explicit constants and a deterministic verification in `verify.py` (saved output `verify_output.txt`, ending in `ALL CHECKS PASSED`, 207 checks). Archived statements used as inputs are identified in §8 and separated in `sources.md`. No literature-priority claim is made.

---

## 0. Result in one page

Let $s>0$ and let $S^1_R=\mathbb R/(2\pi R\mathbb Z)$ be the circle of circumference $2\pi R$. Let
$$A_s:=\kappa^{2-2s}\,(-\Delta_{S^1_R})^s$$
be the spectral fractional power of the nonnegative circle Laplacian, where $\kappa>0$ is a mass scale. Its nonzero eigenvalues are $(|n|/\rho)^{2s}$, $n\in\mathbb Z\setminus\{0\}$, with the effective radius parameter
$$\rho:=R\,\kappa^{(s-1)/s}>0.$$
Equivalently, the theorem below may be read as the purely spectral statement for the family with eigenvalues $(|n|/R)^{2s}$, with $R$ denoting $\rho$; at $s=1$ one has $\rho=R$ and $A_1$ is the ordinary circle Laplacian. The associated 5D free real-scalar KK tower on $\mathbb M^{3,1}\times S^1_R$ has 4D masses $m_n=(|n|/\rho)^s$ (each nonzero mass twice).

The new results of this report are:

1. **Tower data (Proposition 1).** The nonzero masses are $m_n=(|n|/R)^s$, each with multiplicity two; the mass gap is $R^{-s}$; the counting function is $N_s(E)=2\lfloor R E^{1/s}\rfloor\sim 2R E^{1/s}$; the level spacing of distinct masses tends to $0$ for $0<s<1$, equals $R^{-1}$ for $s=1$, and tends to $+\infty$ for $s>1$; and the sharp Schatten threshold is $(I+A_s)^{-p}\in\mathcal S_q\iff p>1/(2sq)$.

2. **Five-dimensional tower zeta and a sharp regularity threshold (Theorem 1).**
   For $\operatorname{Re}w>\tfrac32+\tfrac{1}{2s}$ define
   $$\mathcal Z_s(w):=\sum_{n\in\mathbb Z\setminus\{0\}}\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\,\bigl(k^2+m_n^2\bigr)^{-w}.$$
   Then
   $$\mathcal Z_s(w)=\frac{\Gamma(w-\tfrac32)}{(4\pi)^{3/2}\Gamma(w)}\,2\,R^{-s(3-2w)}\zeta\bigl(s(2w-3)\bigr),$$
   with meromorphic continuation to $\mathbb C$. At the physical point $w=-\tfrac12$, $\mathcal Z_s$ is regular **if and only if**
   $$\zeta(-4s)=0\quad\Longleftrightarrow\quad s\in\tfrac12\mathbb N=\{ \tfrac12,1,\tfrac32,2,\dots\}.$$
   Otherwise it has a simple pole with residue $-\,R^{-4s}\zeta(-4s)/(16\pi^2)$.

3. **Four-dimensional one-loop KK vacuum energy and scale independence (Theorem 2).**
   In the $\overline{\mathrm{MS}}$ scheme at scale $\mu$ the zeta-regularized one-loop potential of the tower is
   $$\boxed{\ V_s(\mu)=\frac{R^{-4s}}{64\pi^2}\Bigl[-4s\,\zeta'(-4s)-\bigl(3+4\ln(\mu R^s)\bigr)\zeta(-4s)\Bigr]\ }$$
   and
   $$\frac{\partial V_s(\mu)}{\partial\ln\mu}=-\frac{R^{-4s}}{16\pi^2}\zeta(-4s).$$
   Hence $V_s(\mu)$ is independent of the renormalization scale $\mu$ **if and only if $s\in\tfrac12\mathbb N$**; this is the same sharp set as the regularity set in Theorem 1. At those orders, with $s=k/2$, $k\in\mathbb N$,
   $$\boxed{\ V_{k/2}=\frac{(-1)^{k+1}\,k\,(2k)!\,\zeta(2k+1)}{2^{2k+6}\pi^{2k+2}R^{2k}}\ }$$
   and both the 5D and 4D prescriptions agree. The sign is $(-1)^{k+1}$. Consequently $V_s(R^{-s})$ changes sign between every two consecutive half-integers and has at least one zero in each interval $\bigl(\tfrac k2,\tfrac{k+1}{2}\bigr)$, $k\ge1$.

4. **Antiperiodic twist (Theorem 3).**
   For the twisted operator with antiperiodic internal modes, eigenvalues $(|n+\tfrac12|/R)^{2s}$, the same renormalization-scale criterion holds, the zeta determinant is $4^s$ (independent of $R$), and at $s=k/2$
   $$V^{\mathrm{tw}}_{k/2}=\bigl(2^{-2k}-1\bigr)V_{k/2}
   =(-1)^k\bigl(1-2^{-2k}\bigr)\frac{k\,(2k)!\,\zeta(2k+1)}{2^{2k+6}\pi^{2k+2}R^{2k}}.$$

5. **Checks against archived values.**
   At $s=1$ the periodic formula gives $V_1=-3\zeta(5)/(64\pi^6R^4)$ and the antiperiodic one gives $V_1^{\mathrm{tw}}=+45\zeta(5)/(1024\pi^6R^4)$ with $V_1^{\mathrm{tw}}/V_1=-15/16$, in exact agreement with the archived 5D KK Casimir computation of `results/kk_findings/d4_witten_bubble/`. At $s=\tfrac12$ one gets $V_{1/2}=+\zeta(3)/(128\pi^4R^2)>0$, showing the sign change relative to $s=1$.

The spectral zeta function of $A_s$, its zeta determinant, and the small-$t$ heat-trace expansion are already present in the archive (in equivalent normalization); we use them as inputs and do not claim them as new (see §2 and §8).

---

## 1. Setting, conventions, and the fractional KK tower

### 1.1 The fractional circle operator

Let $R>0$ and $S^1_R=\mathbb R/(2\pi R\mathbb Z)$ with measure $d\theta$. The orthonormal Fourier basis is $e_n(\theta)=(2\pi R)^{-1/2}e^{in\theta/R}$, $n\in\mathbb Z$, and
$$-\Delta_{S^1_R}e_n=\frac{n^2}{R^2}e_n.$$
For $s>0$ the spectral fractional power is defined by the spectral theorem:
$$(-\Delta_{S^1_R})^s e_n=\Bigl(\frac{|n|}{R}\Bigr)^{2s}e_n,\qquad
\operatorname{dom}\bigl((-\Delta_{S^1_R})^s\bigr)=H^{2s}(S^1_R).$$
In the 5D KK application we use $A_s=\kappa^{2-2s}(-\Delta_{S^1_R})^s$ with $\kappa>0$ a mass scale. Since
$$\kappa^{2-2s}\Bigl(\frac{|n|}{R}\Bigr)^{2s}=\Bigl(\frac{|n|}{\rho}\Bigr)^{2s},
\qquad \rho:=R\,\kappa^{(s-1)/s},$$
and $\rho$ has mass dimension $-1/s$ (so $\rho^{-s}$ has mass dimension $1$), all formulas below involve only the invariant combinations $R^{-4s}$, $\mu R^s$ and the effective parameter $R$ (standing for $\rho$). For $s=1$, $\rho=R$ and $\kappa$ cancels.

**Remark 1.1 (dimensional bookkeeping).** For $s\ne1$ the operator $(-\Delta)^s$ has order $2s$, so the factor $\kappa^{2-2s}$ is necessary to give $A_s$ the canonical dimension $2$ of a 4D mass-squared operator. Equivalently, one may treat $R$ as a purely spectral parameter and read all formulas with $R=\rho$; we do this henceforth.

### 1.2 The KK tower

For a free real 5D scalar with internal operator $A_s$, the 4D KK modes have masses $m_n^2=\kappa^{2-2s}(|n|/R)^{2s}=(|n|/\rho)^{2s}$. From now on we write $R$ for the effective parameter $\rho$ (as announced in §0 and Remark 1.1), so
$$m_n=\Bigl(\frac{|n|}{R}\Bigr)^s,\qquad n\in\mathbb Z,$$
with $m_0=0$ (one massless 4D zero mode) and $m_{-n}=m_n$ for $n\ne0$.

**Proposition 1 (tower data).** Let $s>0$, $R>0$.

1. The distinct nonzero masses are $m_n=(n/R)^s$, $n\in\mathbb N$, each of multiplicity $2$; the zero mode $m_0=0$ is simple.
2. The mass gap of the nonzero tower is
   $$\Delta_s:=m_1=R^{-s}.$$
3. For $E\ge0$ the number of nonzero modes with mass at most $E$ is
   $$N_s(E)=\#\{n\in\mathbb Z\setminus\{0\}:m_n\le E\}=2\left\lfloor R\,E^{1/s}\right\rfloor,$$
   hence $N_s(E)=2R\,E^{1/s}+O(1)$ as $E\to\infty$.
4. The spacing of consecutive distinct masses obeys
   $$m_{n+1}-m_n=R^{-s}\bigl((n+1)^s-n^s\bigr)\sim sR^{-s}n^{s-1},$$
   so its limit as $n\to\infty$ is $0$ for $0<s<1$, equals $R^{-1}$ for $s=1$, and is $+\infty$ for $s>1$.
5. The effective spectral dimension extracted from the heat trace is $d_s=1/s$ (see Proposition 2(3)).
6. **Sharp Schatten threshold.** For $p>0$ and $q\ge1$, the operator $(I+A_s)^{-p}$ belongs to the Schatten class $\mathcal S_q$ if and only if
   $$p>\frac{1}{2sq}.$$
   In particular $(I+A_s)^{-p}$ is trace class iff $p>1/(2s)$ and Hilbert--Schmidt iff $p>1/(4s)$; the bounds are sharp.

*Proof.* Items 1 and 2 are immediate from the spectrum. For item 3, $m_n\le E$ is equivalent to $|n|\le R E^{1/s}$, giving $2\lfloor R E^{1/s}\rfloor$. Item 4 follows from the mean-value theorem. Item 5 is immediate from the heat-trace leading term stated in Proposition 2(3) below: $K_s(t)\sim A t^{-1/(2s)}$ implies $\lim_{t\downarrow0}2\ln K_s(t)/\ln(1/t)=1/s$. For item 6, the eigenvalues of $(I+A_s)^{-p}$ are $1$ on the constant mode and $(1+(n/R)^{2s})^{-p}$ with multiplicity $2$ on $\pm n$. Thus
$$\|(I+A_s)^{-p}\|_{\mathcal S_q}^q=1+2\sum_{n\ge1}\bigl(1+(n/R)^{2s}\bigr)^{-pq},$$
whose summand is asymptotic to $R^{2spq}n^{-2spq}$. The series converges iff $2spq>1$; at $2spq=1$ it diverges harmonically, so the bound is sharp. $\square$

---

## 2. Spectral zeta, determinant, and heat trace (archived inputs in normalization)

**Proposition 2 (spectral zeta and heat trace of $A_s$).** Let $s>0$, $R>0$.

1. For $\operatorname{Re}z>1/(2s)$,
   $$\zeta_s(z):=\sum_{n\in\mathbb Z\setminus\{0\}}\Bigl[\Bigl(\frac{|n|}{R}\Bigr)^{2s}\Bigr]^{-z}
   =2R^{2sz}\zeta(2sz).$$
   The right-hand side gives the meromorphic continuation to $\mathbb C$. Its only pole is a simple pole at $z=1/(2s)$ with residue $R/s$.
2. $\zeta_s(0)=-1$ and, for $k\in\mathbb N$,
   $$\zeta_s(-k)=2R^{-2sk}\zeta(-2sk),\qquad
   \zeta_s'(0)=-2s\ln(2\pi R).$$
   Hence
   $$\det{}'(A_s):=\exp\bigl(-\zeta_s'(0)\bigr)=(2\pi R)^{2s}.$$
3. For every integer $N\ge1$, as $t\downarrow0$,
   $$K_s(t):=\operatorname{Tr}e^{-tA_s}
   =\frac{R\,\Gamma(1/(2s))}{s}\,t^{-1/(2s)}
   +2\sum_{k=1}^{N}\frac{(-1)^k}{k!}R^{-2sk}\zeta(-2sk)\,t^k
   +O\!\left(t^{N+\frac12}\right).$$
   In particular the constant term vanishes, and $K_s(t)\sim \frac{R\,\Gamma(1/(2s))}{s}t^{-1/(2s)}$; the effective spectral dimension is $d_s=1/s$.
4. For $s=1$ all terms $k\ge1$ vanish because $\zeta(-2k)=0$, and the leading term is $R\sqrt{\pi}\,t^{-1/2}$, the usual circle heat trace.

*Proof and provenance.* Formula (1) is the special case $\Gamma=S^1_R$ of archived Theorem 2.1 of `swarm_smy4yer44_m1` (there $\zeta_{\Gamma,s}(z)=\zeta_\Gamma(sz)$ and, for the circle of length $2\pi R$, $\zeta_\Gamma(w)=2R^{2w}\zeta(2w)$); for $s=1$ it is the standard archimedean circle zeta $2R^{2s}\zeta(2s)$ already recorded in the p-adic KK archive. The values at $0$ and non-positive integers follow immediately from the Riemann zeta values $\zeta(0)=-\tfrac12$ and the definition; the derivative gives (2), which is also the circle case of the archived metric-graph determinant scaling $\det'(\Delta_\Gamma^s)=(\det'\Delta_\Gamma)^s$ with $\det'\Delta_{S^1_R}=(2\pi R)^2$. The heat-trace expansion (3) is archived Lemma 4.1 of `swarm_smy53zv3c_m5` for $R=1$ and $0<s<1$; the scaling $K_s(t;R)=K_s(t/R^{2s};1)$ gives the displayed $R$-factors, and the same Mellin proof (shift the contour of $\frac1{2\pi i}\int\Gamma(z)\zeta_s(z)t^{-z}dz$ to $\operatorname{Re}z=-N-\frac12$) extends verbatim to all $s>0$. $\square$

**Remark 2.1.** Proposition 2 is included to fix normalization and to make the paper self-contained. Except for the explicit $R$-scaling and the convenience of the formulas, these spectral facts are not new (see §8 and `sources.md`).

---

## 3. The five-dimensional tower zeta and the sharp regularity threshold

Let $m_n=(|n|/R)^s$ be the KK masses of §1. Define the 5D tower zeta
$$\mathcal Z_s(w):=\sum_{n\in\mathbb Z\setminus\{0\}}\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}\,\bigl(k^2+m_n^2\bigr)^{-w}. \tag{3.1}$$

**Theorem 1 (5D tower zeta; sharp threshold at $w=-\tfrac12$).**

1. The series (3.1) converges absolutely for $\operatorname{Re}w>\tfrac32+\tfrac{1}{2s}$, and in this half-plane
   $$\mathcal Z_s(w)=\frac{\Gamma(w-\tfrac32)}{(4\pi)^{3/2}\Gamma(w)}\,2\,R^{-s(3-2w)}\zeta\bigl(s(2w-3)\bigr). \tag{3.2}$$
   The right-hand side gives the meromorphic continuation of $\mathcal Z_s$ to $\mathbb C$.
2. At the physical point $w=-\tfrac12$:
   * $\mathcal Z_s$ is regular at $w=-\tfrac12$ if and only if $\zeta(-4s)=0$;
   * for $s>0$, $\zeta(-4s)=0$ if and only if $s\in\tfrac12\mathbb N$;
   * if $s\notin\tfrac12\mathbb N$, $\mathcal Z_s$ has a simple pole at $w=-\tfrac12$ with residue
     $$\operatorname*{Res}_{w=-1/2}\mathcal Z_s(w)=-\frac{R^{-4s}}{16\pi^2}\,\zeta(-4s). \tag{3.3}$$
3. If $s=k/2$ with $k\in\mathbb N$, then $\mathcal Z_{k/2}$ is regular at $w=-\tfrac12$ and
   $$\frac12\,\mathcal Z_{k/2}\!\left(-\frac12\right)
   =-\frac{k\,R^{-2k}}{32\pi^2}\,\zeta'(-2k)
   =\frac{(-1)^{k+1}k(2k)!\zeta(2k+1)}{2^{2k+6}\pi^{2k+2}R^{2k}}. \tag{3.4}$$

*Proof.* For $\operatorname{Re}w>\tfrac32$, the momentum integral is absolutely convergent and, by the standard Schwinger/dimensional-regularization identity,
$$\int_{\mathbb R^3}\frac{d^3k}{(2\pi)^3}(k^2+m^2)^{-w}
=\frac{\Gamma(w-\tfrac32)}{(4\pi)^{3/2}\Gamma(w)}\,m^{3-2w}. \tag{3.5}$$
(For $\operatorname{Re}w>\tfrac32$ this is a convergent integral: in spherical coordinates it is $\frac{1}{2\pi^2}\int_0^\infty k^2(k^2+m^2)^{-w}dk$.) Inserting $m=m_n=(|n|/R)^s$ gives
$$\sum_{n\ne0}m_n^{3-2w}=R^{-s(3-2w)}\sum_{n\ne0}|n|^{s(3-2w)}
=2R^{-s(3-2w)}\zeta\bigl(s(2w-3)\bigr),$$
convergent exactly for $\operatorname{Re}[s(2w-3)]>1$, i.e. $\operatorname{Re}w>\tfrac32+\tfrac{1}{2s}$. This proves (3.2) and the meromorphic continuation (the right side is a product of a meromorphic Gamma factor, an entire nonzero exponential $R^{-s(3-2w)}$ and $\zeta(s(2w-3))$).

At $w=-\tfrac12+\varepsilon$ we have
$$\mathcal Z_s\!\left(-\frac12+\varepsilon\right)
=P(\varepsilon)\,2R^{-4s+2s\varepsilon}\zeta(-4s+2s\varepsilon),
\qquad
P(\varepsilon):=\frac{\Gamma(-2+\varepsilon)}{(4\pi)^{3/2}\Gamma(-\frac12+\varepsilon)}.$$
Since $\Gamma(-2+\varepsilon)=\frac{1}{2\varepsilon}+O(1)$ and $\Gamma(-\tfrac12)= -2\sqrt{\pi}$, $(4\pi)^{3/2}\Gamma(-\tfrac12)=-16\pi^2$, so
$$P(\varepsilon)=-\frac{1}{32\pi^2\varepsilon}+O(1). \tag{3.6}$$
The zeta factor $\zeta(-4s+2s\varepsilon)$ is analytic at $\varepsilon=0$ because $-4s<0\ne1$. Therefore the pole of $\mathcal Z_s$ at $w=-\tfrac12$ is simple unless $\zeta(-4s)=0$, and its residue is
$$-\frac{1}{32\pi^2}\cdot 2R^{-4s}\zeta(-4s)=-\frac{R^{-4s}\zeta(-4s)}{16\pi^2}.$$
This proves (3.3) and the regularity criterion.

For the equivalence $\zeta(-4s)=0\iff s\in\tfrac12\mathbb N$, use the functional equation
$$\zeta(-4s)=2^{-4s}\pi^{-4s-1}\sin(-2\pi s)\,\Gamma(1+4s)\,\zeta(1+4s). \tag{3.7}$$
For $s>0$ all factors except $\sin(-2\pi s)$ are nonzero: $2^{-4s}>0$, $\pi^{-4s-1}>0$, $\Gamma(1+4s)>0$, and $\zeta(1+4s)>0$ since $1+4s>1$ (Euler product). Hence $\zeta(-4s)=0$ iff $\sin(2\pi s)=0$, i.e. iff $2s\in\mathbb Z$; with $s>0$, iff $s\in\tfrac12\mathbb N$.

Finally, let $s=k/2$. Then $-4s+2s\varepsilon=-2k+k\varepsilon$, and $\zeta(-2k)=0$, so
$$\zeta(-2k+k\varepsilon)=k\varepsilon\,\zeta'(-2k)+O(\varepsilon^2).$$
Multiplying by $P(\varepsilon)$ from (3.6) and by $2R^{-2k}(1+O(\varepsilon))$ gives
$$\lim_{\varepsilon\to0}\mathcal Z_{k/2}\!\left(-\frac12+\varepsilon\right)
=-\frac{k\,R^{-2k}}{16\pi^2}\zeta'(-2k),$$
which is twice the first equality in (3.4). The classical formula
$$\zeta'(-2k)=\frac{(-1)^k(2k)!\,\zeta(2k+1)}{2(2\pi)^{2k}}\qquad(k\ge1) \tag{3.8}$$
then gives the second equality. $\square$

**Remark 3.1 (sign and zeros at half-integers).** Since $k(2k)!>0$ and $\zeta(2k+1)>0$, (3.4) gives $\operatorname{sgn}\mathcal Z_{k/2}(-1/2)=(-1)^{k+1}$.

---

## 4. The 4D one-loop effective potential and the renormalization-scale criterion

### 4.1 The single-mode effective potential

We use the standard $\overline{\mathrm{MS}}$ one-loop effective potential of a real scalar of mass $m>0$ in four dimensions:
$$V_1(m;\mu)=\frac{m^4}{64\pi^2}\left(\ln\frac{m^2}{\mu^2}-\frac32\right), \tag{4.1}$$
with the massless limit $V_1(0;\mu)=0$. For completeness, (4.1) follows by differentiating
$$V_1(m;\mu)=\frac12\int_{\mathbb R^4}\frac{d^4p_E}{(2\pi)^4}\ln(p_E^2+m^2)$$
with respect to $m^2$, using in $d=4-2\varepsilon$ dimensions
$$\int\frac{d^dp_E}{(2\pi)^d}\frac{1}{p_E^2+m^2}
=\frac{\Gamma(\varepsilon-1)}{(4\pi)^{2-\varepsilon}}(m^2)^{1-\varepsilon}
=\frac{m^2}{16\pi^2}\Bigl[-\frac1\varepsilon+\ln\frac{m^2}{\mu^2}-1+O(\varepsilon)\Bigr]_{\overline{\mathrm{MS}}},$$
and then integrating in $m^2$ with the scaleless normalization $V_1(0;\mu)=0$.

### 4.2 Zeta-regularized tower sum

Let $m_n=(|n|/R)^s$, $n\in\mathbb Z\setminus\{0\}$, and $\zeta_s$ be the spectral zeta of Proposition 2. The formal KK sum $\sum_{n\ne0}V_1(m_n;\mu)$ diverges; we define its zeta-regularized value by analytic continuation in the tower index. For $\operatorname{Re}z>1/(2s)$ put
$$G_s(z;\mu):=\mu^{2z}\zeta_s(z)
=\sum_{n\ne0}\Bigl(\frac{m_n^2}{\mu^2}\Bigr)^{-z}.$$
Differentiating termwise,
$$G_s'(-2;\mu)=-\mu^{-4}\sum_{n\ne0}m_n^4\ln\frac{m_n^2}{\mu^2}\qquad\text{(formal at }z=-2\text{)},$$
so the analytic continuation of the one-loop KK potential is defined by
$$V_s(\mu):=\frac{1}{64\pi^2}\left[-\mu^4 G_s'(-2;\mu)-\frac32\zeta_s(-2)\right]. \tag{4.2}$$
This is the precise meaning of the boxed formula in Theorem 2.

**Theorem 2 (one-loop KK vacuum energy; sharp scale criterion).** Let $s>0$, $R>0$, $\mu>0$.

1. The zeta-regularized one-loop KK vacuum energy is
   $$V_s(\mu)=\frac{R^{-4s}}{64\pi^2}\Bigl[-4s\,\zeta'(-4s)-\bigl(3+4\ln(\mu R^s)\bigr)\zeta(-4s)\Bigr]. \tag{4.3}$$
2. Its renormalization-scale derivative is
   $$\frac{\partial V_s(\mu)}{\partial\ln\mu}
   =-\frac{R^{-4s}}{16\pi^2}\,\zeta(-4s). \tag{4.4}$$
   Consequently $V_s(\mu)$ is independent of $\mu$ if and only if $s\in\tfrac12\mathbb N$.
3. For $s=k/2$ ($k\in\mathbb N$), $V_s(\mu)$ is independent of $\mu$ and equals
   $$V_{k/2}=\frac{(-1)^{k+1}k(2k)!\,\zeta(2k+1)}{2^{2k+6}\pi^{2k+2}R^{2k}}. \tag{4.5}$$
   This coincides with $\frac12\mathcal Z_{k/2}(-\frac12)$ of Theorem 1.
4. The scaled function $F(s):=64\pi^2R^{4s}V_s(R^{-s})=-4s\zeta'(-4s)-3\zeta(-4s)$ is continuous on $(0,\infty)$, satisfies $F(k/2)=(-1)^{k+1}\cdot(\text{positive})$, and hence has at least one zero in every open interval $\bigl(\tfrac k2,\tfrac{k+1}{2}\bigr)$, $k\ge1$.

*Proof.* Since
$$G_s(z;\mu)=\mu^{2z}\,2R^{2sz}\zeta(2sz)=2(\mu^2R^{2s})^z\zeta(2sz),$$
we have
$$G_s'(z;\mu)=2(\mu^2R^{2s})^z\Bigl[\ln(\mu^2R^{2s})\,\zeta(2sz)+2s\,\zeta'(2sz)\Bigr].$$
At $z=-2$,
$$G_s'(-2;\mu)=4\mu^{-4}R^{-4s}\Bigl[\ln(\mu R^s)\,\zeta(-4s)+s\,\zeta'(-4s)\Bigr].$$
Also $\zeta_s(-2)=2R^{-4s}\zeta(-4s)$. Substituting in (4.2) gives
$$V_s(\mu)=\frac{1}{64\pi^2}\Bigl[-4R^{-4s}\bigl(\ln(\mu R^s)\zeta(-4s)+s\zeta'(-4s)\bigr)-3R^{-4s}\zeta(-4s)\Bigr],$$
which is (4.3). Differentiating in $\ln\mu$ gives (4.4). By Theorem 1's functional-equation argument, $\zeta(-4s)=0$ iff $s\in\tfrac12\mathbb N$; this proves the criterion.

For $s=k/2$, $\zeta(-2k)=0$, so (4.3) becomes
$$V_{k/2}=\frac{R^{-2k}}{64\pi^2}\bigl[-2k\zeta'(-2k)\bigr]
=-\frac{kR^{-2k}}{32\pi^2}\zeta'(-2k),$$
which is the first form of (3.4) and hence equals $\frac12\mathcal Z_{k/2}(-\frac12)$; formula (3.8) gives (4.5).

Finally, $F$ is continuous because $\zeta$ and $\zeta'$ are analytic at the relevant negative arguments (no poles for $s>0$). At $s=k/2$, $F(k/2)=64\pi^2R^{2k}V_{k/2}$ has sign $(-1)^{k+1}$ by (4.5). Thus $F(k/2)$ and $F((k+1)/2)$ have opposite signs, and the intermediate value theorem gives a zero in the open interval. $\square$

**Corollary 4.1 (s=1 and s=1/2 checks).**
At $s=1$ (so $k=2$), (4.5) gives
$$V_1=-\frac{3\zeta(5)}{64\pi^6R^4},$$
which is exactly the archived periodic 5D scalar Casimir potential (in the convention $L=2\pi R$, $V_{\rm per}(L)=-3\zeta(5)/(4\pi^2L^4)$). At $s=\tfrac12$ ($k=1$),
$$V_{1/2}=+\frac{\zeta(3)}{128\pi^4R^2}>0.$$
Thus the fractional tower at $s=\tfrac12$ has positive one-loop vacuum energy, while the local $s=1$ circle has negative vacuum energy; the zeros in $\bigl(\tfrac12,1\bigr)$ reflect this sign change.

**Numerical illustration.** Zeros of $V_s(R^{-s})$ in the first intervals (computed by deterministic bisection in `verify.py`, not used in the proof):
$$0.6013651967131\ldots,\quad 1.1712997745491\ldots,\quad 1.7223523482587\ldots,\quad
2.2585765973688\ldots,\quad 2.7846276719348\ldots.$$
The theorem proves existence of at least one zero in each interval; uniqueness is not claimed.

---

## 5. The antiperiodic (twisted) fractional circle

Let $e^{{\rm tw}}_n(\theta)=(2\pi R)^{-1/2}e^{i(n+1/2)\theta/R}$, $n\in\mathbb Z$; these are antiperiodic across $\theta\mapsto\theta+2\pi R$. The operator $A_s^{\rm tw}=\kappa^{2-2s}(-\Delta_{S^1_R})^s$ on this twisted domain has eigenvalues
$$\lambda_n^{\rm tw}=\Bigl(\frac{|n+\tfrac12|}{R}\Bigr)^{2s},\qquad n\in\mathbb Z,$$
with no zero mode; the mass gap is $(2R)^{-s}$.

For $\operatorname{Re}z>1/(2s)$,
$$\zeta_s^{\rm tw}(z):=\sum_{n\in\mathbb Z}\Bigl(\frac{|n+\tfrac12|}{R}\Bigr)^{-2sz}
=R^{2sz}\,D(2sz),
\qquad
D(w):=\sum_{n\in\mathbb Z}\Bigl|n+\tfrac12\Bigr|^{-w}=2(2^w-1)\zeta(w), \tag{5.1}$$
where the last identity follows for $\operatorname{Re}w>1$ from
$$\sum_{n\in\mathbb Z}\Bigl|n+\tfrac12\Bigr|^{-w}
=2\sum_{k=0}^\infty(k+\tfrac12)^{-w}
=2\cdot 2^w\sum_{k=0}^\infty(2k+1)^{-w}
=2\cdot 2^w(1-2^{-w})\zeta(w).$$
Thus $\zeta_s^{\rm tw}$ has a single simple pole at $z=1/(2s)$ with residue $R/s$, and
$$\zeta_s^{\rm tw}(0)=0,\qquad (\zeta_s^{\rm tw})'(0)=-2s\ln 2,\qquad
\det{}'(A_s^{\rm tw})=4^s, \tag{5.2}$$
independent of $R$. Also $\zeta_s^{\rm tw}(-k)=2R^{-2sk}(2^{-2sk}-1)\zeta(-2sk)$.

Define the twisted 5D tower zeta by replacing $2\zeta(s(2w-3))$ in (3.2) with $D(s(2w-3))$:
$$\mathcal Z_s^{\rm tw}(w)
=\frac{\Gamma(w-\tfrac32)}{(4\pi)^{3/2}\Gamma(w)}\,R^{-s(3-2w)}\,D\bigl(s(2w-3)\bigr). \tag{5.3}$$
Since $D(v)$ has a simple pole at $v=1$ with residue $2$ and $D(-4s)=2(2^{-4s}-1)\zeta(-4s)$, the same analysis as in Theorem 1 gives: $\mathcal Z_s^{\rm tw}$ is regular at $w=-\tfrac12$ iff $\zeta(-4s)=0$ iff $s\in\tfrac12\mathbb N$; otherwise its residue is
$$-\frac{R^{-4s}}{16\pi^2}\bigl(2^{-4s}-1\bigr)\zeta(-4s).$$

The twisted 4D effective potential is obtained from (4.2) with $\zeta_s$ replaced by $\zeta_s^{\rm tw}$:
$$V_s^{\rm tw}(\mu)=\frac{R^{-4s}}{64\pi^2}\left[-2s\,D'(-4s)-\Bigl(\frac32+2\ln(\mu R^s)\Bigr)D(-4s)\right], \tag{5.4}$$
where $D'(w)=\frac{d}{dw}D(w)$. Equivalently,
$$V_s^{\rm tw}(\mu)=\frac{R^{-4s}}{64\pi^2}\Bigl\{-4s\bigl[\ln2\,2^{-4s}\zeta(-4s)+(2^{-4s}-1)\zeta'(-4s)\bigr]
-\bigl(3+4\ln(\mu R^s)\bigr)(2^{-4s}-1)\zeta(-4s)\Bigr\}. \tag{5.5}$$

**Theorem 3 (antiperiodic fractional KK tower).**

1. $\partial_{\ln\mu}V_s^{\rm tw}(\mu)=-\dfrac{R^{-4s}}{16\pi^2}\bigl(2^{-4s}-1\bigr)\zeta(-4s)$, so $V_s^{\rm tw}$ is independent of $\mu$ iff $s\in\tfrac12\mathbb N$.
2. At $s=k/2$, $k\in\mathbb N$,
   $$V_{k/2}^{\rm tw}=\bigl(2^{-2k}-1\bigr)V_{k/2}
   =(-1)^k\bigl(1-2^{-2k}\bigr)\frac{k\,(2k)!\,\zeta(2k+1)}{2^{2k+6}\pi^{2k+2}R^{2k}}, \tag{5.6}$$
   which also equals $\frac12\mathcal Z_{k/2}^{\rm tw}(-\frac12)$.
3. For the regularized small-$t$ heat trace of $e^{-tA_s^{\rm tw}}$,
   $$K_s^{\rm tw}(t):=2\sum_{n=0}^\infty e^{-t((n+1/2)/R)^{2s}}
   =\frac{R\,\Gamma(1/(2s))}{s}t^{-1/(2s)}
   +\sum_{k=1}^{N}\frac{(-1)^k}{k!}R^{-2sk}D(-2sk)t^k
   +O\!\left(t^{N+\frac12}\right).$$
   At $s=1$ this reduces to the usual antiperiodic circle heat trace $R\sqrt{\pi}\,t^{-1/2}+O(t^\infty)$ since $D(-2k)=0$ for $k\ge1$.

*Proof.* Formula (5.4) follows from (4.2) with $G(z;\mu)=\mu^{2z}\zeta_s^{\rm tw}(z)=\mu^{2z}R^{2sz}D(2sz)$:
$$G'(-2;\mu)=\mu^{-4}R^{-4s}\Bigl[2\ln(\mu R^s)D(-4s)+2sD'(-4s)\Bigr].$$
Substituting into (4.2), using $\zeta_s^{\rm tw}(-2)=R^{-4s}D(-4s)$, gives (5.4); expanding $D$ and $D'$ gives (5.5). Differentiation in $\ln\mu$ gives the stated derivative. The zero set is again $\zeta(-4s)=0$ because $2^{-4s}-1\ne0$ for $s>0$.

At $s=k/2$, $D(-2k)=0$ and $D'(-2k)=2(2^{-2k}-1)\zeta'(-2k)$, so (5.4) becomes
$$V_{k/2}^{\rm tw}=\frac{R^{-2k}}{64\pi^2}\bigl[-2s\cdot 2(2^{-2k}-1)\zeta'(-2k)\bigr]
=\bigl(2^{-2k}-1\bigr)\Bigl[-\frac{kR^{-2k}}{32\pi^2}\zeta'(-2k)\Bigr],
$$
which is (5.6). The limit of $\mathcal Z_{k/2}^{\rm tw}$ at $w=-\tfrac12$ reproduces twice this value by the same expansion as in Theorem 1.

The heat-trace expansion follows by the same Mellin argument as Proposition 2(3), using the pole of $\zeta_s^{\rm tw}$ at $z=1/(2s)$ (residue $R/s$), the value $\zeta_s^{\rm tw}(0)=0$ (no constant term), and the values $\zeta_s^{\rm tw}(-k)=R^{-2sk}D(-2sk)$; at $s=1$, $D(-2k)=2(2^{-2k}-1)\zeta(-2k)=0$. $\square$

**Corollary 5.1 (s=1 antiperiodic check).** At $s=1$ ($k=2$), (5.6) gives
$$V_1^{\rm tw}=\frac{15}{16}\,\frac{3\zeta(5)}{64\pi^6R^4}
=\frac{45\zeta(5)}{1024\pi^6R^4},$$
which matches the archived antiperiodic 5D scalar Casimir potential $V_{\rm anti}(L)=+45\zeta(5)/(64\pi^2L^4)$ with $L=2\pi R$, and the archived ratio $V_{\rm anti}/|V_{\rm per}|=15/16$. At $s=\tfrac12$, $V_{1/2}^{\rm tw}=-\tfrac34V_{1/2}=-3\zeta(3)/(512\pi^4R^2)<0$.

---

## 6. Deterministic verification

`verify.py` (Python 3, `mpmath` with 60 decimal digits and `sympy` for exact algebra; no random numbers, no external data) performs 207 checks, all passing, saved in `verify_output.txt`. The checks include:

1. symbolic Coleman--Weinberg derivative identity and the Gamma-ratio Laurent coefficient at $w=-\tfrac12$;
2. $\zeta_s(0)=-1$, $\zeta_s'(0)=-2s\ln(2\pi R)$, $\det'(A_s)=(2\pi R)^{2s}$, the residue $R/s$ at $z=1/(2s)$, and $\zeta_s(-k)=2R^{-2sk}\zeta(-2sk)$ for several rational $s$ and $R$;
3. the 3D momentum integral (3.5) by direct quadrature, the closed form (3.2) against direct summation, the pole residue (3.3), cancellation at $s=k/2$ and the functional equation (3.7);
4. agreement of the definition (4.2) with the closed formula (4.3), the derivative (4.4), the explicit formula (4.5), sign alternation and deterministic bisection of zeros in $\bigl(\tfrac k2,\tfrac{k+1}{2}\bigr)$ for $k\le7$;
5. all twisted formulas (5.1)--(5.6), including $\det'(A_s^{\rm tw})=4^s$, the ratio $2^{-2k}-1$, and the archived $s=1$ values;
6. the scaled heat-trace expansions against direct summation for periodic and twisted operators at $R\ne1$;
7. the tower counting law $N_s(E)=2\lfloor R E^{1/s}\rfloor$, the mass gap, level-spacing monotonicity, and the Schatten threshold.

The numerical part corroborates the proofs; the proofs are in §§1--5.

---

## 7. Scope, limitations, and what is not claimed

* **Model, not derived action.** The fractional internal operator $A_s=\kappa^{2-2s}(-\Delta_{S^1_R})^s$ is a well-defined nonlocal spectral operator. We do not claim it arises from a local 5D Lagrangian or a UV completion of gravity. For $0<s<1$ it is the periodic Riesz fractional Laplacian; for $s>1$ it is a higher-order nonlocal operator. The archived positivity threshold (`swarm_smy4yer44_m1`, Theorem 3.1) shows that the circle heat semigroup is positivity preserving for $0<s\le1$ and fails for $s>1$; our spectral and one-loop formulas hold for all $s>0$, but probabilistic/Markov interpretation is limited to $0<s\le1$.
* **Free scalar tower only.** The one-loop calculation is for a tower of 4D real scalars, one per KK mode, with the standard $\overline{\mathrm{MS}}$ single-mode potential. We do not include gravitons, ghosts, Dirac fermions, interactions, or the full 5D graviton/ghost/string spectrum (cf. archived roadmap item C3).
* **Vacuum energy is zeta-regularized and scheme-dependent at generic $s$.** The formal sum $\sum_n V_1(m_n;\mu)$ diverges; $V_s(\mu)$ is defined by analytic continuation as in (4.2). Its explicit $\mu$-dependence is proved, and the set of $s$ where it is scheme-independent is exactly $\tfrac12\mathbb N$. For generic $s$ we make no claim of a canonical numerical value of the vacuum energy. The 5D zeta $\mathcal Z_s(w)$ has a pole at $w=-\tfrac12$ precisely when $\zeta(-4s)\ne0$; its finite part is not used to assign a value at generic $s$.
* **No circle mass term.** We did not include a shift $M^2$ in $A_s$; a fixed mass term destroys the closed $\zeta(2sz)$ form and is left out of this narrow result.
* **Existence, not uniqueness, of zeros.** Theorem 2 proves at least one zero in every $\bigl(\tfrac k2,\tfrac{k+1}{2}\bigr)$; numerical locations are illustrative and not part of the proof. No claim is made about monotonicity of $V_s$.
* **No literature-priority claim.** The classical zeta, Gamma, Mellin and Coleman--Weinberg inputs are standard; archived inputs are identified in §8 and `sources.md`. The new claims are the ones listed in §0 and separated in `sources.md`.
* **No physical claims.** No claim about stabilization, cosmological constant, unitarity of an interacting nonlocal theory, or the physical status of fractional KK models.

---

## 8. Relation to archived work

The following archived results are used as inputs or checks; none is re-proved as new:

1. **Spectral fractional Laplacian on metric graphs (circle case).**
   `results/fractional_algebraic_geometry_findings/swarm_smy4yer44_m1/report.md`, Theorem 2.1, eqs. (3.1)--(3.4): for a compact metric graph $\Gamma$ with spectrum $\{\lambda_n\}$ of $-\Delta_\Gamma$, the spectral fractional Laplacian $\Delta_\Gamma^s$ has
   $$\zeta_{\Gamma,s}(z)=\zeta_\Gamma(sz),\qquad \zeta_{\Gamma,s}(0)=\zeta_\Gamma(0),\qquad
   \det{}'(\Delta_\Gamma^s)=(\det{}'\Delta_\Gamma)^s,$$
   and heat-trace leading term $L\Gamma(1+1/(2s))/\pi\,t^{-1/(2s)}$. For the circle of length $L=2\pi R$ ($\beta=1$), $\zeta_\Gamma(w)=2R^{2w}\zeta(2w)$, $\zeta_\Gamma(0)=-1$, $\det{}'\Delta_\Gamma=(2\pi R)^2$, giving Proposition 2(1)--(2) and leading part of (3). That report also proves the sharp positivity threshold for the circle heat semigroup at $s=1$ (Theorem 3.1), cited in §7.
2. **Exact small-$t$ expansion on the unit spectral circle.**
   `results/fractional_differential_geometry_findings_iv/swarm_smy53zv3c_m5/report.md`, Lemma 4.1, eq. (4.1): for $R=1$,
   $$1+2\sum_{n=1}^\infty e^{-t n^{2s}}
   =\frac{\Gamma(1/(2s))}{s}t^{-1/(2s)}
   +2\sum_{k=1}^M\frac{(-1)^k}{k!}\zeta(-2sk)t^k+O(t^{M+1/2}).$$
   Scaling $t\mapsto t/R^{2s}$ gives Proposition 2(3). We do not claim the heat-trace expansion as new.
3. **Local ($s=1$) KK Casimir potentials.**
   `results/kk_findings/d4_witten_bubble/scripts/03_radion_casimir.py` and `outputs/03_radion_casimir.txt`: for a 5D massless real scalar on $M^{3,1}\times S^1$ of length $L=2\pi R$,
   $$V_{\rm per}(R)=-\frac{3\zeta(5)}{64\pi^6R^4},\qquad
   V_{\rm anti}(R)=+\frac{45\zeta(5)}{1024\pi^6R^4},\qquad
   V_{\rm anti}/|V_{\rm per}|=\frac{15}{16}.$$
   Our Corollaries 4.1 and 5.1 recover exactly these values at $s=1$; they are the calibration of our normalization and independent checks, not new claims.
4. **Standard circle zeta and prime-restricted KK context.**
   `results/padic_adelic_kk_paper.tex`, Part I: the ordinary ($s=1$) circle spectral zeta is $Z_{\rm full}(s)=2R^{2s}\zeta(2s)$; the prime-restricted tower $2R^{2s}P(2s)$ and its arithmetic obstructions are a different (non-fractional) construction. Our $\zeta_s(z)=2R^{2sz}\zeta(2sz)$ reduces to $2R^{2s}\zeta(2s)$ at $s=1$ and changes the exponent $2s\to2sz$; no overlap with the prime-restricted results is claimed.
5. **Roadmap context.** `results/kk_roadmap.md` item C3 (free 5D graviton/ghost/string Casimir energy) and D1 (species-scale coefficients) motivate one-loop KK tower computations. This report treats only a free fractional scalar tower and does not solve C3 or D1.

The new material of this report is separated in `sources.md`: the fractional KK tower data and Proposition 1(1)--(4),(6), the 5D tower zeta formula and Theorem 1, the 4D effective-potential formula (4.3), the scale criterion (4.4), the half-integer values (4.5), the zeros corollary, and the twisted Theorem 3.

---

## 9. Classical inputs

* Riemann zeta function: analytic continuation, value $\zeta(0)=-\tfrac12$, derivative $\zeta'(0)=-\tfrac12\ln(2\pi)$, trivial zeros $\zeta(-2k)=0$, functional equation (3.7), and the classical derivative formula (3.8).
* Mellin inversion $e^{-x}=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}\Gamma(z)x^{-z}dz$ and standard polynomial growth of $\zeta$ on vertical lines (for the archived heat-trace expansion and its scaling).
* Standard dimensional-regularization/Gamma integral (3.5) and the $\overline{\mathrm{MS}}$ one-loop effective potential (4.1).
* Spectral theorem for fractional powers of nonnegative self-adjoint operators (for $A_s$ and its domain $H^{2s}(S^1_R)$).
* Elementary properties of the Gamma and Hurwitz zeta functions, in particular $D(w)=2(2^w-1)\zeta(w)$.

No literature-priority claim is made; these are standard classical inputs, and all archived inputs are listed in §8 and `sources.md`.
