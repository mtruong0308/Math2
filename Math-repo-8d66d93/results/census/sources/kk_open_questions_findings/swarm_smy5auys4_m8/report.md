# Massive KK-graviton spectral power from circular binaries and a sharp threshold theorem

**Member:** m8 — **swarm:** `smy5auys4` — **direction:** `d6` (Cluster F, KK gravitons, decays and astrophysical bounds)
**Date:** 27 December 2026.
**Status:** complete proof of Theorems 1–3 and Corollary 1 below, with explicit constants and deterministic verification in `verify.py` (output `verify_output.txt`, 52 checks, ending in `ALL CHECKS PASSED`). Archived inputs are separated from new material in `sources.md`. No literature-priority claim is made.

---

## 0. Result in one page

We compute the exact leading post-Newtonian (quadrupole-order) spectral power emitted into the massive Kaluza–Klein (KK) graviton tower by a periodic source on
\[
\mathbb M^{1,3}\times S^1_R,\qquad \text{circumference }L=2\pi R,
\]
with graviton KK masses \(m_k=|k|/R\), \(k\in\mathbb Z\setminus\{0\}\). This supplies the source model and spectral power whose absence was recorded as open item **F7** in `results/kk_roadmap.md` and question **Q4** of `results/kk_findings/d6_kk_graviton_bounds/report.md`; the archived kinematic bound \(R\ge c/(2\pi f)\) is recovered as a strict zero of the leading-order power when \(R<c/(2\pi f)\).

The main new statements are:

1. **Theorem 1 (general quadrupole spectral power).** For a periodic conserved quadrupole source with harmonic Fourier coefficients \(Q^{(n)}_{ij}\) at frequencies \(w_n=n\Omega\), the power into the \(k\)-th KK level is
   \[
   P_k=4G_4\,|\epsilon_k|^2
   \sum_{\substack{n\ge1\\w_n\ge m_k}}
   w_n q_{n,k}\,\langle C_{1/3}\rangle_{n,k},
   \qquad q_{n,k}:=\sqrt{w_n^2-m_k^2},
   \]
   where \(\epsilon_k\) is the internal profile factor (\(|\epsilon_k|\le1\), \(\epsilon_k=1\) for a brane-localized source), and, with \(A_n:=Q^{(n)}_{ij}Q^{(n)*}_{ij}\), \(B_n:=|\operatorname{Tr}Q^{(n)}|^2\),
   \[
   \langle C_\alpha\rangle
   =A_n\left(\frac{w_n^4}{4}-\frac{w_n^2q^2}{6}+\frac{(1-\alpha)q^4}{30}\right)
   +B_n\left(\frac{(1-\alpha)q^4}{60}-\frac{\alpha w_n^4}{4}+\frac{\alpha w_n^2q^2}{6}\right).
   \]
   Massive levels have \(\alpha=1/3\) (five spin-2 polarizations). The zero mode has \(\alpha=1/2\) if the radion is stabilized/decoupled (two massless 4D graviton polarizations), and \(\alpha=1/3\) if the unstabilized 5D zero-mode radion is included.

2. **Theorem 2 (exact circular-binary spectrum).** For a circular binary with masses \(m_1,m_2\), total mass \(M=m_1+m_2\), reduced mass \(\mu=m_1m_2/M\), separation \(r\), orbital frequency \(\Omega\), and \(w:=2\Omega=2\pi f_{\rm GW}\),
   \[
   \boxed{\;
   P_k=\frac{G_4\mu^2r^4}{180}\,|\epsilon_k|^2\,w\sqrt{w^2-m_k^2}
   \left(19w^4+22w^2m_k^2+4m_k^4\right)\Theta(w-m_k),
   \qquad m_k=\frac{|k|}{R}.
   \;}
   \]
   The massless 4D graviton zero mode is
   \[
   P_0^{\rm GR}=\frac{G_4\mu^2r^4}{10}w^6=\frac{32}{5}G_4\mu^2r^4\Omega^6,
   \]
   and the unstabilized 5D zero mode (with massless radion) is \(P_0^{\rm 5D}=\frac{19}{18}P_0^{\rm GR}\), reproducing the archived zero-mode factor \(1+\kappa/6\) for \(n=1\) (\(\kappa=1/3\)).

   Consequently, for every massive level,
   \[
   \frac{P_k}{P_0^{\rm GR}}=\frac{|\epsilon_k|^2}{18}\,\sqrt{1-x}\,(19+22x+4x^2),
   \qquad x:=\left(\frac{m_k}{w}\right)^2\in[0,1],
   \]
   whose sharp maximum over \(x\in[0,1]\) is \(\sqrt{3/2}\), attained at
   \[
   x_*=\frac{3\sqrt5-5}{4}.
   \]
   Hence \(P_k\le |\epsilon_k|^2\sqrt{3/2}\,P_0^{\rm GR}\). For a brane-localized source and the full circle,
   \[
   \frac{P_{\rm tower}}{P_0^{\rm GR}}
   =\frac{1}{9}\sum_{k=1}^{\lfloor wR\rfloor}
   \sqrt{1-\frac{k^2}{(wR)^2}}
   \left(19+22\frac{k^2}{(wR)^2}+4\frac{k^4}{(wR)^4}\right)
   \quad (wR\ge1),
   \]
   and \(P_{\rm tower}=0\) identically for \(wR<1\). In particular \(P_{\rm tower}\le \sqrt6\,\lfloor wR\rfloor P_0^{\rm GR}\).

3. **Theorem 3 (sharp threshold and astrophysical consequence).** For the circular binary at leading quadrupole order, if
   \[
   R<\frac{c}{2\pi f_{\rm GW}}=\frac{1}{w}\quad(\hbar=c=1),
   \]
   then \(P_k=0\) for every \(k\ne0\). At the laboratory bound \(R<38.6\,\mu\mathrm m\), the minimum frequency for any massive KK emission is
   \[
   f_{\min}=\frac{c}{2\pi R}=1.2361\,\mathrm{THz},
   \]
   while stellar-mass binaries have \(f_{\rm GW}\lesssim10\,\mathrm{kHz}\); at \(10\,\mathrm{kHz}\) the dimensionless threshold variable is \(y=wR=8.09\times10^{-9}\ll1\). Thus a flat-circle KK tower allowed by short-range gravity cannot be emitted by stellar-mass binaries at quadrupole order, and the massive tower cannot compete with laboratory or supernova bounds. The eccentric-orbit generalisation is given in §4: harmonic \(n\) switches on only when \(R\ge c/(2\pi n f_{\rm orb})\), and the exact spectral sum is controlled by the same quadrupole formula (verified against Peters–Mathews at \(e=0.3\)).

---

## 1. Setting, conventions and the KK reduction

Natural units \(\hbar=c=1\) are used in §§1–4 unless explicitly restored; the metric signature is \((+,-,-,-)\). The 5D Einstein–Hilbert action is
\[
S=\frac{1}{16\pi G_5}\int d^5x\,\sqrt{-g_5}\,R_5 .
\]
We reduce on a circle of circumference \(L=2\pi R\), \(y\sim y+L\). The 4D Newton constant is
\[
G_4=\frac{G_5}{L}.
\tag{1.1}
\]
Expand \(h_{MN}\) in Fourier modes on the circle,
\[
h_{\mu\nu}(x,y)=\sum_{k\in\mathbb Z}h^{(k)}_{\mu\nu}(x)\,
e^{2\pi i ky/L},\qquad
h_{\mu y}(x,y)=\sum_k A^{(k)}_\mu(x)e^{2\pi i ky/L},\quad
h_{yy}=\sum_k\phi^{(k)}(x)e^{2\pi iky/L}.
\tag{1.2}
\]
At the quadratic level, the 5D Einstein–Hilbert action has coefficient \(1/(64\pi G_5)\) in front of the Fierz–Pauli kinetic form. Integrating over \(y\) gives
\[
\frac{L}{64\pi G_5}=\frac{1}{64\pi G_4},
\tag{1.3}
\]
so each KK mode is canonically normalized in 4D with Newton constant \(G_4\). Equivalently, rescaling \(h_{\mu\nu}=\sqrt{32\pi G_4}\,h^{c}_{\mu\nu}\) brings the kinetic term to canonical \(-\tfrac12(\partial h^c)^2\) form; the coupling to matter is
\[
S_{\rm int}=-\frac12\int d^5x\,h_{MN}T^{MN}
=-\frac{\sqrt{32\pi G_4}}{2}\int d^4x\,h^c_{\mu\nu}T^{\mu\nu}
\tag{1.4}
\]
for a source with \(T^{\mu y}=T^{yy}=0\) (brane matter with no internal momentum).

For \(k\ne0\), the five fields \(h^{(k)}_{\mu\nu},A^{(k)}_\mu,\phi^{(k)}\) assemble into a massive 4D spin-2 field of mass
\[
m_k=\frac{|k|}{R},
\tag{1.5}
\]
with five polarizations. For \(k=0\) the zero mode is a massless 4D graviton (2 polarizations), a massless vector \(A^{(0)}_\mu\), and the radion \(\phi^{(0)}\) (1 scalar). Only \(h_{\mu\nu}\) couples to \(T^{\mu\nu}\) for our source; the radion coupling arises from the trace part of the 5D graviton after field redefinition, and is included automatically if one sums over the full 5D zero-mode polarization multiplet.

A source localized at \(y=0\) on a brane has \(T^{MN}(x,y)=T_4^{MN}(x)\delta_{\rm circle}(y)\), with \(\delta_{\rm circle}(y)=\frac1L\sum_k e^{2\pi iky/L}\). Then \(\int dy\, h^{(k)}_{\mu\nu}T^{\mu\nu}=h^{(k)}_{\mu\nu}T_4^{\mu\nu}\), so every massive KK level couples with the full 4D strength \(G_4\). More generally, for an internal profile \(f(y)\ge0\) with \(\frac1L\int dy\,f(y)=1\), define
\[
\epsilon_k:=\frac1L\int_0^L dy\,e^{-2\pi iky/L}f(y),\qquad
\epsilon_0=1,\qquad |\epsilon_k|\le1.
\tag{1.6}
\]
The power into level \(k\) is multiplied by \(|\epsilon_k|^2\). A brane-localized source saturates \(|\epsilon_k|=1\); a source smeared uniformly on the circle has \(\epsilon_k=0\) for \(k\ne0\) and excites no nonzero KK mode.

---

## 2. Theorem 1: general quadrupole spectral power

### 2.1 Statement

Let the nonrelativistic source be periodic with period \(2\pi/\Omega\), and let its mass quadrupole tensor \(Q_{ij}(t)=\mu x_i(t)x_j(t)\) have Fourier expansion
\[
Q_{ij}(t)=\sum_{n\in\mathbb Z}Q^{(n)}_{ij}e^{-in\Omega t},
\qquad Q^{(-n)}_{ij}=\overline{Q^{(n)}_{ij}}.
\tag{2.1}
\]
Set \(w_n:=n\Omega\) and
\[
A_n:=Q^{(n)}_{ij}Q^{(n)*}_{ij},\qquad
B_n:=\left|\operatorname{Tr}Q^{(n)}\right|^2.
\tag{2.2}
\]
(Indices \(i,j=1,2,3\) are summed over.)

**Theorem 1.** For a flat circle \(S^1_R\), a localized source of profile factor \(\epsilon_k\) as in (1.6), and the leading long-wavelength quadrupole source (2.6) below, the time-averaged power into one Fourier label \(k\) is
\[
P_k=4G_4\,|\epsilon_k|^2
\sum_{\substack{n\ge1\\ w_n\ge m_k}}
w_n\,q_{n,k}\,\langle C_{\alpha}\rangle_{n,k},
\qquad q_{n,k}:=\sqrt{w_n^2-m_k^2},
\tag{2.3}
\]
with \(\alpha=1/3\) for every massive level \(k\ne0\). For a real 5D metric \(h^{(-k)}=h^{(k)*}\), so \(P_{-k}=P_k\) and the total power into the mass level \(|k|/R\) is \(P_k+P_{-k}=2P_k\) for \(k\ne0\); the total-tower formulas below sum both signs explicitly. The factor \(|\epsilon_k|^2\) is already included in (2.3), where
\[
\begin{aligned}
\langle C_\alpha\rangle
&=A_n\left(\frac{w_n^4}{4}-\frac{w_n^2 q_{n,k}^2}{6}
+\frac{(1-\alpha)q_{n,k}^4}{30}\right)\\
&\quad+B_n\left(\frac{(1-\alpha)q_{n,k}^4}{60}
-\frac{\alpha w_n^4}{4}
+\frac{\alpha w_n^2q_{n,k}^2}{6}\right).
\end{aligned}
\tag{2.4}
\]
For the zero mode \(k=0\):
- with a stabilized/decoupled radion (massless 4D graviton alone): \(\alpha=1/2\), \(q_{n,0}=w_n\), and
  \[
  P_0^{\rm GR}=\frac{2G_4}{5}\sum_{n\ge1}w_n^6\left(A_n-\frac{B_n}{3}\right)
  =\frac{G_4}{5}\left\langle \dddot Q_{ij}\dddot Q_{ij}\right\rangle;
  \tag{2.5a}
  \]
- with the unstabilized 5D zero-mode radion included: \(\alpha=1/3\), \(q_{n,0}=w_n\), so (2.3) gives \(P_0^{\rm 5D}=G_4\sum_n w_n^6(\frac{19}{45}A_n-\frac{1}{15}B_n)\), i.e. the coefficient of \(A_nw_n^6\) is \(19/45\) and that of \(B_nw_n^6\) is \(-1/15\).

### 2.2 Proof of Theorem 1

#### (a) Effective conserved quadrupole source

For a weakly self-gravitating nonrelativistic source in the long-wavelength regime \(q r\ll1\), the total conserved stress tensor (matter plus gravitational interaction stress at the required Newtonian order) has the quadrupole part, at frequency \(w\) and spatial momentum \(q^i=q\,\hat n^i\),
\[
T^{00}_{(n)}=-\frac12 q_iq_j Q^{(n)}_{ij},\qquad
T^{0i}_{(n)}=-\frac{w}{2} q_j Q^{(n)}_{ij},\qquad
T^{ij}_{(n)}=-\frac{w^2}{2}Q^{(n)}_{ij},
\tag{2.6}
\]
with \(w=w_n\). This is the standard conserved quadrupole stress tensor. Conservation follows immediately: with \(q^\mu=(w,q^i)\) and lower indices \(q_\mu=(w,-q_i)\),
\[
q_iT^{0i}_{(n)}=-\frac{w}{2}q_iq_jQ^{(n)}_{ij}=wT^{00}_{(n)},
\tag{2.7a}
\]
\[
q_iT^{ij}_{(n)}=-\frac{w^2}{2}q_iQ^{(n)}_{ij}=wT^{0j}_{(n)}.
\tag{2.7b}
\]
These are exactly \(q_\mu T^{\mu\nu}=0\) for \(\nu=0,1,2,3\).

For a point-particle circular binary at leading Newtonian order, expanding the matter Fourier amplitudes gives \(T^{00}_{(2)}=-\frac12q_iq_jQ^{(2)}_{ij}+O(q^3r^3)\) and \(T^{0i}_{(2)}=-\frac{w}{2}q_jQ^{(2)}_{ij}+O(q^2r^2)\); the spatial part (2.6) is fixed by conservation and includes the Newtonian interaction stress. Thus (2.6) is the leading-order conserved quadrupole source; it is not the same as the kinetic stress \(\sum m v^iv^j\), whose divergence is nonzero for accelerated particles. The archived zero-mode formula of `2611.00980` (see §5) uses the same conserved-source construction.

#### (b) Antenna normalization and polarization sum

Consider a massive 4D spin-2 field of mass \(m\) (one KK level), with kinetic coefficient \(1/(64\pi G_4)\) in \(h_{\mu\nu}\) and coupling \(-\frac12 h_{\mu\nu}T^{\mu\nu}\). Equivalently, after rescaling to the canonical field,
\[
\mathcal M_k=\frac{\sqrt{32\pi G_4}}{2}\,
\epsilon^{*}_{\mu\nu}\,\widetilde T^{\mu\nu}(q),
\tag{2.8}
\]
where \(\epsilon_{\mu\nu}\) is a polarization tensor and \(q^\mu=(w,q^i)\), \(q^2=w^2-|\mathbf q|^2=m^2\). For a massive spin-2 field the polarization sum is
\[
\sum_{\lambda=1}^{5}\epsilon^{(\lambda)}_{\mu\nu}\epsilon^{(\lambda)*}_{\alpha\beta}
=\frac12\left(\theta_{\mu\alpha}\theta_{\nu\beta}+\theta_{\mu\beta}\theta_{\nu\alpha}\right)
-\frac13\theta_{\mu\nu}\theta_{\alpha\beta},
\qquad \theta_{\mu\nu}=\eta_{\mu\nu}-\frac{q_\mu q_\nu}{m^2}.
\]
For a conserved source, \(q_\mu T^{\mu\nu}=0\), all \(q\)-dependent terms drop upon contraction, and
\[
\sum_\lambda\left|\epsilon^{(\lambda)*}_{\mu\nu}T^{\mu\nu}\right|^2
=T_{\mu\nu}T^{*\mu\nu}-\frac13|T|^2=:C_{1/3}.
\tag{2.9}
\]
For a massless 4D graviton the same computation with two physical transverse-traceless polarizations gives the same expression with trace coefficient \(1/2\) instead of \(1/3\); for the five-component 5D zero-mode multiplet (massless graviton, vector, radion) the trace coefficient is again \(1/3\). The vector does not couple to \(T^{\mu\nu}\) with \(T^{\mu y}=0\). Thus the parameter \(\alpha\) in (2.4) is
\[
\alpha=\begin{cases}
1/3,& k\ne0\ \text{(five massive spin-2 polarizations) or unstabilized 5D zero mode},\\
1/2,& k=0\ \text{massless 4D graviton only}.
\end{cases}
\tag{2.10}
\]

The time-averaged power into a given mode is
\[
P_k=\frac1T\int\frac{d^3\mathbf q}{(2\pi)^3\,2E_q}\,E_q
\sum_\lambda |\mathcal M_k|^2,
\qquad E_q=\sqrt{|\mathbf q|^2+m_k^2}.
\tag{2.11}
\]
Using (2.8)–(2.9), the factor \(E_q/(2E_q)=1/2\) and \((32\pi G_4/4)\times1/2=4\pi G_4\):
\[
P_k=\frac{4\pi G_4}{T}\int\frac{d^3\mathbf q}{(2\pi)^3}\,|\epsilon_k|^2
\left(T_{\mu\nu}T^{*\mu\nu}-\alpha|T|^2\right).
\]
For a periodic source \(T(t,\mathbf x)=\sum_n T^{(n)}(\mathbf x)e^{-iw_nt}\), the Fourier transform at frequency \(w\), \(\widetilde T(w,\mathbf q)=\int dt\,e^{iwt}\int d^3x\,e^{-i\mathbf q\cdot\mathbf x}T(t,\mathbf x)\), satisfies
\[
\frac1T|\widetilde T(E_q,\mathbf q)|^2
\longrightarrow 2\pi\sum_{n\ge1}\delta(E_q-w_n)
|\epsilon_k|^2 C_{\alpha,n}(\mathbf q).
\tag{2.12}
\]
Then
\[
P_k=4\pi G_4\int\frac{d^3\mathbf q}{(2\pi)^3}\,2\pi
\sum_n\delta(E_q-w_n)\,|\epsilon_k|^2 C_{\alpha,n}(\mathbf q).
\]
Using \(d^3q=q^2dq\,d\Omega_q\) and \(\delta(E_q-w_n)=(q/E_q)\delta(q-q_{n,k})\),
\[
\int q^2dq\,\delta(E_q-w_n)=q_{n,k}w_n,
\]
and therefore
\[
P_k=\frac{G_4}{\pi}\sum_n w_nq_{n,k}\,|\epsilon_k|^2
\int d\Omega_q\,C_{\alpha,n}
=4G_4|\epsilon_k|^2\sum_n w_nq_{n,k}\,\langle C_\alpha\rangle_{n,k},
\tag{2.13}
\]
which is (2.3). (The step \(\int d\Omega=4\pi\langle\cdot\rangle\) explains the factor \(4\).)

#### (c) Angular average

Write \(\hat n=(\sin\theta\cos\phi,\sin\theta\sin\phi,\cos\theta)\) and \(q^i=q\hat n^i\). From (2.6), with \(T=T^{00}-T^{ii}\) and metric \((+,-,-,-)\):
\[
T_{\mu\nu}T^{*\mu\nu}
=|T^{00}|^2-2\sum_i|T^{0i}|^2+\sum_{i,j}|T^{ij}|^2,
\qquad
T=T^{00}-\sum_iT^{ii}.
\]
Using the sphere moments
\[
\langle \hat n_i\hat n_j\rangle=\frac{\delta_{ij}}3,\qquad
\langle \hat n_i\hat n_j\hat n_k\hat n_l\rangle
=\frac{\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}}{15},
\tag{2.14}
\]
a direct expansion gives
\[
\begin{aligned}
\langle |T^{00}|^2\rangle&=\frac{q^4}{60}(B+2A),\\
\left\langle\sum_i|T^{0i}|^2\right\rangle&=\frac{w^2q^2}{12}A,\\
\left\langle\sum_{i,j}|T^{ij}|^2\right\rangle&=\frac{w^4}{4}A,
\end{aligned}
\]
and
\[
\langle |T|^2\rangle
=\frac{q^4}{60}(B+2A)+\frac{w^4}{4}B-\frac{w^2q^2}{6}B.
\]
Combining \(\langle C_\alpha\rangle
=\langle T_{\mu\nu}T^{*\mu\nu}\rangle-\alpha\langle |T|^2\rangle\) gives (2.4). This completes the proof of Theorem 1. \(\square\)

**Remark (zero-mode massless formula).** Setting \(\alpha=1/2\), \(q=w\) in (2.4),
\[
\langle C_{1/2}\rangle
=A_n\left(\frac{w^4}{4}-\frac{w^4}{6}+\frac{w^4}{60}\right)
+B_n\left(\frac{w^4}{120}-\frac{w^4}{8}+\frac{w^4}{12}\right)
=\frac{w^4}{10}A_n-\frac{w^4}{30}B_n.
\]
Then (2.3) gives \(P_0^{\rm GR}=4G_4\sum w_n^2\cdot\frac{w_n^4}{10}(A_n-\frac13B_n)
=\frac{2G_4}{5}\sum w_n^6(A_n-\frac13B_n)\), which is (2.5a). Since
\(\dddot Q_{ij}(t)=\sum_n(-iw_n)^3Q^{(n)}_{ij}e^{-iw_nt}\), the time average is
\(\langle\dddot Q_{ij}\dddot Q_{ij}\rangle=2\sum_{n>0}w_n^6A_n\), and the trace part drops after projection in 3D because \(\sum|Q^{\rm STF}|^2=A-\frac13B\); hence (2.5a) equals \(G_4/5\langle\dddot Q_{ij}\dddot Q_{ij}\rangle\), the standard quadrupole formula.

---

## 3. Theorem 2: circular binary exact spectrum

### 3.1 Statement

For a circular binary of masses \(m_1,m_2\) in the \(xy\)-plane with relative separation \(r\), orbital frequency \(\Omega\), total mass \(M=m_1+m_2\), reduced mass \(\mu=m_1m_2/M\), and \(w:=2\Omega=2\pi f_{\rm GW}\), the only nonzero quadrupole harmonic at leading order is \(n=2\), with
\[
Q^{(2)}_{ij}=\frac{\mu r^2}{4}
\begin{pmatrix}
1&i&0\\ i&-1&0\\ 0&0&0
\end{pmatrix},
\qquad A_2=\frac{\mu^2r^4}{4},\qquad B_2=0.
\tag{3.1}
\]
(Indeed \(Q_{ij}(t)=\mu r^2\begin{pmatrix}\cos^2\Omega t&\cos\Omega t\sin\Omega t&0\\\cdot&\sin^2\Omega t&0\\0&0&0\end{pmatrix}\) has only harmonics \(n=0,\pm2\), and the coefficient of \(e^{-2i\Omega t}\) is (3.1).)

**Theorem 2.** For every single Fourier label \(k\in\mathbb Z\) (with \(P_{-k}=P_k\), so the power into the mass level \(|k|/R\) is \(2P_k\) for \(k\ne0\)),
\[
\boxed{\;
P_k=\frac{G_4\mu^2r^4}{180}\,|\epsilon_k|^2\,
w\sqrt{w^2-\frac{k^2}{R^2}}\,
\left(19w^4+22w^2\frac{k^2}{R^2}+4\frac{k^4}{R^4}\right)
\Theta\!\left(w-\frac{|k|}{R}\right).
\;}
\tag{3.2}
\]
For \(k=0\) with a stabilized/decoupled radion,
\[
P_0^{\rm GR}=\frac{G_4\mu^2r^4}{10}w^6
=\frac{32}{5}G_4\mu^2r^4\Omega^6.
\tag{3.3}
\]
With the unstabilized massless 5D radion included, the \(k=0\) formula is (3.2)'s \(\alpha=1/3\) value at \(m=0\):
\[
P_0^{\rm 5D}=\frac{19}{180}G_4\mu^2r^4w^6
=\frac{19}{18}P_0^{\rm GR}.
\tag{3.4}
\]
Furthermore, setting \(x=(m_k/w)^2=(k/(wR))^2\in[0,1]\) for an allowed massive mode,
\[
\frac{P_k}{P_0^{\rm GR}}
=\frac{|\epsilon_k|^2}{18}\sqrt{1-x}\,(19+22x+4x^2)
\le |\epsilon_k|^2\sqrt{\frac32},
\tag{3.5}
\]
with equality at
\[
x_*=\frac{3\sqrt5-5}{4}\;(\approx0.427051).
\tag{3.6}
\]
For \(|\epsilon_k|=1\) (brane-localized), the total massive tower power is
\[
\frac{P_{\rm tower}}{P_0^{\rm GR}}
=\frac{1}{9}\sum_{k=1}^{\lfloor wR\rfloor}
\sqrt{1-\frac{k^2}{(wR)^2}}
\left(19+22\frac{k^2}{(wR)^2}+4\frac{k^4}{(wR)^4}\right)
\quad (wR\ge1),
\tag{3.7}
\]
and \(P_{\rm tower}=0\) for \(wR<1\). It obeys
\[
P_{\rm tower}\le\sqrt6\,\lfloor wR\rfloor\,P_0^{\rm GR}.
\tag{3.8}
\]

### 3.2 Proof

Insert (3.1) into Theorem 1 with \(\alpha=1/3\), \(w_n=w=2\Omega\), \(q=\sqrt{w^2-m_k^2}\), \(m_k=|k|/R\). Since \(B_2=0\) and \(A_2=\mu^2r^4/4\),
\[
\langle C_{1/3}\rangle
=\frac{\mu^2r^4}{4}
\left(\frac{w^4}{4}-\frac{w^2q^2}{6}+\frac{q^4}{45}\right)
=\frac{\mu^2r^4}{720}\left(45w^4-30w^2q^2+4q^4\right).
\]
Therefore
\[
P_k=4G_4|\epsilon_k|^2\,wq\,\frac{\mu^2r^4}{720}
\left(45w^4-30w^2q^2+4q^4\right)
=\frac{G_4\mu^2r^4}{180}|\epsilon_k|^2\,wq
\left(45w^4-30w^2q^2+4q^4\right).
\]
Using \(q^2=w^2-m_k^2\),
\[
45w^4-30w^2(w^2-m_k^2)+4(w^2-m_k^2)^2
=19w^4+22w^2m_k^2+4m_k^4,
\]
which gives (3.2) for \(w\ge m_k\), while the square root is non-real/zero for \(w<m_k\), hence the \(\Theta\)-function. For \(k=0\), (3.3) follows from the massless formula or by taking the \(\alpha=1/2\), \(m=0\) value; (3.4) is the \(\alpha=1/3\), \(m=0\) value. Since \(P_0^{\rm GR}=G_4\mu^2r^4w^6/10\),
\[
\frac{P_k}{P_0^{\rm GR}}
=\frac{1}{18}|\epsilon_k|^2
\frac{\sqrt{w^2-m_k^2}}{w}
\frac{19w^4+22w^2m_k^2+4m_k^4}{w^4}
=\frac{|\epsilon_k|^2}{18}\sqrt{1-x}(19+22x+4x^2).
\]
Maximizing \(g(x):=\sqrt{1-x}(19+22x+4x^2)\):
\[
g'(x)=-\frac{5(4x^2+10x-5)}{2\sqrt{1-x}}.
\]
The unique positive root of \(4x^2+10x-5=0\) is \(x_*=(3\sqrt5-5)/4\in(0,1)\); \(g'(x)>0\) for \(0\le x<x_*\) and \(g'(x)<0\) for \(x_*<x\le1\), so \(x_*\) is the global maximum on \([0,1]\). Substitution gives \(g(x_*)=9\sqrt6\), hence \(g(x_*)/18=\sqrt{3/2}\). This proves (3.5). For (3.7), each nonzero \(k\) occurs with multiplicity two (\(k\) and \(-k\)); using \(|\epsilon_k|=1\), summing two copies of (3.5) with \(x=(k/(wR))^2\) gives (3.7). The bound (3.8) follows from \(g(x)\le9\sqrt6\) for every summand:
\[
\frac{P_{\rm tower}}{P_0^{\rm GR}}
=\frac{1}{9}\sum_{k=1}^{\lfloor wR\rfloor}g\!\left(\frac{k^2}{(wR)^2}\right)
\le\frac{1}{9}\lfloor wR\rfloor\,9\sqrt6
=\sqrt6\,\lfloor wR\rfloor.
\]
This completes the proof. \(\square\)

**Remark (sharpness and extra-polarization factor).** At \(m_k\to0\) but still \(k\ne0\), (3.5) tends to \(19/18>1\): a massive spin-2 multiplet has five polarizations, so its quadrupole radiation is \(19/18\) of the two-polarization massless graviton at the same \(T_{\mu\nu}\). The same \(19/18\) is the unstabilized 5D zero-mode factor (massless graviton + radion) in (3.4), and is exactly the archived factor \(1+\kappa/6\) at \(n=1\), \(\kappa=1/3\). The maximum \(\sqrt{3/2}\approx1.224745\) occurs when \(m_k^2/w^2=x_*\), i.e. \(wR=k/\sqrt{x_*}\approx1.530\,k\), near the threshold where phase space \(q/w\) and the trace enhancement compete.

---

## 4. Eccentric generalisation and verification against Peters–Mathews

Theorem 1 applies to any periodic quadrupole source without change. For a Keplerian eccentric binary with semimajor axis \(a\), eccentricity \(e\), mean motion \(\Omega\) satisfying \(\Omega^2a^3=GM\), and eccentric anomaly \(E\),
\[
x_1=a(\cos E-e),\qquad x_2=a\sqrt{1-e^2}\sin E,\qquad
\Omega t=E-e\sin E,
\tag{4.1}
\]
the quadrupole moments are \(Q_{ij}(t)=\mu x_i(t)x_j(t)\), and the Fourier coefficients in (2.1) are
\[
Q^{(n)}_{ij}=\frac{\mu a^2}{2\pi}\int_0^{2\pi}dE\,
(1-e\cos E)\,e^{in(E-e\sin E)}\,
\hat x_i(E)\hat x_j(E),
\tag{4.2}
\]
where \(\hat x_1=\cos E-e\), \(\hat x_2=\sqrt{1-e^2}\sin E\), \(\hat x_3=0\). Then Theorem 1 gives, for every KK level \(k\), the exact quadrupole-order power
\[
P_k=4G_4|\epsilon_k|^2\sum_{\substack{n\ge1\\ n\Omega\ge |k|/R}}
w_n q_{n,k}\,\langle C_{1/3}\rangle_{n,k},
\qquad w_n=n\Omega,\quad q_{n,k}=\sqrt{w_n^2-\frac{k^2}{R^2}},
\tag{4.3}
\]
with \(A_n,B_n\) defined from (4.2). In particular, harmonic \(n\) is switched on only if
\[
R\ge\frac{c}{2\pi n f_{\rm orb}}=\frac{1}{n\Omega},
\tag{4.4}
\]
which is the eccentric generalisation of the kinematic threshold: a higher harmonic can lower the required \(R\) by a factor \(n\), but its amplitude is fixed by (4.2). The massless limit \(k=0\), \(\alpha=1/2\), \(q=w=n\Omega\) of (4.3) is the ordinary quadrupole spectral sum:
\[
P_0^{\rm GR}
=\frac{G_4}{5}\left\langle\dddot Q_{ij}\dddot Q_{ij}\right\rangle
=\frac{32}{5}\frac{G^4m_1^2m_2^2M}{a^5}
\frac{1+\frac{73}{24}e^2+\frac{37}{96}e^4}{(1-e^2)^{7/2}},
\tag{4.5}
\]
the Peters–Mathews formula. `verify.py` evaluates (4.2)–(4.3) numerically for \(e=0.3\) and finds \(P_0^{\rm spec}=11.367956994092\) versus \(P_{\rm PM}=11.367956994092\) (relative difference \(1.1\times10^{-15}\)), and for \(e=0\) returns \(32/5\) exactly to \(10^{-12}\). This verifies the general angular-average formula and the quadrupole source for non-traceless \(Q^{(n)}\) (for eccentric orbits \(\operatorname{Tr}Q(t)=\mu r(t)^2\) varies in time, so \(B_n\ne0\)).

---

## 5. Theorem 3: sharp threshold, astrophysical consequences, loopholes

### 5.1 Threshold

**Theorem 3.** For the circular binary in the leading quadrupole approximation of Theorem 2, if
\[
R<\frac{1}{w}=\frac{c}{2\pi f_{\rm GW}}\qquad(\hbar=c=1),
\tag{5.1}
\]
then \(P_k=0\) for every \(k\ne0\). If also the source is smeared on the circle (\(\epsilon_k=0\) for all \(k\ne0\)), then \(P_{\rm tower}=0\) for every \(R\) and every frequency.

**Proof.** In (3.2) the factor \(\Theta(w-|k|/R)\) vanishes unless \(R\ge |k|/w\ge1/w\). For a non-localized profile, (1.6) gives \(|\epsilon_k|^2\le1\), so the same conclusion holds; if \(\epsilon_k=0\), the coefficient is zero identically. \(\square\)

### 5.2 Explicit numbers

Using \(c=299792458\,\mathrm{m\,s^{-1}}\),
\[
R_{\min}(f)=\frac{c}{2\pi f}=
\begin{cases}
477.1345\,\mathrm{km},& f=100\,\mathrm{Hz},\\
47.71345\,\mathrm{km},& f=1\,\mathrm{kHz},\\
4.771345\,\mathrm{km},& f=10\,\mathrm{kHz}.
\end{cases}
\tag{5.2}
\]
The laboratory short-range gravity bound \(R<38.6\,\mu\mathrm m\) (`results/kk_findings/d6_kk_graviton_bounds/report.md`, [L11]) implies
\[
f_{\min}=\frac{c}{2\pi R_{\rm lab}}=1.236099782\times10^{12}\,\mathrm{Hz}
=1.2361\,\mathrm{THz},
\tag{5.3}
\]
and
\[
\frac{R_{\min}(10\,\mathrm{kHz})}{R_{\rm lab}}=1.2361\times10^8,\qquad
m_{\rm KK}>\frac{\hbar c}{R_{\rm lab}}=5.1121\,\mathrm{meV}.
\tag{5.4}
\]
The dimensionless threshold variable is \(y:=wR_{\rm lab}/c=2\pi f R_{\rm lab}/c\), giving
\[
y=8.08996\times10^{-11},\ 8.08996\times10^{-10},\ 8.08996\times10^{-9}
\quad\text{at } f=100\,\mathrm{Hz},1\,\mathrm{kHz},10\,\mathrm{kHz},
\tag{5.5}
\]
all far below \(1\), hence \(P_{\rm tower}=0\) exactly at leading quadrupole order. Even at \(f=10\,\mathrm{kHz}\) the laboratory-allowed radius is \(1.24\times10^8\) times below the threshold radius for a massive mode of mass \(1/R\). For comparison, the characteristic maximum orbital frequency of a stellar-mass compact binary is of order \(c^3/(\pi GM)\sim\mathrm{kHz}\) for \(M\sim M_\odot\), still nine orders of magnitude below \(1.24\,\mathrm{THz}\); this confirms and sharpens the archived kinematic no-go.

### 5.3 Loopholes and their status

- **Eccentric / higher harmonics.** As (4.4) shows, harmonic \(n\) can emit a massive mode when \(R\ge c/(2\pi n f_{\rm orb})\), lowering the required \(R\) by \(1/n\). The amplitude of harmonic \(n\) is fixed by (4.2); for moderate \(e\) it falls rapidly with \(n\) (for \(e=0.3\), the \(n=1,2,3,4,5\) contributions to the massless power in `verify.py` are \(0.159,4.855,1.338,0.363,0.106\), and higher harmonics are negligible). A highly eccentric orbit can populate high \(n\), but the peak frequency remains bounded by the orbital dynamics; a quantitative bound on the exponentially small tail can be obtained directly from (4.2). Our theorem covers this case at quadrupole order via (4.3)–(4.4); no exact zero for all \(R\) is claimed for eccentric orbits because infinitely many harmonics are formally present, though the tail is numerically negligible.
- **Warped or non-flat internal spaces.** The proof uses the flat-circle spectrum \(m_k=|k|/R\) and \(|\epsilon_k|\le1\). In a warped compactification (e.g. Randall–Sundrum) light KK modes can have \(m\ll1/R\); the threshold \(m\le w\) may then be met even when \(R\ll1/w\), but such modes require a separate wavefunction-overlap calculation. Our theorem makes no claim for warped or non-flat internal metrics. Even there, an emitted mode must still satisfy \(m\le w\); the strict frequency condition in terms of the physical mass is model-independent.
- **Smeared versus localized source.** If the source is smeared uniformly on \(S^1\), \(\epsilon_k=0\) for \(k\ne0\) and the massive tower is not excited at all; a brane-localized source maximizes the coupling and is the case relevant to ADD/KK brane-world models. Intermediate profiles multiply the power by \(|\epsilon_k|^2\le1\), so all bounds above are upper bounds.
- **Non-periodic / transient sources.** A transient burst has a continuous frequency spectrum; the mode-switching condition is still \(m_k\le\omega\) for a Fourier component of frequency \(\omega\). Emitting a massive mode with \(R<38.6\,\mu\mathrm m\) requires \(\omega>1.24\,\mathrm{THz}\), i.e. a THz-band source; no known astrophysical binary or supernova bulk source is in this band. Cosmological/primordial or Planck-scale sources are outside the scope of this theorem.
- **Relativistic and strong-field corrections.** These can change the harmonic content and add higher-PN corrections, but cannot make a mode of mass \(m_k\) on shell at a frequency below \(m_k\); the threshold (5.1) is kinematic. The exact coefficients in (3.2) are leading-PN; higher-PN corrections are not computed.
- **Radion stabilization.** The massive KK levels are unaffected by radion stabilization at linearized level (they are the five polarizations of a massive spin-2). The zero-mode radion contributes the \(19/18\) factor if massless; if stabilized/decoupled, the zero mode is pure 4D GR. Both are stated explicitly in Theorem 2.

---

## 6. Relation to archived work and the open item F7

The archived d6 chapter (`results/kk_findings/d6_kk_graviton_bounds/report.md`) records:

- [D3](e): the kinematic obstruction \(R\ge c/(2\pi f)\) for on-shell massive KK-tower emission at frequency \(f\), with \(R_{\min}=477\,\mathrm{km}\) at 100 Hz, \(47.7\,\mathrm{km}\) at 1 kHz, \(4.77\,\mathrm{km}\) at 10 kHz and \(1.24\times10^8\) above the laboratory bound;
- Q4 / open item F7 (`results/kk_roadmap.md`): "Exact 5D/4D spectral power for massive KK-tower emission from binaries; loopholes. Missing: Kinematic no-go proved; source model not built";
- the follow-up `kkhd6_kk_graviton_pheno` report O5 notes that it adds nothing to the tower obstruction.

The present report fills that gap at leading quadrupole order: it constructs the conserved quadrupole source (2.6), derives the five-polarization massive spin-2 matrix element and angular average (Theorem 1), evaluates the exact circular-binary spectrum (Theorem 2), proves a sharp per-mode bound \(\sqrt{3/2}\) and the exact tower sum (3.7), and proves the strict vanishing below threshold (Theorem 3). The prerecorded kinematic bound is recovered as the support of the \(\Theta\)-function in (3.2).

As a cross-check, the unstabilized 5D zero-mode value (3.4) equals \(19/18=1+\kappa/6\) with \(\kappa=n/(n+2)=1/3\) for one extra dimension, in agreement with the zero-mode TT-projector result of the archived primary source 2611.00980 (cited in the d6 chapter) and with the D6 audit's verified \(1+\kappa/6\) coefficient. The fractional KK graviton archive (`results/kk_fractional_findings/`, smy59k4c7) explicitly states that it did not compute the full spin-2 5D/4D spectral power or a binary source model; the present result is disjoint from it and from the stream directions d1–d9 on the board.

No literature-priority claim is made: the ingredients (Fierz–Pauli polarization sum, quadrupole formula, KK mode expansion) are standard; the explicit massive-KK spectral power, the constant \(\sqrt{3/2}\), the exact threshold statement, and their verification are derived here.

---

## 7. Scope, limitations and what is not claimed

1. **Approximation.** All formulas are leading post-Newtonian (quadrupole-order) in the orbital velocity and leading long-wavelength (\(q r\ll1\)). Strong-field, relativistic, spin, finite-size, tidal and higher-PN effects are not computed. Compact binaries here mean Newtonian point masses on circular or Keplerian orbits.
2. **Internal geometry.** The theorem is for a flat circle \(S^1_R\); the generalization to flat tori \(T^n\) is immediate (replace \(k/R\) by the lattice norm and sum over \(\mathbb Z^n\)), but warped, non-flat, orbifold or non-factorizable internal spaces are not covered. The brane is treated as a rigid non-backreacting source; no modulus stabilization dynamics or brane tension is modelled.
3. **Gravity sector.** Linearized 5D Einstein gravity; no nonlinear mode mixing, no backreaction of emitted KK modes, no quantum loop effects, no ghost/tachyon fields. The polarization-sum normalization is verified against the standard 4D quadrupole formula \(32/5\,G\mu^2r^4\Omega^6\) and against the archived \(1+\kappa/6\) zero-mode factor.
4. **No claim of observational exclusion of warped models or THz sources.** The astrophysical conclusion is restricted to flat-circle KK towers with \(m_{\rm KK}=1/R\) and to frequencies below the stated threshold. The eccentric calculation is exact at quadrupole order, but no claim is made that a particular highly eccentric source cannot emit a tiny high-harmonic tail; the deterministic verification checks the convergence/amplitude examples quoted.
5. **No priority claim.** The result is self-contained; priority relative to the literature is not claimed.

---

## 8. Verification summary

`verify.py` performs 52 deterministic checks (no network, no randomness, no timestamps):

- exact sympy verification of the KK normalisation \(G_4=G_5/L\), the canonical spin-2 coupling, and \(m_k=|k|/R\);
- exact verification of the conservation equations (2.7) for a general quadrupole tensor;
- exact angular-average formula (2.4) for real trace-free, trace-filled and complex symmetric quadrupole matrices, for both \(\alpha=1/3\) and \(1/2\);
- exact verification of the circular-binary matrix (3.1), invariants \(A=\mu^2r^4/4\), \(B=0\), the massless \(32/5\) coefficient, the \(19/18\) zero-mode ratio, the massive closed form (3.2), and the ratio (3.5);
- exact symbolic and numerical verification of the sharp maximum \(g(x_*)=9\sqrt6\), \(x_*=(3\sqrt5-5)/4\), ratio \(\sqrt{3/2}\), and the numerical grid maximum;
- exact threshold tests of the tower sum (3.7) for \(y<1\) (zero) and \(y>1\), and the bound (3.8);
- numerical FFT verification of the general spectral formula (Theorem 1, \(\alpha=1/2\)) against the Peters–Mathews formula at \(e=0.3\) (relative error \(1.1\times10^{-15}\)) and at \(e=0\) (exact \(32/5\)); positive massive-tower powers at \(e=0.3\) for \(y=0.9,1.5,3.0\);
- physical constants and threshold numbers (5.2)–(5.5) and the archived \(1+\kappa/6=19/18\) cross-check.

The saved output is `verify_output.txt`; its final lines are

```text
52 checks completed successfully
ALL CHECKS PASSED
```
