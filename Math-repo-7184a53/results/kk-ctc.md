# Closed timelike curves and exotic predictions in the 6D two-time background

$$ds^2=-dt_0^2-dt_1^2+dx_1^2+dx_2^2+dx_3^2+dx_4^2,\qquad
t_0\sim t_0+L_0,\quad x_4\sim x_4+L_4 .$$

Non-compact part: 4D Minkowski in $(t_1,x_1,x_2,x_3)$. The compact part is a
Lorentzian torus with one timelike and one spacelike cycle.
Numbers: [kk_ctc.py](kk_ctc.py); `python3 results/kk_ctc.py`.

## 1. The causal structure is maximally bad

**Every point lies on a closed timelike curve.** The $t_0$ circle itself is one:
its tangent $\partial_{t_0}$ has norm$^2=g_{t_0t_0}=-1$, and it closes after
proper length $L_0$. There is no region free of CTCs — the spacetime is *totally
vicious*, the strongest of the standard causal pathologies.

**No global time function, no Cauchy surface.** A candidate $T$ would have to
increase along every causal curve; going once around the $t_0$ circle returns to
the same point, so $T$ would have to both increase and return to its value — a
continuous function on a circle cannot be strictly monotone. There is therefore
no $t=$ const slicing and no Cauchy problem: initial data do not determine the
future, because a signal can be sent around the time circle and meet its own
past.

## 2. Closed null curves — geodesics versus curves

Wrapping only the two compact cycles, a curve has $(\Delta t_0,\Delta x_4)=
(nL_0,mL_4)$ and is null iff

$$-n^2L_0^2+m^2L_4^2=0\quad\Longleftrightarrow\quad
\frac{L_4}{L_0}=\frac{n}{m}\in\mathbb{Q}.$$

Confirmed exactly: for $L_4/L_0=1,2,3/2,3/8,2/5$ the combination $mL_4-nL_0$
vanishes at $(n,m)=(1,1),(2,1),(3,2),(3,8),(2,5)$; for $\sqrt2$ no
$n,m\le60$ comes closer than $10^{-2}$ (the minimum is $0.012193$ at $(41,29)$), while for $\pi$ the pair $(22,7)$ gives $|7\pi-22|=0.008851<10^{-2}$. This is exactly the condition under which
the mode sum has poles and $K_{D/2}(0)=\infty$.

**Closed null *geodesics* need more, and that is the distinction that matters.**
A geodesic of a flat metric is a straight line, and closure forces its
displacement into the lattice with zero displacement in the non-compact
directions. So a closed null geodesic requires an exact null lattice vector —
verified: $(1,1),(2,2),(3,3)$ at $L_4/L_0=1$, $(3,2),(6,4),(9,6)$ at $3/2$, and
none for $\sqrt2$ up to $n,m=80$.

**But closed null *curves* exist for every ratio**, and the reason is
topological: the null cone of a $(2,4)$ metric is **connected**. Its directions
solve $-a^2-b^2+|u|^2=0$, i.e. $(a,b)\in S^1$ with $|u|$ determined, giving
$S^1\times S^3$ — connected, whereas in $(1,3)$ the same equation gives
$a=\pm|u|$, two components. So a smooth null curve need not be monotone in
either time direction. Explicit witness: $\gamma'(s)=(1,0,\cos\varphi,
\sin\varphi,0,0)$ with $\varphi=2\pi s$ is null at every $s$ ($|\gamma'|^2=0$
to machine precision) and its displacement over $s\in[0,1]$ is
$(1,0,0,0,0,0)$ — purely **timelike**, the $x_2$ and $x_3$ excursions cancelling
to $10^{-30}$. So at $L_4/L_0=\sqrt2$ a null curve wrapping the time circle once
and wiggling in $x_2,x_3$ closes on the lattice. It is not a geodesic.

The hierarchy is therefore: closed timelike geodesics always (the $t_0$ circle);
closed null **geodesics** iff $L_4/L_0\in\mathbb{Q}$; closed null **curves**
always. This is why rationality governs the mode sum: only *geodesics* are
stationary points of the path integral, so the rational-ratio singularity and the
existence of a closed null geodesic are the same statement. The spacetime is
null-vicious either way, but only at rational ratios can the null curve be a
classical solution confined to the compact part.

## 3. The geometry: flat, and supported by nothing

The metric is flat and the identifications are translations, so the spacetime is
the quotient $\mathbb{M}^{2,4}/\Gamma$ with $\Gamma$ a rank-2 lattice containing
a timelike vector. Consequences:

* **No exotic matter.** Unlike the Gott/van Stockum string or the Kerr interior,
  nothing has to be engineered to produce the CTCs: they are a global
  identification of empty flat space. Any stress-energy is exactly zero.
* **No chronology horizon.** Misner space ($\mathbb{R}^{1,1}$ quotiented by a
  boost) and Gott's string have a chronology horizon — a surface beyond which
  CTCs appear and before which there are none. Here there is no such surface,
  because *every* point is already on a CTC. The standard chronology-protection
  discussion, which is about what happens at a horizon, therefore does not
  literally apply; the pathology is everywhere at once.
* **Geodesically complete**, and the Riemann tensor vanishes identically. All
  invariants are blind to the CTCs, which is why they are invisible to any local
  measurement and show up only in the spectrum (the tower) and in global
  properties.

## 4. Spectral predictions

**(i) A two-dimensional mass lattice, not a tower.** A 4D observer sees

$$M^2(n_0,n_4)=m^2+\Big(\frac{2\pi n_4}{L_4}\Big)^2
-\Big(\frac{2\pi n_0}{L_0}\Big)^2 ,$$

a lattice in the $(n_0,n_4)$ plane. An ordinary KK tower is one-dimensional; a
compact *time* makes it two-dimensional and indefinite, and the spectrum is
unbounded below.

**(ii) There is no tachyon-free window.** For fixed $n_4$ the mass squared falls
without bound as $|n_0|$ grows, so a tachyon appears at

$$|n_0|\ >\ \frac{L_0}{2\pi}\sqrt{m^2+\Big(\frac{2\pi n_4}{L_4}\Big)^2}$$

for every $m$ and every $L_0$: enlarging the time circle does not remove it, it
only **pushes it up the tower**. At $m=1$, $L_0=10$ the lowest level has
$M^2=+0.605$ and $n_0=2$ already has $M^2=-0.579$. Tachyon-freedom *below a KK
cutoff* $N$ requires $m\,L_0>2\pi N$. For $m=0$ the threshold is $|n_0|\ge1$
whatever $L_0$ is, so a **massless field is always tachyonic**: the photon and
graviton cannot propagate on a compact time direction with $n_0\ne0$
excitations.

**(iii) Tachyon, not ghost.** Expanding $\phi=\sum_n\phi_n(x)e^{i(2\pi
n_0t_0/L_0+2\pi n_4x_4/L_4)}$ in the 6D action gives

$$\mathcal{L}_{4D}=\sum_n\Big[\tfrac12(\partial_{t_1}\phi_n)^2
-\tfrac12(\nabla\phi_n)^2-\tfrac12M_n^2\phi_n^2\Big],$$

with coefficient $+\tfrac12$ on $(\partial_{t_1}\phi_n)^2$ for **every** level.
No wrong-sign kinetic term appears, so the 4D theory is unstable but not
non-unitary in the ghost sense — the pathology is negative mass-squared, which
grows exponentially, not negative norm.

**(iv) Discontinuity in the moduli.** The gap
$\min_{n\ne0}|M^2(n_0,n_4)-m^2|$ vanishes exactly when $L_4/L_0$ is rational,
i.e. on a **dense** set, and is positive otherwise: for $\sqrt2$ the minimum is
attained by the Pell pair $(n_0,n_4)=(577,408)$ with $n_4^2-2n_0^2=1$, giving gap
$2\pi^2=19.74$; for $\pi$ the continued-fraction convergent $355/113$ (pair $(n_0,n_4)=(113,355)$) brings $|n_4^2-\pi^2n_0^2|$ down to $0.0214$; for the golden ratio $(2,1)$ gives exactly $2\pi^2\cdot$ a
Fibonacci unit. So the "mass gap" and hence the partition function are **nowhere
continuous** in $L_4/L_0$: the moduli space is not a manifold in any
physical sense.

## 5. Energy quantisation and imaginary temperature

**A conserved KK charge, not 4D energy quantisation.** Because $t_0$ is periodic,
its conjugate momentum $p_0=2\pi n_0/L_0$ is discrete and conserved (the
identification is an isometry). But in the 4D description this is an *internal*
charge carried by the tower, not a discretisation of 4D energy: the energy
conjugate to $t_1$ stays continuous. Whether the charge is a prediction or a
gauge artefact depends on whether the compact time is gauged; nothing in the free
theory forces either choice.

**Imaginary temperature.** The Euclidean theory at inverse temperature $\beta$ is
the analytic continuation of the Lorentzian one to $\beta=iL_0$. Continued this
way the smooth part of a 4D gas free energy $\mathcal F=-\pi^2/(90\beta^4)$
becomes
$$\mathcal F(\beta=iL_0)=-\frac{\pi^2}{90L_0^4},$$
real and negative. But the exact Lorentzian object is
$\log[2\sin(L_0\sqrt A/2)]$, which has infinitely many branch points, so the
continuation is a statement about the smooth part only; the exact object is
complex wherever $\sin<0$.

## 6. Instability, and what chronology protection means here

The one-loop imaginary part counts tachyonic modes and is **infinite** (the
negative levels are unbounded). In the usual chronology-protection discussion an
infinite backreaction at the chronology horizon is taken to destroy the
spacetime. Here there is no horizon to destroy: the vacuum is unstable at every
point, so the statement becomes that *the background is not a consistent vacuum
at all*. A cutoff makes the imaginary part finite and proportional to the cutoff
times $L_0$, which is a local divergence; the physics statement is not the number
but that no real vacuum energy exists.

## 7. Catalogue, with an honest verdict each

| item | statement | verdict |
|---|---|---|
| CTCs | $t_0$ circle through every point, length $L_0$; totally vicious | **inconsistency**: no Cauchy problem, no global time |
| closed null curves | torus-confined iff $L_4/L_0\in\mathbb{Q}$; exist for all ratios with excursions | **inconsistency**, and the reason rational ratios are singular |
| exotic matter | not needed: flat quotient, $T_{\mu\nu}=0$ | **rephrasing**: the pathology is global, invisible to local invariants |
| 2D mass lattice | $M^2=m^2+(2\pi n_4/L_4)^2-(2\pi n_0/L_0)^2$ | **prediction**, but destroyed by the tachyon |
| no tachyon-free window | tachyon at $|n_0|>\frac{L_0}{2\pi}\sqrt{m^2+\cdots}$ for every $m,L_0$; massless always at $|n_0|\ge1$ | **exclusionary**: a compact time forbids massless $n_0\ne0$ modes |
| tachyon vs ghost | standard kinetic term at every level | **rephrasing**: unstable, not non-unitary |
| moduli discontinuity | gap $0$ on rationals (dense), positive off them | **inconsistency**: no continuous dependence on $L_4/L_0$ |
| quantised energy | $p_0=2\pi n_0/L_0$, conserved | **prediction** if the time is not gauged; otherwise a gauge artefact |
| antiperiodic in time | not a spin structure in the thermal sense; it shifts $p_0$ to $2\pi(n_0+\tfrac12)/L_0$, i.e. a holonomy | **rephrasing** |
| self-interaction with the past | free field: periodic by construction, self-consistent; interacting: a constraint | **rephrasing** (the winding sum *is* the self-image sum) |

## 8. Bottom line

The compact time direction is not a mild modification. It makes the spacetime
totally vicious — a CTC through every point, no global time, no Cauchy problem —
while leaving the geometry flat, complete and locally indistinguishable from
Minkowski space. Everything observable about it is in the spectrum, and there the
consequences are equally sharp: a two-dimensional indefinite mass lattice with
infinitely many tachyons, no tachyon-free window at all for massless fields, a
mass gap that is discontinuous on a dense set of radius ratios, and a one-loop
imaginary part that is infinite. The two-time signature makes the extra time feed
the 4D masses with a minus sign; that single sign is responsible for every item
in the table.
