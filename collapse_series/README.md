## Collapse animations

Four 150-frame, 25 fps, 6 s animations (MP4 and looped GIF, plus a four-frame poster each):

- **Schwarzschild (Oppenheimer–Snyder):** [black_hole_collapse.gif](black_hole_collapse.gif) / [black_hole_collapse.mp4](black_hole_collapse.mp4) / [black_hole_collapse_poster.jpg](black_hole_collapse_poster.jpg) — paper [black_hole_collapse_paper.pdf](black_hole_collapse_paper.pdf)
- **Kerr:** [kerr_collapse.gif](kerr_collapse.gif) / [kerr_collapse.mp4](kerr_collapse.mp4) / [kerr_collapse_poster.jpg](kerr_collapse_poster.jpg) — paper [kerr_collapse_paper.pdf](kerr_collapse_paper.pdf)
- **Reissner–Nordström:** [rn_collapse.gif](rn_collapse.gif) / [rn_collapse.mp4](rn_collapse.mp4) / [rn_collapse_poster.jpg](rn_collapse_poster.jpg) — paper [rn_collapse_paper.pdf](rn_collapse_paper.pdf)
- **Kerr–Newman:** [kn_collapse.gif](kn_collapse.gif) / [kn_collapse.mp4](kn_collapse.mp4) / [kn_collapse_poster.jpg](kn_collapse_poster.jpg) — paper [kn_collapse_paper.pdf](kn_collapse_paper.pdf)

Series index: [collapse_series_index.pdf](collapse_series_index.pdf) (source [collapse_series_index.tex](collapse_series_index.tex)) links the four companion papers, their animations, posters, scripts and previews.

# Animation of the Israel–Khan two-black-hole family as the gap closes

`weyl_merger.gif` (loop, 29 frames) / `weyl_merger.mp4` / `weyl_merger_closeup.png` (d = 0.006)
Regenerate: `python3 results/weyl_merger_animation.py many` (frames go to `.scratch/frames/`).

## What is plotted

Weyl–Papapetrou from, two rods on the axis, gap `d`:

    ds^2 = -e^{2U}dt^2 + e^{-2U}[ e^{2 gamma}(drho^2 + dz^2) + rho^2 dphi^2 ]
    U_i  = 1/2 ln[ (R+ + R- - 2 m_i) / (R+ + R- + 2 m_i) ],   U = U_1 + U_2

- **Left panel** — level sets of the lapse `alpha = e^U` in the meridional plane, mirrored
  about the axis. Cyan: the two horizons (the rods). Red: the strut, its width scaling with
  |T|. Dark = strong redshift. The two redshift wells merge as `d` shrinks.
- **Middle panel** — the two horizons drawn as surfaces of revolution, from the latitude-circle
  radius `R(z) = exp(-u)`, `u = 1/2 ln[kappa/(8 m_i)] + sum_{j!=i} U_j(0,z)`,
  `kappa = 1/(z-a) + 1/(b-z)` (the `rho -> 0` limit on the rod). Vertical axis is `2z`, which makes
  a Schwarzschild horizon exactly round. Filled grey: horizon interior.
- **Right panel** — `|T|` against `d` (log–log), the lapse at the neck, and the Newtonian
  `m_1 m_2/d^2` for comparison. Moving dot = current frame.

## Exact quantities behind it (m1 = m2 = 1, M = m1 + m2)

    gamma_gap = ln[ d(d+2M) / ((d+2m1)(d+2m2)) ]
    T = (1/4)(1 - e^{-gamma_gap}) = - m1 m2 / (d(d+2M))        strut tension
    alpha_neck = d / sqrt((4m1+d)(4m2+d))                      lapse at the neck

    d -> inf :  T = -m1 m2/d^2 + O(d^-3)        (Newtonian)
    d -> 0   :  T = -H/(4d),  H = 2m1m2/(m1+m2) (harmonic mean);  alpha_neck -> 0

Abutting rods compose exactly, `U_[a,b] + U_[b,c] = U_[a,c]`, so at `d = 0` the family IS
Schwarzschild of mass `M` (checked to 50 digits). Hence the merged horizon at `d = 0` is the
round sphere of areal radius `2M = 4`, reached only in the limit: every `d > 0` member carries
the strut, and its strength diverges as `d -> 0`.

## What this is not

This is not a numerical-relativity merger. It is a one-parameter family of **static** vacuum
solutions, each held apart by a strut (a conical line singularity on the axis); the member at
`d = 0` is ordinary Schwarzschild. A real merger has no strut, radiates, and its near-horizon
region is dynamical — the horizon grows in area by the amount the radiation carries, and it is
smooth through the merger. Nothing in this animation captures that.

## Ringdown of the GW150914 remnant

`qnm.py` — ringdown frequency of the remnant, two routes:
Berti–Cardoso–Will fits (PRD 73, 064030) and a light-ring/geometric-optics estimate.
Anchors: exact Schwarzschild $M\omega = 0.373672-0.088962i$; exact Kerr $a=0.7$: $0.5326-0.0808i$.

    f  = 32.3 kHz * (M omega_r) / (M/M_sun) / (1+z)
    tau = 4.9255e-3 s * (M/M_sun) / |M omega_i|

For $M_f=62.1\,M_\odot$, $\chi_f=0.686$, $z=0.09$: $M\omega = 0.529-0.082i$, $f_{\rm src}=275$ Hz,
$f_{\rm obs}=253$ Hz, $\tau=3.7$ ms, $Q=3.2$. Light-ring estimate: 265 Hz observed (5% higher).

`ringdown_figure.py` — downloads nothing; expects the two GWOSC 4 kHz HDF5 files in `.scratch/`.
Whitens with a Welch PSD from a clean 4 s stretch, then:
  * both detectors peak at GPS 1126259462.42 (catalogue 1126259462.4), 5 ms apart;
  * profile likelihood for $f$ with $\tau$ fixed at 3.7 ms, window +10 to +80 ms:
    $f = 252 \pm 7$ Hz, $\chi^2/\mathrm{dof}\simeq1.1$, matched-filter SNR $\simeq 10$;
  * raw periodogram of the first 120 ms peaks at 267 Hz (resolution ~8 Hz).

Figure: `gw150914_ringdown.png`.

## Oppenheimer–Snyder collapse animation

`black_hole_collapse.gif` / `black_hole_collapse.mp4` / `black_hole_collapse_poster.jpg`
Regenerate: `python3 results/black_hole_collapse_animation.py` (frames go to `.scratch/bh_frames/`).

Exact Oppenheimer–Snyder (1939) solution in units $G=c=1$, $M=1$: a homogeneous pressureless
dust ball with initial radius $R_0 = 4M = 2r_s$ ($\chi_0=\pi/4$, $a_m=4\sqrt2\,M$) starts from
rest and collapses to a black hole.  The surface is $R(\eta)=2M(1+\cos\eta)$,
$\tau(\eta)=2\sqrt2 M(\eta+\sin\eta)$; the event horizon forms at the centre at $\eta=\pi/4$,
the surface crosses $r=2M$ at $\eta=\pi/2$ and the singularity forms at $\eta=\pi$.  Outgoing
null rays are drawn in ingoing Eddington–Finkelstein coordinates; light emitted at the surface
has redshift $1+z=\sqrt2/(1-\tan(\eta/2))$, which grows as $e^{u/4M}$ in the retarded time
$u=t-r_*$ (flux $\propto(1+z)^{-2}$).  Three panels: spacetime diagram (star worldtube,
horizon, escaping/trapped rays), comoving slice of the star, and redshift curve with a
stretched wave train.

Paper: `black_hole_collapse_paper.pdf` (source `black_hole_collapse_paper.tex`) documents the collapsing sequence
equation by equation, with a panel-by-panel dictionary linking each animation element to the equations that
generate it, and Appendix B is a clickable inventory of all 29 numbered equations.

Phase figures: `bh_collapse_figures/phase1_initial_star.pdf` (Phase I, `make_bh_phase1_figure.py`) and
`bh_collapse_figures/phase{2..6}_{infall,horizon_sweep,inside_horizon,redshift_flux,frame_sampling}.pdf`
(Phases II–VI, `make_bh_phase_figures.py`), each with a `.png` copy.  Every figure pairs a physical panel
(comoving slice, redshift/flux curves, wave train and frame sampling) with the phase data card and the clock
line $\eta\in[0,\pi]$.  They are Figures 4–9 of the paper and are referenced in Sections 9.1–9.7.

## Collapse of a rotating star into a Kerr black hole (animation)

`kerr_collapse.gif` / `kerr_collapse.mp4` / `kerr_collapse_poster.jpg`
Regenerate: `python3 results/kerr_collapse_animation.py` (frames go to `.scratch/kerr_frames/`).
Four stills in `kerr_collapse_figures/frame_eta{0000,0780,1560,2003}.png`.

Authors: M. Truong, A. Truong & D. Smittle.  The paper's bibliography entry for the animation script
(reference [15] in Appendix B) cites M. Truong, A. Truong and D. Smittle, *Kerr collapse animation*,
source `results/kerr_collapse_animation.py`; outputs `results/kerr_collapse.gif`,
`results/kerr_collapse.mp4`, `results/kerr_collapse_poster.jpg`, 2026.

Units $G=c=1$, $M=1$, final dimensionless spin $a/M=0.8$.  Exact Kerr exterior in
Boyer–Lindquist / Kerr–Schild coordinates:
$\Sigma=r^2+a^2\cos^2\theta$, $\Delta=r^2-2Mr+a^2$, $\mathcal A=(r^2+a^2)^2-a^2\Delta\sin^2\theta$;
horizon $r_\pm=M\pm\sqrt{M^2-a^2}=1.6M,\,0.4M$; ergosphere
$r_E(\theta)=M+\sqrt{M^2-a^2\cos^2\theta}$ ($r_E(\pi/2)=2M$, $r_E(0)=r_+$);
$\Omega_H=a/(2Mr_+)=0.25/M$, $\kappa=\sqrt{M^2-a^2}/(2Mr_+)=0.1875/M$;
frame dragging $\omega=2Mar/\mathcal A$; ZAMO lapse $\alpha=\sqrt{\Sigma\Delta/\mathcal A}$.
Kerr–Schild oblate coordinates $\rho=\sqrt{r^2+a^2}\sin\theta$, $z=r\cos\theta$; the ring
singularity $r=0,\theta=\pi/2$ is the circle $\rho=a=0.8M$ in the equatorial plane.

**Collapse model (not a solution of the rotating Einstein equations).**  The star surface is the
homologous family of oblate spheroids $r=R(\eta)$ with $R(\eta)=4M\cos^2(\eta/2)$, $0\le\eta\le\pi$:
equatorial Kerr–Schild radius $\rho_s=\sqrt{R^2+a^2}$, polar radius $R$.  The surface crosses the
equatorial ergosphere ($R=2M$) at $\eta=\pi/2$, crosses the horizon ($R=r_+=1.6M$) at
$\eta=1.77215$, and flattens onto the disk $r=0$ bounded by the ring singularity at $\eta=\pi$.
No closed-form rotating-dust collapse matched to Kerr is known; the collapse history is this
interpolation, while every Kerr quantity drawn is exact.


Paper: `kerr_collapse_paper.pdf` (source `kerr_collapse_paper.tex`) documents the Kerr collapse animation
equation by equation in the same series style as the Oppenheimer–Snyder volume: the Kerr metric in
Boyer–Lindquist and Kerr–Schild form, horizons, ergosphere and thermodynamic identities, frame dragging
and the ZAMO lapse, the oblate-spheroid collapse model, equatorial circular photon orbits and display
wavelets, a panel-by-panel dictionary, numerical checks, and Appendix B with a clickable inventory of all
25 numbered equations.  The static figures `kerr_collapse_figures/kerr_geometry.{pdf,png}` and
`kerr_collapse_figures/kerr_functions.{pdf,png}` are regenerated by `python3 results/make_kerr_paper_figures.py`.
Phase figures: `kerr_collapse_figures/kerr_phase{1..6}_{initial,ergosphere,horizon,ring,observables,sampling}.pdf`
(each with a `.png` copy), regenerated by `python3 results/make_kerr_phase_figures.py`.  Each pairs a physical
panel (meridional slice for Phases I–IV, equatorial Kerr functions for Phase V, frame sampling for Phase VI)
with the phase-data card and the clock line $\eta\in[0,\pi]$.  They are Figures 5–10 of the paper and are
referenced in Sections 8.1–8.7.

Three panels: **A** meridional slice $(\rho,z)$ — star, horizon $r_+$, ergosphere $r_E(\theta)$,
ring-singularity points, spin axis; **B** equatorial slice — rotating star disc, horizon,
ergosphere and ring circles, photon wavelets coloured by the ZAMO redshift, frame-dragging arrows;
**C** equatorial Kerr functions against $r/M$: $1/\alpha$ (ZAMO redshift at the equator, log scale)
and $\omega/\Omega_H$, with a moving marker at the star's surface $R(\eta)$ (hidden once the
surface is inside the horizon).

## Collapse of a charged star into a Reissner–Nordström black hole (animation)

`rn_collapse.gif` / `rn_collapse.mp4` / `rn_collapse_poster.jpg`
Regenerate: `python3 results/rn_collapse_animation.py` (frames go to `.scratch/rn_frames/`).
Four stills in `rn_collapse_figures/frame_eta{0000,0949,1940,2530}.png`.

Units $G=c=1$, $M=1$, $Q/M=0.8$: Reissner–Nordström exterior $f(r)=1-2M/r+Q^2/r^2$ with horizons
$r_\pm=M\pm\sqrt{M^2-Q^2}=1.6M,\,0.4M$, surface gravity $\kappa=(r_+-r_-)/(2r_+^2)=0.234375/M$,
photon sphere $r_{\rm ph}=(3M+\sqrt{9M^2-8Q^2})/2=2.485M$, and $r_*=r+[r_+^2\ln|r-r_+|-r_-^2\ln|r-r_-|]/(r_+-r_-)$.
The collapsing star is an exact charged thin dust shell: Minkowski interior, Reissner–Nordström exterior,
Israel junction $\sqrt{1+\dot R^2}-\sqrt{f(R)+\dot R^2}=m/R$ with rest mass fixed by $R(0)=R_0=4M$
($m=1.06061M$).  It starts from rest, crosses $r_+$ at $\eta=1.94791$, crosses $r_-$ at $\eta=2.70970$
and reaches $R=0$ at $\eta=\pi$, with closed form $R(\eta)=c_0+d_0\cos(\eta_{\rm end}\eta/\pi)$,
$\tau(\eta)=(c_0 x+d_0\sin x)/\sqrt{1-A^2}$, $x=\eta_{\rm end}\eta/\pi$.

Paper: `rn_collapse_paper.pdf` (source `rn_collapse_paper.tex`) documents the Reissner–Nordström collapse
animation equation by equation in the same series style as the other two volumes (23 pages, 10 figures,
5 tables, Appendix B with a clickable inventory of all 26 numbered equations): Reissner–Nordström metric
and electric field, horizons and thermodynamics, photon sphere, ingoing Eddington–Finkelstein chart,
Israel junction conditions, closed-form thin-shell trajectory, null rays, redshift and wave-train laws,
a panel-by-panel dictionary and numerical checks.  The static figures `rn_collapse_figures/rn_geometry.{pdf,png}`
and `rn_functions.{pdf,png}` are regenerated by `python3 results/make_rn_paper_figures.py`; the phase figures
`rn_collapse_figures/rn_phase{1..6}_{initial,outer,inner,singularity,observables,sampling}.pdf` are regenerated by
`python3 results/make_rn_phase_figures.py` and are Figures 5–10 referenced in Sections 9.1–9.8.
Preview: `rn_collapse_paper_preview.png`.

Three panels: **A** spacetime diagram in ingoing Reissner–Nordström Eddington–Finkelstein coordinates
$(v,r)$ — star worldtube, outer and inner horizons, timelike singularity, escaping (teal) and trapped
(crimson) radial null rays; **B** spatial slice — the charged star disc with surface charges, radial
electric-field arrows, horizon circles and photon wavelets coloured by the surface redshift; **C** arrival
at infinity — $1+z=1/(\sqrt{f+\dot R^2}+\dot R)$ versus retarded time $u_{\rm ret}$ on a log scale with
the late-time law $1+z\sim 0.0025537\,e^{\kappa u_{\rm ret}}$ and a stretched wave train.

## Collapse of a rotating charged star into a Kerr–Newman black hole (animation)

`kn_collapse.gif` / `kn_collapse.mp4` / `kn_collapse_poster.jpg`
Regenerate: `python3 results/kn_collapse_animation.py` (frames go to `.scratch/kn_frames/`).
Four stills in `kn_collapse_figures/frame_eta{0000,0949,1666,2319}.png`.

Units $G=c=1$, $M=1$, $a/M=0.6$, $Q/M=0.6$ (subextremal: $a^2+Q^2=0.72<1$).  Exact Kerr–Newman
exterior: $\Sigma=r^2+a^2\cos^2\theta$, $\Delta=r^2-2Mr+a^2+Q^2$, $\mathcal A=(r^2+a^2)^2-a^2\Delta\sin^2\theta$;
horizons $r_\pm=M\pm\sqrt{M^2-a^2-Q^2}=1.52915M,\,0.47085M$; ergosphere
$r_E(\theta)=M+\sqrt{M^2-Q^2-a^2\cos^2\theta}$ ($r_E(\pi/2)=1.8M$, $r_E(0)=r_+$);
$\Omega_H=a/(r_+^2+a^2)=0.222362/M$, $\kappa=\sqrt{M^2-a^2-Q^2}/(r_+^2+a^2)=0.196105/M$,
$A=4\pi(r_+^2+a^2)=33.9078M^2$, $\Phi_H=Qr_+/(r_+^2+a^2)=0.34003$;
frame dragging $\omega=a(2Mr-Q^2)/\mathcal A$; ZAMO lapse $\alpha=\sqrt{\Sigma\Delta/\mathcal A}$.
Kerr–Schild oblate coordinates $\rho=\sqrt{r^2+a^2}\sin\theta$, $z=r\cos\theta$; the ring singularity
$r=0,\theta=\pi/2$ is the circle $\rho=a=0.6M$ in the equatorial plane.

**Collapse model (not a solution of the rotating charged Einstein–Maxwell equations).**  The star surface
is the homologous family of oblate spheroids $r=R(\eta)$ with $R(\eta)=4M\cos^2(\eta/2)$,
$0\le\eta\le\pi$: equatorial Kerr–Schild radius $\rho_s=\sqrt{R^2+a^2}$, polar radius $R$.  It crosses
the equatorial ergosphere ($R=1.8M$) at $\eta=1.67096$, the outer horizon ($R=r_+=1.52915M$) at
$\eta=1.80845$, the inner horizon ($R=r_-=0.47085M$) at $\eta=2.44118$, and flattens onto the disk $r=0$
bounded by the ring at $\eta=\pi$.  No closed-form rotating charged collapse matched to Kerr–Newman is
known; every Kerr–Newman quantity drawn is exact.

Paper: `kn_collapse_paper.pdf` (source `kn_collapse_paper.tex`) documents the Kerr–Newman collapse animation
equation by equation in the same series style as the other three volumes (23 pages, 10 figures, 5 tables,
Appendix B with a clickable inventory of all 25 numbered equations): Kerr–Newman metric in Boyer–Lindquist
and Kerr–Schild form, horizons, ergosphere and thermodynamics, frame dragging and ZAMO lapse, oblate-spheroid
collapse model, equatorial photon orbits, electric-field arrows, wavelets and rotation phase, panel-by-panel
dictionary and numerical checks.  The static figures `kn_collapse_figures/kn_geometry.{pdf,png}` and
`kn_functions.{pdf,png}` are regenerated by `python3 results/make_kn_paper_figures.py`; the phase figures
`kn_collapse_figures/kn_phase{1..6}_{initial,ergosphere,outer,inner,observables,sampling}.pdf` are regenerated by
`python3 results/make_kn_phase_figures.py` and are Figures 5–10 referenced in Sections 9.1–9.7.
Preview: `kn_collapse_paper_preview.png`.

Three panels: **A** meridional Kerr–Schild slice — star, ergosphere, outer and inner horizons, ring points,
spin axis; **B** equatorial slice — rotating charged star disc, horizon/ergosphere/ring circles, surface
charges, electric-field arrows, photon wavelets coloured by $1/\alpha$, frame-dragging arrows; **C**
equatorial Kerr–Newman functions against $r/M$ — $1/\alpha$ (ZAMO redshift, log scale) and
$\omega/\Omega_H$, with a marker at the star surface $R(\eta)$.
