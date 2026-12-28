# Sources: archived inputs versus new material

## Archived inputs (read, not modified)

- `results/kk_roadmap.md`, Section 3.3 (Cluster C), item **C1**: records
  "Zero-energy small-bubble initial data and the conjecture 'negative $E$
  implies initial expansion'"; states it is not constructed and that
  arXiv:2507.22120 leaves both open.
- `results/kk_findings/d4_witten_bubble/report.md`:
  - Section 1, Q2 and Section 4.3 (gaps 4–5): the open question "does every
    time-symmetric KK bubble with negative energy start out expanding?" and
    the statement that zero-energy small-bubble data were not constructed.
  - Section 3.2: general $SO(3)\times U(1)$ time-symmetric metric
    $ds^2=f_1d\rho^2+\rho^2d\Omega_2^2+f_2d\varphi^2$ with
    $f_1=1/(\alpha\beta)$, $f_2=\alpha$; the Hamiltonian-constraint identity
    $-(\rho^2/2){}^{(4)}R=-1+h_1\beta+h_2\beta'$; the ADM energy formula
    $E=m+\mu$; the bolt curvature formula
    ${}^{(4)}R_{\theta\theta}(\rho_0)=1-\rho_0\alpha'(\rho_0)\beta(\rho_0)$
    (for $\alpha(\rho_0)=0$); the initial-acceleration formula
    $\ddot A=-8\pi{}^{(4)}R_{\theta\theta}(\rho_0)$; the Witten and
    Horowitz–Lu family checks.
  - Section 5.1–5.2: ledger and explicit list of what was not verified
    (zero-energy small bubbles and the "negative energy $\Rightarrow$
    expansion" conjecture).
- `results/kk_findings/d4_witten_bubble/sources/arxiv_src/2507.22120/Horowitz-Lu.tex`:
  the archived copy of Horowitz–Lu, *Arbitrarily Negative Energy for Small
  Kaluza–Klein Bubbles*, arXiv:2507.22120v2. In particular the open question
  at the end of Sec. 5 and the equations for the general metric, constraint,
  energy, and initial acceleration used above.

## External primary source checked during this run

- S. Corley and T. Jacobson, *Collapse of Kaluza–Klein Bubbles*,
  gr-qc/9403017 (Phys. Rev. D 49, R6261 (1994)), fetched as
  `https://arxiv.org/html/gr-qc/9403017v1` on 27 December 2026. Equations
  (5)–(7) give
  $\ddot A=4\pi g_{\theta\theta,tt}$,
  $g_{\theta\theta,tt}=-2R_{\theta t\theta t}
  =2(R_{\theta\theta}-{}^{(4)}R_{\theta\theta})$, and the
  vacuum form $\ddot A=-8\pi{}^{(4)}R_{\theta\theta}$ (their $G_4=1$
  conventions). Lemma 2 of `report.md` re-derives this from the fixed-point
  set of the $U(1)$ Killing field, Gaussian normal coordinates, and the
  Gauss–Codazzi evolution identity at $K_{ij}=0$; the sign was cross-checked
  symbolically against the metric $-dt^2+a(t)^2\delta_{ij}dx^idx^j$ in
  `verify.py`.
- Horowitz–Lu, arXiv:2507.22120v2, fetched/checked in the archived source
  copy above; the open question is quoted verbatim in `report.md`.

No other literature is used. No claim of literature priority is made.

## New material produced in this directory

- `report.md`: the explicit one-parameter family
  $\alpha(\rho)=1-\rho^{-7}$ with $\rho_0=1$; the integrating factor
  $e^{J(\rho)}=\rho((4+3\rho^{-7})/7)^3$; the closed-form
  $\beta(\rho)=Q(\rho)/e^{J(\rho)}$ with
  $Q(\rho)=\beta_0+\frac{64}{343}\rho-\frac{588}{4459}
  -\frac{16}{343}\rho^{-6}-\frac{36}{4459}\rho^{-13}$; the exact ADM energy
  $E(R)=\frac{147}{416}-\frac{7}{32R^2}$; the exact bolt curvature
  ${}^{(4)}R_{\theta\theta}(1)=1-\frac{4}{7R^2}$; the counterexample interval
  $\frac{4}{7}<R^2<\frac{13}{21}$; the rational point $R^2=3/5$ with
  $E=-7/624$ and $\ddot A=-8\pi/21$; and the exact zero-energy member
  $R^2=13/21$.
- `verify.py`: deterministic SymPy/SciPy/mpmath verification of every
  displayed formula in `report.md` and of the ODE solution.
- `verify_output.txt`: saved output of `verify.py`, ending with
  `ALL CHECKS PASSED`.

## Scope separation

The archived material supplies the definitions (KK ADM energy conventions,
Hamiltonian constraint setup, smooth-bolt condition, initial-acceleration
formula, and the open conjecture). The new material is the choice
$\alpha=1-\rho^{-7}$, its elementary integrating factor and closed-form
$\beta$, the exact energy and acceleration laws (4)–(5), and the resulting
counterexample interval (3). No archived file, script, or result under
`results/` was edited.
