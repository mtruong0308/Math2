# References and attribution note (m6)

## 1. Classical background used

These are standard tools or well-known model equations; no priority is claimed for them.

- Fractional calculus:
  - M. Caputo, *Linear models of dissipation whose \(Q\) is almost frequency independent–II*, Geophys. J. R. Astron. Soc. **13** (1967), 529–539.
  - S. G. Samko, A. A. Kilbas, O. I. Marichev, *Fractional Integrals and Derivatives: Theory and Applications*, Gordon and Breach, 1993.
  - I. Podlubny, *Fractional Differential Equations*, Academic Press, 1999.
  - K. Diethelm, *The Analysis of Fractional Differential Equations*, Lecture Notes in Mathematics 2004, Springer, 2010.
  - A. A. Kilbas, H. M. Srivastava, J. J. Trujillo, *Theory and Applications of Fractional Differential Equations*, Elsevier, 2006.
  - Laplace transform of Caputo derivatives and principal-branch \(s^\alpha\): standard; e.g. Podlubny, Ch. 2; Diethelm, Ch. 3.
  - Argument principle/Rouché theorem on the principal cut plane: standard one-variable complex analysis.

- Rate-and-state friction and spring-slider stability:
  - J. H. Dieterich, *Modeling of rock friction 1. Experimental results and constitutive equations*, J. Geophys. Res. **84** (1979), 2161–2168.
  - A. Ruina, *Slip instability and state variable friction laws*, J. Geophys. Res. **88** (1983), 10359–10370.
  - J. R. Rice and A. L. Ruina, *Stability of steady frictional slipping*, J. Appl. Mech. **50** (1983), 343–349.
  - C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press, 2002.
  - The classical quasistatic velocity-weakening threshold \(k_c=(b-a)\sigma/D_c\) and the aging/slip laws used in Section 2 are standard; the fractional-order extension and exact boundary theorem are proved here.

- Fractional linear stability:
  - D. Matignon, *Stability results for fractional differential equations with applications to control processing*, Computational Engineering in Systems Applications, 1996.
  - The treatment here is deliberately elementary (argument principle on the principal branch) and does not rely on general fractional stability black boxes.

## 2. Prior accepted project inputs used (not re-proved)

- `results/open_problem_7_2_findings.md`:
  - Sonine-pair definitions, the power pair \(h_\alpha,h_{1-\alpha}\), and the fundamental identity for Caputo-type Sonine derivatives.
  - Existence/uniqueness of Sonine partners under the stated classes; in particular the explicit bounded-DC-gain pair \(\kappa_\mu(t)=e^{-\mu t}/\sqrt{\pi t}\), \(k_\mu(t)=\kappa_\mu(t)+\sqrt{\mu}\,\mathrm{erf}(\sqrt{\mu t})\) with transforms \(K_\mu(\lambda)=1/\sqrt{\lambda+\mu}\) and \(\sqrt{\lambda+\mu}/\lambda\) used in Example 6.3.
  - Non-CM positive passive Sonine pairs (not needed for the exact theorem, but relevant to the open general-Sonine classification).

- `results/open_problem_7_3_findings.md`:
  - Physical-admissibility dictionary, work-passivity criteria, and the distinction between kernel positivity, complete monotonicity, storage/loss inequalities, and passivity. Used only as background for the interpretation of the Sonine DC-gain obstruction; no passivity theorem of that investigation is reproved or reused as a black box here.

- `results/fractional_calculus_survey.tex`:
  - Standard definitions of Caputo/RL/Sonine operators and the caution that fractional-order initial-value problems depend on the chosen derivative and branch. The report keeps all function spaces and Laplace branches explicit.

## 3. Results proved in this report (no literature-priority claim)

1. Dimensionless fractional Dieterich–Ruina model (2.13) with Caputo aging and its exact linearized characteristic function (2.16)–(2.17).
2. Exact imaginary-axis reduction to the quadratic \(Q_\alpha(z)=0\) (Lemma in Section 3.1) and the closed-form critical pair \(y_H(\alpha),\varkappa_c(\alpha)\).
3. Exact right-half-plane root-count trichotomy (Theorem 3.1), including the \(b\le a\) case for every stiffness, the velocity-weakening threshold \(\varkappa_c(\alpha)\), simplicity of the boundary pair, and the crossing sign \(\Re(\mathrm d\lambda/\mathrm d\varkappa)<0\).
4. Exact reduction at \(\alpha=1\) to \(k_c=(b-a)\sigma/D_c\), and the exact family \(b=2a\):
   \(y_H=1\), \(\varkappa_c(\alpha)=a\tan(\pi\alpha/4)\).
5. Singular order limits \(\lim_{\alpha\downarrow0}\varkappa_c(\alpha)=0\) for \(a<b\le2a\), and \(+\infty\) for \(b>2a\); first variation at \(\alpha=1\); and the explicit non-monotonicity counterexample \(a=1,b=3\).
6. Identical linearization for the fractional slip law (4.15).
7. General Sonine-symbol characteristic function \(\mathcal F_K(\lambda;\varkappa)\) and boundary equation (6.7).
8. Proposition 6.2: exact small-stiffness instability criterion \(a<bA/(1+A)\) for nonnegative integrable Sonine kernels with finite DC gain \(A=K(0)\), and the unit-DC-gain explicit example yielding the \(b>2a\) threshold.

## 4. Verification and search status

- Symbolic and numerical checks are in `verify.py`; saved output is `verify_output.txt`.
- Web searches attempted through the available tools during this run returned HTTP 402 (`web_search_payment_required`). Therefore no systematic priority search against the published fractional rate-and-state friction literature was possible, and the report makes no claim that any result above is first in the literature. Classical model equations and standard complex-analysis/Sonine machinery are cited as background only.
