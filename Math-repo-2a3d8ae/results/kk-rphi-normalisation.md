# The $r=\varphi$ cone-sum normalisation, with the Krein-paper coefficient

Deep-dive report (first item of the KK / prime-sum programme, swarm `smxut12bf`).
Certificate script: [kk_rphi_normalisation.py](kk_rphi_normalisation.py)
(`python3 results/kk_rphi_normalisation.py`, 40 digits).

## 1. The object

Let $\varphi=(1+\sqrt5)/2$, $q(n_0,n_4)=n_4^2-\varphi^2n_0^2$, and let the chamber
be $\mathcal C=\{n_4>\varphi|n_0|\}$ with the rapidity
$\eta(n_0,n_4)=\operatorname{artanh}(\varphi|n_0|/n_4)$. The one-cone sum is
$$\Phi(T)=\sum_{q\ge1}\ \sum_{\substack{p>\varphi q\\ \eta(p,q)<T}}\bigl(p^2-\varphi^2q^2\bigr)^{-3},
\qquad
S(k)=\sum_{n_4>k|n_0|}\bigl(n_4^2-\varphi^2n_0^2\bigr)^{-3},$$
and the rapidity slope is
$$a_\eta(\varphi):=2\lim_{T\to\infty}\frac{\Phi(T)}{T}\;=\;2\lim_{T\to\infty}\frac1T
\sum_{\substack{(n_0,n_4)\in\mathcal C\\0<\eta<T}}q^{-3},$$
the factor $2$ counting the two signs of $n_0$ (so $\lim\Phi(T)/T=a_\eta/2$).
`kk-phi-lean.md` and `tex/rapidity.tex` (Theorem `thm:amplitude`) prove
$$\Phi(T)=\frac{T}{2\log\varphi}\,\Sigma_*+O(1),\qquad
\Sigma_*=\frac{5\sqrt5}{8\varphi^3}\zeta(3)L(3,\chi_5)=0.3390035311938\ldots,$$
$$S(k)=\zeta(6)+a_\eta(\varphi)\operatorname{artanh}\frac{\varphi}{k}+O(1),\qquad
a_\eta(\varphi)=\frac{\Sigma_*}{\log\varphi}
=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)
=0.7044788044263496\ldots$$

## 2. The normalisation identity

Put
$$c:=\frac{5\sqrt5}{8\varphi^3\log\varphi}=\frac{(2\varphi/\sqrt5)^{-3}}{\log\varphi}
=0.6855921050659950562\ldots$$
Then, with $\zeta_{\mathbb Q(\sqrt5)}(3)=\zeta(3)L(3,\chi_5)$ and
$L(3,\chi_5)=5^{-3}\bigl[\zeta(3,\tfrac15)-\zeta(3,\tfrac25)-\zeta(3,\tfrac35)+\zeta(3,\tfrac45)\bigr]
=0.8548247666485430\ldots$:

| quantity | value | meaning |
|---|---|---|
| $c$ | $0.6855921050659950562\ldots$ | single-coset (dominant-orbit) coefficient $(2\varphi/\sqrt5)^{-3}/\log\varphi$ |
| $4c=\dfrac{5\sqrt5}{2\varphi^3\log\varphi}$ | $2.7423684202639802249\ldots$ | the "literal cone sum" log coefficient, four times the single coset |
| $\zeta_{\mathbb Q(\sqrt5)}(3)=\zeta(3)L(3,\chi_5)$ | $1.0275480117416704481\ldots$ | Dedekind zeta value (ideal-count weight $\sum_{e\mid N}\chi_5(e)$ against $N^{-3}$) |
| $a_\eta(\varphi)=\zeta(3)L(3,\chi_5)\,c$ | $0.7044788044263496476\ldots$ | rapidity slope of the chamber sum $S(k)$ (both signs) |
| $\Sigma_*=c\log\varphi\,\zeta(3)L(3,\chi_5)$ | $0.3390035311938111574\ldots$ | $\Phi(T)=T\,\Sigma_*/(2\log\varphi)+O(1)$ |

The identity that settles the normalisation is
$$\boxed{\;a_\eta(\varphi)=\zeta_{\mathbb Q(\sqrt5)}(3)\cdot c
=\zeta(3)L(3,\chi_5)\cdot\frac{5\sqrt5}{8\varphi^3\log\varphi}\;}$$
with
$$\frac{4c}{a_\eta(\varphi)}=\frac{4}{\zeta(3)L(3,\chi_5)}
=3.8927621427830814\ldots,\qquad
\frac{\zeta(3)L(3,\chi_5)}{4}=0.2568870029354176\ldots$$
So the ratio $3.893$ recorded between the "literal cone sum" coefficient
$5\sqrt5/(2\varphi^3\log\varphi)$ and $a_\eta(\varphi)$ is not a new constant: it is
exactly $4/\zeta_{\mathbb Q(\sqrt5)}(3)$. Equivalently
$a_\eta(\varphi)=\tfrac14\zeta_{\mathbb Q(\sqrt5)}(3)\cdot(4c)$: the rapidity sum carries the
arithmetic weight $\zeta(3)L(3,\chi_5)$ and sits at one quarter of the literal coefficient,
while $4c=4\,(2\varphi/\sqrt5)^{-3}/\log\varphi$ is four times the single-coset value.

## 3. Folding in the Krein paper

`results/tex/krein-paper.tex` (*Krein structures on an indefinite-mass Kaluza–Klein tower*)
is about this same tower:
$$P=-\partial_t^2+\Delta_{\mathbb R^3}+\partial_{x_4}^2-\partial_y^2+m^2
\quad\text{on }\mathbb R_t\times\mathbb R^3\times T^2,\qquad
M^2_{n_4n_0}=m^2+\Bigl(\frac{2\pi}{L_4}\Bigr)^2(n_4^2-r^2n_0^2),$$
the Laplace–Beltrami operator of a flat metric of signature $(2,4)$. Its abstract quotes
the coefficient as
$$a_\eta(\varphi)=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)
=0.7044788044263496\ldots,$$
and in general $a_\eta=2\zeta(6)P^+_D(3)/\log\varepsilon$ at $r=\sqrt D$; the twisted
amplitudes under the Krein gradings are the exact ratios $-5/16$, $-31/32$ at $\varphi$
and $-3/4$ at $\sqrt2$ for $(-1)^{n_4}$. The coefficient folded in here is therefore the
decomposition
$$a_\eta(\varphi)=\zeta(3)L(3,\chi_5)\,c,\qquad c=\frac{5\sqrt5}{8\varphi^3\log\varphi},$$
i.e. the Krein-paper $a_\eta$ is the $\zeta_{\mathbb Q(\sqrt5)}(3)$ weight times the
single-coset value $c$, not the literal cone-sum coefficient $4c$; the ratios
$-5/16,-31/32$ act on this $a_\eta$.

## 4. Resolution of the normalisation question (m7 report, folded in)

The full report is [kk-rphi-cone-sums.md](kk-rphi-cone-sums.md) (scripts `k1_normalisation.py`,
`k2_phi_certificate.py`, `k3_quadratic.py`, `cone_core.py`; certificates in `kphi_out/`).
Its answer:

* The **literal cone sum** $S(k)=\sum_{n_4>k|n_0|}q^{-3}$ has coefficient $a_\eta(\varphi)$
  (not $4c$): $S(k)=\zeta(6)+a_\eta\operatorname{artanh}(\varphi/k)+O(1)$, with the proved
  bound $0.808209$; the one-sign rapidity sum $\Phi^{\rm one}$ has slope $a_\eta/2$ and
  the chamber sum $\Phi^{\rm ch}$ has slope $a_\eta$.
* The number $\dfrac{5\sqrt5}{2\varphi^3\log\varphi}=4\dfrac{A}{\log\varphi}=2.7423684202639802\ldots$,
  with $A=(2\varphi/\sqrt5)^{-3}=5\sqrt5/(8\varphi^3)=0.329915\ldots$, is the
  **geometric single-orbit-per-sector coefficient**: four sectors, dominant-orbit limiting
  weight $A$ and rapidity density $1/\log\varphi$ per sector give $4A/\log\varphi$.
  It is not the coefficient of any unweighted lattice sum: it omits the arithmetic orbit
  sum $\zeta(3)L(3,\chi_5)$ (and the ray multiplicity $\zeta(6)$).
* Coefficients of the natural unweighted sums: the **full-lattice magnitude box**
  $\sum_{\max(|n_0|,|n_4|)\le\Lambda}|q|^{-3}\sim 4a_\eta\log\Lambda$ with
  $4a_\eta=2.8179152177053985902\ldots$; a one-chamber magnitude box $\sim a_\eta\log\Lambda$;
  the norm form $p^2-pq-q^2$ full box $\sim 4a_\eta/A=4\zeta(3)L(3,\chi_5)/\log\varphi=8.5413364\ldots$.
  The ratio is $4c/a_\eta=4/\zeta(3)L(3,\chi_5)=3.8927621427830815\ldots$ as in §2.
* The report also proves $|\Phi^{\rm one}_\varphi(T)-\frac{\Sigma_*}{2\log\varphi}T|\le0.404104$
  and $|S(k)-\zeta(6)-a_\eta\operatorname{artanh}(\varphi/k)|\le0.808209$ (so the constants
  $0.42$ and $1.6$ of `kk-phi-lean.md` are proved), and extends the amplitude theorem to all
  real quadratic $r$ with $r+r',rr'\in\mathbb Z$, including the shift identity
  $a_\eta(r+k)=\bigl(\frac{r}{r+k}\bigr)^3a_\eta(r)$ and certified tables for $r=\sqrt D$.
  Corrected here: the display in `kk-phi-lean.md` had $\Sigma_*=\frac{5\sqrt5}{8}\zeta(3)L(3,\chi_5)$
  missing a factor $\varphi^{-3}$ (correct: $\frac{5\sqrt5}{8\varphi^3}\zeta(3)L(3,\chi_5)=0.3390035311938\ldots$).

## 5. What is settled and what is not

* Settled (proved in `kk-phi-lean.md`/`rapidity.tex`, certified numerically here):
  $a_\eta=\zeta(3)L(3,\chi_5)c=0.7044788044263496\ldots$, $\lim\Phi(T)/T=a_\eta/2$,
  and $4c/a_\eta=4/\zeta(3)L(3,\chi_5)=3.8927621427830814\ldots$
* Settled here: the arithmetic reading of the discrepancy — it is the Dedekind zeta
  factor $\zeta_{\mathbb Q(\sqrt5)}(3)/4$, not a normalisation of $\eta$ and not a new
  transcendental constant.
* Open (assigned to the $r=\varphi$ member of `smxut12bf`): identify precisely which
  cutoff "$\lvert x\rvert\le L$" produces the coefficient $4c$ (the literal cone sum
  $\sum_{Q>0,\,|x|\le L}Q^{-3}$), and prove the corresponding $4c$ asymptotic; extend
  the identity to other quadratic irrationals.

* **Lean (19 December 2026).** The amplitude theorem is now unconditional in Lean: `results/lean/kk_fibre_complete/` (`FibreGlue.fibreIdentity_final` for (12.6), `FibreGlue.amplitude_phi_Phi_final` for $2\lim\Phi(T)/T=a_\eta(\varphi)$, `FibreGlue.amplitude_summary_final`).
