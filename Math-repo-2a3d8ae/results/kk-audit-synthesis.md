# Kaluza–Klein theory and summation over primes: independent audit, corrections and synthesis

**Member:** m8 (swarm `smxut12bf`), direction **d7** — independent audit and synthesis.
**Audited documents (read-only, in `results/`):** `kk-sum.md`, `kk-primes.md`, `kk-rh.md`, `kk-modular.md`, `kk-lorentz.md`, `kk-ctc.md`, `kk-6d-2time.md`, `kk-simul.md`, `kk-lit-review.md`, `kk-phi-lean.md`, and the scripts `kk_*.py`, `verify_kk_sum.py`, `phi_rapidity_check.py`, plus `results/lean/{phi_rapidity,amplitude_phi,phi_reciprocity,phi_refuted}.lean` and `results/tex/rapidity.tex`.

**How to read this report.** Every numbered *Result* is either a proof (marked **Proof**), a reproducible numerical certificate (marked **Certificate**, with script and printed output), or an explicitly labelled **Open/Conjecture**. Every displayed constant or asymptotic claim is tied to a script in this directory (`audit_stage*.py`, `check_ram.py`, `phi_consts.py`, `bigbox.py`); the captured stdout is in the matching `*.out` files. The errata found in the audited notes are collected in §11. All computations were done with `mpmath` (30–35 significant digits) or IEEE `float64`/`numpy`; tolerances are stated per item. Lean files were compiled with Lean 4.33.1 against the installed Mathlib.

---

## 0. Notation and conventions

* $P(s)=\sum_p p^{-s}$ (prime zeta), $\zeta(s)$ Riemann zeta, $\mu$ Möbius, $\Lambda$ von Mangoldt, $\chi_5$ the quadratic character of conductor $5$ ($\chi_5(1)=1,\chi_5(2)=\chi_5(3)=-1,\chi_5(4)=1$).
* Fourier transform $\hat f(\xi)=\int_{\mathbb R} f(x)e^{-2\pi i x\xi}\,dx$; Poisson summation $\sum_{n\in\mathbb Z}f(n)=\sum_{m\in\mathbb Z}\hat f(m)$.
* Ramanujan sum $c_m(P)=\sum_{r\bmod P,\ (r,P)=1}e^{2\pi i mr/P}=\sum_{d\mid (m,P)}d\,\mu(P/d)$, and $\varphi(P)=c_0(P)$.
* Prime heat trace $\Theta_p(t)=\sum_{p}e^{-tp^2}$ (two-sided: $2\sum_{p}e^{-tp^2}$ when only $p>0$ is meant; conventions stated where used). Spectral zeta $Z_p(s)=\sum_p p^{-2s}=P(2s)$.
* KK geometry: $\mathbb R^{1,p}\times T^n$ (Euclidean), $T^n=\prod_{a=1}^n\mathbb R/L_a\mathbb Z$, $D=p+n$; KK momenta $2\pi k_a/L_a$; one-loop effective action $\Gamma=-\tfrac12\operatorname{Tr}\log(-\Delta+m^2)$, free energy $F=\Gamma/\beta$.
* Indefinite torus: $Q(n_0,n_4)=\big(\frac{2\pi n_4}{L_4}\big)^2-\big(\frac{2\pi n_0}{L_0}\big)^2$, $r=L_4/L_0$, dimensionless $q=n_4^2-r^2n_0^2$, rapidity $\eta=\operatorname{artanh}(rn_0/n_4)$, $\eta_{\max}(k)=\operatorname{artanh}(r/k)$, chamber $n_4>r|n_0|$.
* $\varphi=(1+\sqrt5)/2$, $\psi=(1-\sqrt5)/2=-\varphi^{-1}$, $F_k$ Fibonacci numbers. $G=\beta(2)$ is Catalan's constant; $\beta(3)=\pi^3/32$.
* “Certificate” means: the script named prints the stated number and it matches to the stated tolerance.

---

## 1. Summary

The audited notes are largely correct in their main structural claims: Poisson resummation and the Bessel master formula, the Casimir values, the analytic continuation of $P(s)$ to $\Re s>0$ with natural boundary $\Re s=0$, the equivalence RH $\Leftrightarrow$ $P$ analytic on $\tfrac12<\Re s<1$, the non-existence of a finite prime-restricted KK Casimir energy, the convergence dichotomy for indefinite cone sums, the rapidity staircase and the golden-ratio amplitude of `results/tex/rapidity.tex`. The audit found **fifteen localised inaccuracies or unstated conventions** (E1–E15, §11), of which the substantive ones are:

* a factor-2/range ambiguity in the finite-sieve duality identity (E1) and a missing composite restriction plus boundary terms in the prime-extraction formula (E3);
* “measured” dual widths in `kk-modular.md` that are actually the script's input cutoffs, and a width formula that gives different numbers from those quoted (E2);
* the wrong power of $L$ in the large-$L$ finite-size correction of the free energy density (E5: the correction to $F/(AL)$ is $-\zeta(3)T/(2\pi L^3)$, not $-\zeta(3)T/(2\pi L^2)$; it falls as $L^{-3}$, as the note's own table shows);
* two slightly wrong quoted constants in `kk-rh.md`: $c(s\to\tfrac12)$ (E6) and the $\rho_1$ limit, which was evaluated at distance $10^{-4}$ instead of the limit (E7);
* in `kk-phi-lean.md` a missing $\varphi^3$ in the displayed formula for $\Sigma_*$ (E8) and an incorrect identification of the coefficient $5\sqrt5/(2\varphi^3\log\varphi)=2.742368\ldots$: it equals $a_\eta(\varphi)\cdot\frac{4}{\zeta(3)L(3,\chi_5)}$ with $a_\eta(\varphi)=0.7044788044\ldots$, so $a_\eta$, not $2.742$, is the coefficient of the literal rapidity-truncated chamber sum (verified by direct summation);
* in `kk-simul.md` the claim that the slope per $\ln N$ is $1/(2\ln\varphi)=1.0397$: $1/(2\ln\varphi)=1.039043\ldots$ is the unweighted density of chamber points per unit rapidity, while the weighted slope is $a_\eta=0.704479\ldots$ (E9);
* in `kk-ctc.md` four inverted null-winding pairs (E10), a false lower bound for $\pi$ (E11: $(22,7)$ gives $|7\pi-22|=0.008851<10^{-2}$), and a convergent of $\pi/3$ quoted for $\pi$ (E12);
* in `kk-6d-2time.md` an unstated unit choice behind $|Q|=4\pi^2$ (E14).

All four Lean files in `results/lean/` compile (exit 0, standard axioms only); `amplitude_phi.lean` formalises Steps 2–3 of the amplitude proof plus its algebraic interface, not the $O(1)$ bound or the class-number count (E15). The literature attributions checked are listed in §9; the natural-boundary result is Estermann (1928), *On a Problem of Analytic Continuation*, Proc. London Math. Soc. (2) **27**, 471–482, DOI 10.1112/plms/s2-27.1.471 (record verified via Crossref), and Kopp (2021), arXiv:1912.12364, is the standard reference for cone-restricted indefinite zeta functions.

---

## 2. Result 1 — Poisson–Ramanujan duality and finite sieve stages

### Result 1.1 (exact duality, corrected normalisation) {#r1}

Let $P\ge1$ and let $f\in L^1(\mathbb R)$ with $\hat f\in L^1(\mathbb R)$ (e.g. $f$ Schwartz). Then

$$\sum_{\substack{n\in\mathbb Z\\(n,P)=1}} f(n)\;=\;\frac1P\sum_{m\in\mathbb Z}\hat f\!\left(\frac{m}{P}\right)c_m(P). \tag{1.1}$$

**Proof.** By inclusion–exclusion, $\mathbf 1_{(n,P)=1}=\sum_{d\mid(n,P)}\mu(d)$, so

$$\sum_{\substack{n\in\mathbb Z\\(n,P)=1}} f(n)=\sum_{d\mid P}\mu(d)\sum_{k\in\mathbb Z}f(dk).$$

Poisson summation on the sublattice $d\mathbb Z$ gives $\sum_{k}f(dk)=\frac1d\sum_{m\in\mathbb Z}\hat f(m/d)$. Writing $N=mP/d$ and using $\sum_{d\mid P}\mu(d)\frac1d\sum_{m\in\mathbb Z}\hat f(m/d)=\sum_{N\in\mathbb Z}\hat f(N/P)\frac1P\sum_{e\mid(P,N)}e\,\mu(P/e)$ with $e=P/d$, the inner sum is $c_N(P)$. $\square$

**Corollary 1.2.** (i) If $P>1$ and $f$ is even, then $\frac{1}{2P}\sum_{m\in\mathbb Z}\hat f(m/P)c_m(P)=\sum_{n\ge1,(n,P)=1}f(n)$. (ii) For $P=1$: $\sum_{n\ge1}f(n)=\frac12\big(\sum_{m\in\mathbb Z}\hat f(m)-f(0)\big)$.

Indeed $0$ is not a unit for $P>1$, so the full sum is twice the positive one; for $P=1$ one must subtract the $n=0$ term.

**Certificate (script `check_ram.py`, `audit_stage1.py` §C; $f=e^{-tn^2}$, $t=0.37$, $c_m(P)$ by the divisor formula).** All entries agree to the digits shown (mpmath, 30 dps):

| $P$ | $\sum_{n\in\mathbb Z,(n,P)=1}f(n)$ | $\frac1P\sum_{m\in\mathbb Z}\hat f(m/P)c_m(P)$ | $\sum_{n\ge1,(n,P)=1}f(n)$ | $\frac1{2P}\sum_{m\in\mathbb Z}\hat f(m/P)c_m(P)$ |
|---|---|---|---|---|
| 1 | 2.9138961813586416536 | 2.9138961813586416536 | 0.956948090679320827 | 1.45694809067932083 |
| 30 | 1.3814686880214605729 | 1.3814686880214605729 | 0.690734344010730286 | 0.690734344010730286 |
| 210 | 1.3814686612747093192 | 1.3814686612747093192 | 0.690734330637354660 | 0.690734330637354660 |

The $(1/P)$-sum reproduces the full $\mathbb Z$-sum; the $(1/(2P))$-sum reproduces the positive sum for $P>1$ (for $P=1$ it is off by $f(0)/2=0.5$). **Erratum E1:** `kk-modular.md` eq. (1) displays $(1/(2P))$ against $\sum_{(n,P)=1}f(n)$ without stating that $n\ge1$ (and $P>1$); the script `kk_modular.py` uses `lhs = sum_{n=1}^{9000}` so its `/2` is correct, but the displayed identity is off by a factor 2 if $n\in\mathbb Z$ is intended.

### Result 1.2 (exact finite-sieve decomposition of the prime sum) {#r2}

Let $y\ge2$, $P_y=\prod_{p\le y}p$, and let $q$ be the least prime $>y$. Then for every $f$,

$$\sum_{p\ \mathrm{prime}} f(p)\;=\;\sum_{\substack{n\ge1\\(n,P_y)=1}}f(n)\;-\;f(1)\;+\;\sum_{p\le y}f(p)\;-\;\sum_{\substack{n\ge y^2,\ n\ \mathrm{composite}\\(n,P_y)=1}}f(n). \tag{1.2}$$

Equivalently, if the last sum is taken over all units $n\ge y^2$ (primes included), the primes $\ge y^2$ must be added back:

$$\sum_{p}f(p)=\sum_{\substack{n\ge1\\(n,P_y)=1}}f(n)-f(1)+\sum_{p\le y}f(p)-\sum_{\substack{n\ge y^2\\(n,P_y)=1}}f(n)+\sum_{p\ge y^2}f(p). \tag{1.2'}$$

The composite units in (1.2) are exactly the composites $n\ge q^2$ coprime to $P_y$ (all their prime factors are $\ge q$).

**Proof.** For $n\ge2$, $(n,P_y)=1$ says that every prime factor of $n$ exceeds $y$. Such an $n$ is either a prime $>y$, or a composite $n=ab$ with $a,b\ge q>y$, hence $n\ge q^2>y^2$. Conversely a composite $n\ge y^2$ coprime to $P_y$ has all prime factors $>y$. Therefore

$$\sum_{n\ge2,(n,P_y)=1}f(n)=\sum_{p>y}f(p)+\sum_{\substack{n\ \mathrm{composite}\\(n,P_y)=1}}f(n),$$

and the composite sum may be restricted to $n\ge y^2$ without changing it (every term has $n\ge q^2\ge y^2$). Adding $\sum_{p\le y}f(p)$ and subtracting $f(1)$ gives (1.2). For (1.2'), a unit $n\ge y^2$ is either composite or a prime $\ge y^2$, and every prime $\ge y^2$ is coprime to $P_y$, so $\sum_{n\ge y^2,(n,P_y)=1}f(n)=\sum_{\mathrm{comp},\,n\ge y^2,(n,P_y)=1}f(n)+\sum_{p\ge y^2}f(p)$; substituting into (1.2) gives (1.2'). $\square$

**Why the composite restriction matters (counterexample to the earlier form).** For $y=5$, $P=30$, $f=\mathbf 1_{\{29\}}$, one has $\sum_{n\ge1,(n,30)=1}f(n)=1$, $f(1)=0$, $\sum_{p\le5}f(p)=0$, but $\sum_{n\ge25,(n,30)=1}f(n)=1$ because $29$ itself is a prime unit $\ge25$; the unrestricted formula would give $1-1=0$ while $\sum_p f(p)=1$. This is why the last sum in (1.2) must be over **composite** $n$.

**Certificate (`audit_stage1.py` §C, regenerated).**
* $f=\mathbf 1_{\{29\}}$: (1.2) gives $U-f(1)+\sum_{p\le5}f(p)-(\text{composite tail})=1-0+0-0=1=\sum_p f(p)$; the unrestricted unit tail is $1$, confirming the counterexample.
* $f=\mathbf 1_{\{29,49,53\}}$ ($49=7^2$ composite, $53$ prime): units $=3$, $f(1)=0$, $\sum_{p\le5}=0$, composite tail $=1$ (only $49$), so (1.2) gives $3-1=2=\sum_{p\in\{29,53\}}f(p)$; (1.2') gives $3-0+0-(1+2)+2=2$ (unit tail $=3$, prime tail $\sum_{p\ge25}=2$).
* $f(n)=e^{-10^{-4}n^2}$ ($n\le20000$; tail beyond is $e^{-4\times10^4}$): $\sum_{p\le20000}e^{-10^{-4}p^2}=22.8649032204095227$, and both (1.2) and (1.2') reproduce it to relative error $1.4\times10^{-31}$. (The earlier check at $t=0.1$ could not see the prime term $e^{-0.1\cdot29^2}\approx3\times10^{-37}$, which is why it missed the defect; the new checks use weights that see $n=29$, $49$, $53$.)

### Result 1.3 (dual width) {#r3}

Take $f(x)=e^{-tx^2}$, so $\hat f(\xi)=\sqrt{\pi/t}\,e^{-\pi^2\xi^2/t}$. Truncating the dual sum (1.1) at $|m|\le M$ gives the error bound

$$\Big|\frac1P\sum_{|m|>M}\hat f(m/P)c_m(P)\Big|\;\le\;\frac{2\varphi(P)}{P}\sqrt{\frac{\pi}{t}}\;\frac{e^{-a(M+1)^2}}{1-e^{-2a(M+1)}},\qquad a=\frac{\pi^2}{tP^2}. \tag{1.3}$$

**Proof.** $|c_m(P)|\le\varphi(P)$ and $\hat f(m/P)=\sqrt{\pi/t}e^{-am^2}$; for $m\ge M+1$, $m^2-(M+1)^2\ge2(M+1)(m-M-1)$, so the geometric series sums to the stated bound. $\square$

For a target relative error $\varepsilon$ one needs $e^{-aM^2}\lesssim\varepsilon$, i.e. $M\gtrsim \frac{P\sqrt t}{\pi}\sqrt{\log(1/\varepsilon)}$. **Certificate (`audit_stage1.py` §C):** at $t=3$ and $\varepsilon=10^{-25}$ the bound gives $M=125.49$ for $P=30$ and $M=878.43$ for $P=210$; the simple formula $P\sqrt{40t}/\pi$ gives $104.607$ and $732.251$. **Erratum E2:** the “measured” widths $|m|\lesssim200$ ($P=30$) and $\lesssim2600$ ($P=210$) in `kk-modular.md` are the input cutoffs `mx` of `kk_modular.py`, not measurements; the true asymptotic width is the one above (and is linear in $P$ up to the $\sqrt{\log\varphi(P)}$ correction noted by member m4 in direction d3, `.ultramath/smxut12bf/m4/REPORT.md`: $M=O(P\sqrt t\sqrt{\log(1/\varepsilon)+\log\varphi(P)})$).

**Erratum E4 (conceptual):** `kk-modular.md` §0 says that $P(s)=\sum_p p^{-s}$ “has the Euler product”. It does not: $\prod_p(1+p^{-s})=\zeta(s)/\zeta(2s)=\sum_{n\ \mathrm{squarefree}}n^{-s}$. What $P(s)$ has is the *log-$\zeta$ representation* of Result 3.1, which is not an Euler product.

---

## 3. Result 2 — Analytic structure of $P(s)$

### Result 2.1 (Möbius–log $\zeta$ representation and continuation to $\Re s>0$) {#r4}

For $\Re s>1$,
$$\log\zeta(s)=\sum_{k\ge1}\frac{P(ks)}{k},\qquad P(s)=\sum_{k\ge1}\frac{\mu(k)}{k}\log\zeta(ks). \tag{2.1}$$
The second series converges locally uniformly on the open set
$$\{s:\Re s>0\}\setminus\Big(\{1/k:\mu(k)\ne0\}\cup\{\rho/k:\rho\ \text{a nontrivial zero of }\zeta,\ k\ge1,\ \mu(k)\ne0\}\Big),$$
and defines the analytic continuation of $P$ there. Its singularities in $\Re s>0$ are logarithmic branch points exactly at $s=1/k$ and $s=\rho/k$ (with multiplicity of $\rho$).

**Proof.** $\log\zeta(s)=\sum_{m\ge1}\frac1m\sum_p p^{-ms}=\sum_{m\ge1}P(ms)/m$ converges absolutely for $\Re s>1$. Möbius inversion in the variable $s\mapsto ks$ gives (2.1). Fix $\sigma_0>0$ and compact $K\subset\{\Re s>\sigma_0\}$. For $k>K_0:=2/\sigma_0$ one has $\Re(ks)>2$, so $\zeta(ks)=1+O(2^{-k\sigma_0})$ and $|\log\zeta(ks)|=O(2^{-k\sigma_0})$; the tail $\sum_{k>K_0}$ is analytic on $|s|$ bounded. Each term with $k\le K_0$ is analytic except where $ks=1$ (pole of $\zeta$, so $\log\zeta(ks)$ has a logarithmic singularity) or $ks=\rho$ (zero, $\log\zeta(ks)$ has a logarithmic singularity). $\square$

### Result 2.2 (natural boundary at $\Re s=0$) {#r5}

Every point of the imaginary axis is an accumulation point of singularities $\rho/k$; consequently $\Re s=0$ is a natural boundary of $P$.

**Proof.** Let $t\in\mathbb R$ and $\varepsilon>0$. By Riemann–von Mangoldt, $N(T)=\#\{\rho:0<\Im\rho\le T\}=\frac{T}{2\pi}\log\frac{T}{2\pi e}+O(\log T)$. For $k$ large, the interval $I_k=[kt-k\varepsilon,kt+k\varepsilon]$ (for $t=0$ take $[0,k\varepsilon]$) has length $2k\varepsilon$ and contains
$$N(kt+k\varepsilon)-N(kt-k\varepsilon)=\frac{2k\varepsilon}{2\pi}\log(k|t|)+o(\log k)\;\longrightarrow\;\infty$$
zeros (for $t=0$: $N(k\varepsilon)\to\infty$). Choose a zero $\rho=\beta+i\gamma$ with $|\gamma-kt|<k\varepsilon$. Then $|\rho/k-it|\le|\beta|/k+|\gamma/k-t|<1/k+\varepsilon$. Since $\beta\in(0,1)$ and $k\to\infty$, every neighbourhood of $it$ contains a singularity $\rho/k$ of $P$ by Result 2.1. $\square$

**Certificate (`audit_stage4.py` §4).** Over $k\le2000$ and the first $800$ zeros: $\min|\gamma/k-t|=3.71\times10^{-7}$ ($t=1$, $k=776$), $1.71\times10^{-6}$ ($t=2.5$, $k=369$), $1.02\times10^{-5}$ ($t=5$, $k=211$), $7.07\times10^{-3}$ ($t=0$, $k=2000$; the $1/k$ approach is visible). The original statement is Estermann (1928); the proof above is self-contained given Riemann–von Mangoldt.

### Result 2.3 (RH and PNT as statements about $P$) {#r6}

On $\{\Re s>\tfrac12\}$, $P(s)-\log\zeta(s)=\sum_{k\ge2}\frac{\mu(k)}{k}\log\zeta(ks)$ is analytic (for $k\ge2$, $\Re(ks)>1$ and $\zeta$ is zero-free there). Hence:
(a) RH $\iff$ $P$ extends analytically to $\{\tfrac12<\Re s<1\}$ $\iff$ $P$ has no singularity with real part in $(\tfrac12,1)$;
(b) PNT $\iff$ $\zeta$ is zero-free on $\Re s=1$ $\iff$ $P$ is analytic on $\{\Re s=1\}$ except at $s=1$.

**Proof.** (a) Any singularity of $P$ in $\tfrac12<\Re s<1$ is a singularity of $\log\zeta(s)$ there (*loc. cit.*), i.e. a zero $\rho$ with $\Re\rho>\tfrac12$. Conversely such a zero gives a singularity at $s=\rho$ (the $k=1$ term). RH is the assertion that no such zero exists; the functional equation reflects zeros with $\Re\rho<\tfrac12$ to $1-\rho$ with real part $>\tfrac12$. (b) Same argument on the line $\Re s=1$; PNT is equivalent to $\zeta(1+it)\ne0$ for $t\ne0$ (Hadamard–de la Vallée Poussin). $\square$

### Result 2.4 (exact constants at $s=1,\tfrac12,\rho_1$) {#r7}

With the continuous branch of $\log\zeta$ on $(0,\infty)$ (real on $(0,1)$; cf. the branch trap recorded in `kk-rh.md`):

1. **At $s\to1^+$:**
 $$P(s)=-\log(s-1)+c_1+O(s-1),\qquad c_1=\sum_{k\ge2}\frac{\mu(k)}{k}\log\zeta(k)=-0.31571845205389007685\ldots \tag{2.2}$$
 *Proof:* $\zeta(s)=\frac1{s-1}+\gamma+O(s-1)$ gives $\log\zeta(s)=-\log(s-1)+O(s-1)$; the series $\sum_{k\ge2}$ converges uniformly near $s=1$ because $\Re(ks)\ge2-\delta>1$.

2. **At $s\to\tfrac12^+$:**
 $$P(s)=\frac12\log\!\left(s-\frac12\right)+c_{1/2}+o(1),\qquad c_{1/2}=\frac12\log2+\log|\zeta(\tfrac12)|+\sum_{k\ge3}\frac{\mu(k)}{k}\log\zeta(k/2)=0.36126371135132857311\ldots \tag{2.3}$$
 *Proof:* the $k=2$ term is $-\tfrac12\log\zeta(2s)$ with $\zeta(2s)=\frac{1}{2(s-1/2)}+\gamma+O(s-\tfrac12)$, so $-\tfrac12\log\zeta(2s)=\tfrac12\log(s-\tfrac12)+\tfrac12\log2+O(s-\tfrac12)$; the $k=1$ term is $\log\zeta(\tfrac12)$ (the continuous branch is $\log|\zeta(\tfrac12)|$, since $\zeta(\tfrac12)<0$); the $k\ge3$ terms are analytic at $s=\tfrac12$ because $\Re(k/2)>1$.

3. **At the first zero $\rho_1=\tfrac12+14.134725141734693\ldots i$:**
 $$P(s)-\log(s-\rho_1)\;\longrightarrow\;\log\zeta'(\rho_1)+\sum_{k\ge2}\frac{\mu(k)}{k}\log\zeta(k\rho_1)=-0.5214343723596453\ldots+0.2411959164256349\ldots i. \tag{2.4}$$
 *Proof:* $\zeta(s)=\zeta'(\rho_1)(s-\rho_1)+O((s-\rho_1)^2)$, so $\log\zeta(s)=\log(s-\rho_1)+\log\zeta'(\rho_1)+o(1)$; the $k=2$ term is analytic near $\rho_1$ since $2\rho_1=1+2i\gamma_1\ne1$, and $k\ge3$ have $\Re(k\rho_1)=k/2>1$. $\square$

**Certificates (`audit_stage1.py` §B, `audit_stage10.py`).** All values to 20+ digits: $c_1=-0.31571845205389007685$; $c_{1/2}=0.36126371135132857311$ (direct evaluation of $P(\tfrac12+\delta)-\tfrac12\log\delta$ gives $0.36508970$, $0.36130201$, $0.36126409$ at $\delta=10^{-3},10^{-5},10^{-7}$, converging to $c_{1/2}$); the $\rho_1$ expression: direct values of $P(\rho_1+\delta)-\log\delta$ are $-0.52123268+0.24095648i$ ($\delta=10^{-3}$), $-0.52141411+0.24117193i$ ($10^{-4}$), $-0.52143417+0.24119568i$ ($10^{-6}$), $-0.5214343703+0.2411959140i$ ($10^{-8}$), matching (2.4) to $5\times10^{-9}$. **Errata E6, E7:** `kk-rh.md` quotes $c_{1/2}=0.3612675$ (off by $3.8\times10^{-6}$) and quotes the $\delta=10^{-4}$ value $-0.521414+0.241172i$ as the limit.

### Result 2.5 (values, verified) {#r8}

From `audit_stage1.py`, `audit_stage9.py`, `audit_stage10.py` (mpmath 30 dps; agreement to all quoted digits):

| quantity | value |
|---|---|
| $P(2)$ | $0.4522474200410654985065$ |
| $P(4)$ | $0.0769931397642468449426$ |
| $P(6)$ | $0.0170700868506365129541$ (rounds to the note's $0.0170700868506365130$) |
| $P(3/2)$ | $0.8495626836215664463509$ |
| $P(6/5)$ | $1.519768312818274648968$ |
| $P(9/10)$ | $1.8388316154446879656$ |
| $P(3/4)$ | $0.6149705292500156942$ |
| $P(3/5)$ | $-0.4297642149941957262$ |
| $P(0.65+12i)$ | $0.18716928825346845982-0.50565868887255352775\,i$ |
| $P(2)/\zeta(2)$ | $0.2749334633865255889$ |
| $P(4)/\zeta(4)$ | $0.07113691858969700718$ |
| $P(6)/\zeta(6)$ | $0.01677908612001468800$ |

The branch trap is confirmed: using the principal branch of $\log$ in (2.1) for real $s\in(\tfrac12,1)$ adds exactly $+i\pi$ (since only the $k=1$ term has $\zeta(s)<0$); `audit_stage1.py` prints $+3.14159265i$.

---

## 4. Result 3 — KK tower sums, Casimir energies and the two asymptotic regimes

### Result 3.1 (Poisson identity and Bessel master formula) {#r9}

For $s>0$,
$$\sum_{k\in\mathbb Z^n}e^{-s\sum_a(2\pi k_a/L_a)^2}=\frac{V_n}{(4\pi s)^{n/2}}\sum_{w\in\mathbb Z^n}e^{-\sum_a w_a^2L_a^2/(4s)},\qquad V_n=\prod_aL_a, \tag{3.1}$$
and, for $m>0$,
$$\Gamma=-\frac{V_pV_n}{\pi^{D/2}}\sum_{w\in\mathbb Z^n\setminus\{0\}}\Big(\frac{m}{2|w\!\cdot\!L|}\Big)^{D/2}K_{D/2}(m|w\!\cdot\!L|),\qquad \Gamma\Big|_{m=0}=-\frac12V_pV_n\pi^{-D/2}\Gamma\!\Big(\frac D2\Big)\sum_{w\ne0}\frac1{|w\!\cdot\!L|^D}. \tag{3.2}$$

**Proof.** (3.1) is Poisson summation on the Gaussian $g(x)=e^{-s\sum(2\pi x_a/L_a)^2}$ (as in `kk-sum.md` §2). Inserting (3.1) into $\Gamma=-\frac12\int_0^\infty\frac{ds}{s}\operatorname{Tr}e^{-s(-\Delta+m^2)}$ and using $\int_0^\infty s^{-1-D/2}e^{-m^2s-c/(4s)}ds=2(2m/\sqrt c)^{D/2}K_{D/2}(m\sqrt c)$ gives (3.2); the massless limit follows from $K_\nu(z)\sim2^{\nu-1}\Gamma(\nu)z^{-\nu}$. $\square$

**Certificate (`audit_stage9.py`, `audit_stage1.py` §A).** Identity (3.1) for $(n,s,L)\in\{(1,0.37,(1.3)),(2,0.52,(0.7,2.9)),(3,0.21,(0.4,1.1,3.3))\}$: max relative error $1.5\times10^{-36}$ (mpmath 35 dps, truncation $|k|\le16$, $|w|\le24$). Bessel identity at four $(D,m,c)$: max relative error $3.1\times10^{-31}$.

### Result 3.2 (exact Casimir values, re-certified) {#r10}

From (3.2) and $\zeta(2)=\pi^2/6$, $\zeta(4)=\pi^4/90$, $\zeta(3)$, $\beta(2)=G$, $\sum'_{\mathbb Z^2}(m^2+n^2)^{-2}=4\zeta(2)G$, $\sum'_{\mathbb Z^2}(m^2+n^2)^{-3}=4\zeta(3)\beta(3)=\pi^3\zeta(3)/8$:

| geometry | quantity | value | check |
|---|---|---|---|
| $(p,n)=(1,1)$, $m=0$ | $E=-\pi/(6L)$ | $-0.52359877559829887308/L$ | exact + $\zeta(-1)=-1/12$ |
| $(p,n)=(3,1)$, $m=0$ | $E/A=-\pi^2/(90L^3)$ | $-0.10966227112321509576/L^3$ | exact + $\zeta(-3)=1/120$ |
| $(p,n)=(2,2)$, $\beta=L$ | $F/A=-G/(3L^3)$ | $-0.30532186472573967168/L^3$ | $4\zeta(2)G=6.0268120396919401235$ |
| $(p,n)=(4,2)$, equal $L$, $m=0$ | $\Gamma/V_4=-\zeta(3)/(8L^4)$ | $-0.15025711289494928568/L^4$ | $\pi^3\zeta(3)/8=4.6589136156038434402$ |

**Certificate (`audit_stage1.py` §A):** all identities hold to $<10^{-27}$ where the reference is exact, and the direct box sum $\sum'_{|m|,|n|\le60}(m^2+n^2)^{-2}=6.02610973848$ approaches $4\zeta(2)G=6.02681203969194$ with the expected $O(1/N)$ tail.

### Result 3.3 (thermal–spatial symmetry and the two asymptotic regimes) {#r11}

The exact identity $\Gamma(\beta,L)=\Gamma(L,\beta)$ holds for the free one-loop determinant (it is a function of the multiset $\{L_a\}$ only). For the 4D case $(p,n)=(2,2)$,
$$\frac FA=-\frac{L}{2\pi^2}\sum_{(k_0,k_1)\ne(0,0)}\frac{1}{(k_0^2\beta^2+k_1^2L^2)^2}. \tag{3.3}$$

**(i) $\beta\gg L$ (low temperature, fixed $L$):**
$$\frac FA=-\frac{\pi^2}{90L^3}-\frac{\zeta(3)}{2\pi}T^3-e^{-2\pi\beta/L}\Big(\frac{1}{\pi\beta^3}+\frac{2}{\beta^2L}\Big)+O\!\big(e^{-4\pi\beta/L}\big),\qquad T=\frac1\beta. \tag{3.4}$$
*Proof/derivation.* Split off $k_0=0$: $-\frac L{2\pi^2}\sum_{k_1\ne0}(k_1^2L^2)^{-2}=-\zeta(4)/(\pi^2L^3)=-\pi^2/(90L^3)$. For $k_0\ne0$ apply Poisson in $k_1$: with $a=|k_0|\beta$ and $\omega_w=2\pi w/L$,
$\sum_{k_1}(k_0^2\beta^2+k_1^2L^2)^{-2}=\frac1L\sum_w\frac{\pi}{2a^3}(1+a|\omega_w|)e^{-a|\omega_w|}$.
The $w=0$ term gives $-\frac{\zeta(3)}{2\pi\beta^3}=-\frac{\zeta(3)}{2\pi}T^3$; the four terms $w=\pm1,k_0=\pm1$ give $-e^{-2\pi\beta/L}(1/(\pi\beta^3)+2/(\beta^2L))$; all other terms are smaller. $\square$

*Certificate (`audit_stage7.py`).* Comparing (3.3) (evaluated by the Poisson series, 40 Matsubara terms, 2000 winding terms) with the two-term expansion at $L=1$: the residual divided by the predicted $-e^{-2\pi\beta}(1/(\pi\beta^3)+2/\beta^2)$ equals $1.0002,\,1.0000,\,1.0000,\,1.0000$ at $\beta=1.5,2,2.5,3$; at $\beta=L=1$, $F/A=-0.3053218647257397=-G/3$ to 16 digits.

**(ii) $L\gg\beta$ (large circle at fixed $T$):**
$$\frac FA=-\frac{\pi^2T^4L}{90}-\frac{\zeta(3)T}{2\pi L^2}+O\!\big(e^{-2\pi L/\beta}\big),\qquad\text{so}\qquad \frac{F}{AL}=-\frac{\pi^2T^4}{90}-\frac{\zeta(3)T}{2\pi L^3}+O\!\big(e^{-2\pi L/\beta}\big). \tag{3.5}$$
*Derivation.* Split off $k_1=0$: $-\frac L{2\pi^2}\sum_{k_0\ne0}(k_0^2\beta^2)^{-2}=-\frac L{2\pi^2}\cdot\frac{2\zeta(4)}{\beta^4}=-\frac{\pi^2T^4L}{90}$ (the 4D Stefan–Boltzmann term). For $k_1\ne0$ apply Poisson in $k_0$: with $u=|k_1|L$ and $\omega_n=2\pi n/\beta$,
$\sum_{k_0}(k_0^2\beta^2+u^2)^{-2}=\frac1\beta\sum_n\frac{\pi}{2u^3}(1+u|\omega_n|)e^{-u|\omega_n|}$.
The $n=0$ term gives $-\frac L{2\pi^2}\cdot\frac{\pi\zeta(3)}{\beta L^3}=-\frac{\zeta(3)T}{2\pi L^2}$; the $n\ne0$ terms are $O(e^{-2\pi L/\beta})$. $\square$

*Certificate (`audit_stage7.py`).* $F/A$ at $\beta=1$ and $L=10,20,40$ equals $-\pi^2L/90-\zeta(3)/(2\pi L^2)$ to 14 digits; the relative deviation of $F/(AL)$ from $-\pi^2/90$ equals $1.7446/L^3$ at $L=10,20,40,80$ (ratios $-1.0000$ to the prediction $90\zeta(3)/(2\pi^3)=1.7445680821$). **Erratum E5:** `kk-sum.md` §5(iii) states the correction to $F/(AL)$ as $-\zeta(3)T/(2\pi L^2)$ and says the deviation falls like $L^{-2}$; the correction to $F/(AL)$ is $-\zeta(3)T/(2\pi L^3)$ and the deviation falls like $L^{-3}$ (the note's own table $1.7\times10^{-3},2.2\times10^{-4},2.7\times10^{-5}$ at $L=10,20,40$ is $L^{-3}$).

### Result 3.4 (prime restriction: no finite Casimir energy) {#r12}

(i) **$D=2$ momentum divergence.** With an exponential regulator,
$$\frac{2\pi}{L}\sum_p p\,e^{-\varepsilon p}\sim\frac{2\pi}{L}\frac{1}{\varepsilon^2\log(1/\varepsilon)},\qquad \varepsilon\to0^+. \tag{3.6}$$
*Proof:* partial summation against $\pi(x)\sim x/\log x$: $\sum_p p e^{-\varepsilon p}\sim\int_2^\infty x e^{-\varepsilon x}dx/\log x= \varepsilon^{-2}\int_{2\varepsilon}^\infty u e^{-u}du/\log(u/\varepsilon)\sim \varepsilon^{-2}/\log(1/\varepsilon)$. $\square$

*Certificate (`audit_stage1.py` §C).* $\varepsilon^2\log(1/\varepsilon)\frac{2\pi}{L}\sum_p p e^{-\varepsilon p}=6.0207234,\ 6.0567643,\ 6.0803212$ at $\varepsilon=10^{-4},3\times10^{-5},10^{-5}$, tending to $2\pi=6.2831853$ (the slow $\log\log$ convergence is expected). The local counterterm $L/(2\pi\varepsilon^2)$ cannot cancel this: it scales with $L$ while the remainder scales as $1/L$; the remainder after subtraction still diverges (e.g. $3.69\times10^9$ at $\varepsilon=10^{-5}$, $L=1$).

(ii) **No zeta regularisation.** The zeta-regularised Casimir energy would need $P(-D/2)$ with $-D/2\le-1$ ($D\ge2$), below the natural boundary $\Re s=0$ of Result 2.2. **Erratum E13:** the general-power formula “$\varepsilon^{-(1+p)}/\log(1/\varepsilon)$” in `kk-primes.md` refers to a proper-time/heat-kernel cutoff; the momentum-exponential sum displayed there is the $p=1$ case, and for general $p$ the exponent depends on the regulator.

(iii) **Winding restriction.** For contrast, restricting the *winding* sum gives $2P(D)/L^D$ in place of $2\zeta(D)/L^D$; the ratios $P(D)/\zeta(D)$ are certified: $0.274933463386525589$, $0.0711369185896970072$, $0.0167790861200146880$ for $D=2,4,6$. The two-indices-prime double sum is $4\sum_{p,q\le4000}(p^2+q^2)^{-2}=0.151264285719$ (`audit_stage9.py`), matching the note's $0.1512642857192965$.

(iv) **Prime heat trace.** $\Theta_p(t)\log(1/t)/\sqrt{\pi/t}=2.302943,\ 2.376294,\ 2.361585$ at $t=10^{-3},10^{-4},10^{-5}$ (script `audit_stage1.py`), consistent with the PNT asymptotic $2\sqrt{\pi/t}/\log(1/t)$ and the note's values.

---

## 5. Result 4 — Cone-restricted indefinite sums, rapidity envelope, and the $\varphi$ discrepancy

### Result 4.1 (convergence dichotomy) {#r13}

Let $Q(n_0,n_4)=(2\pi n_4/L_4)^2-(2\pi n_0/L_0)^2$, $r=L_4/L_0>0$.
(a) On a proper cone $C$ ($\overline C\setminus\{0\}$ away from both null rays), $Q\asymp|n|^2$, so $\sum_{C\setminus\{0\}}|Q|^{-s}$ converges iff $\Re s>1$.
(b) For irrational $r$ the full chamber $\{n_4>r|n_0|\}$ diverges for every $s>0$: by Dirichlet, $|n_4-rn_0|<1/n_0$ infinitely often, so $|n_4^2-r^2n_0^2|\le2r+1$ along an infinite sequence and the summand does not tend to $0$.
(c) For rational $r=p/q$, the chamber (and the full lattice minus null vectors) converges absolutely for $\Re s>1$: $q^2n_4^2-p^2n_0^2$ is a nonzero integer on non-null lattice points, $|Q|\ge c>0$, and the number of solutions of $q^2n_4^2-p^2n_0^2=m$ is $O(d(m))$, so the sum is majorised by $\sum_m d(m)m^{-s}$.

This re-derives and sharpens the statements of `kk-simul.md`/`kk-lit-review.md`; the object is Kopp's partial indefinite zeta function (Kopp 2021). $\square$

### Result 4.2 (staircase jumps) {#r14}

For $r>0$ irrational and $s>0$, let $S(k)=\sum_{n_4>k|n_0|}(n_4^2-r^2n_0^2)^{-s}$ (dimensionless). As $k$ decreases past a rational $p/q>r$ (reduced), the family $(n_0,n_4)=(\pm qm,pm)$, $m\ge1$, enters and contributes
$$\Delta S=\frac{2\,\zeta(2s)}{(p^2-r^2q^2)^s}. \tag{5.1}$$
**Proof.** $n_4^2-r^2n_0^2=m^2(p^2-r^2q^2)$; summing over $m\ge1$ and both signs of $n_0$ gives (5.1). $\square$
*Certificate (`audit_stage2.py` §A; $r=\sqrt2$, $s=3$, dimensionless):* crossing $3/2,10/7,13/9$ gives measured jumps $2.0346861240$, $0.2543357654$, $0.0059320295$ against $2\zeta(6)/(p^2-2q^2)^3=2.0346861240$, $0.2543357655$, $0.0059320295$; ratios $1.0000000000$, $0.9999999997$, $0.9999999989$.

### Result 4.3 (subcone values and the $\sqrt2$ amplitude) {#r15}

For $r=\sqrt2$, $s=3$, dimensionless $q=n_4^2-2n_0^2$: direct summation over $|n_0|\le500$ with tail control (`audit_stage2.py` §A) gives $S(k)=1.2867126205,\,1.2857050688,\,1.0248599585,\,1.0183876301$ at $k=1.5,1.6,2.0,3.0$, matching `kk-simul.md` ($1.2867126198,1.2857050687,1.0248599585,1.0183876301$) to $\le7\times10^{-10}$. $S(\infty)=\zeta(6)=1.017343061984449$; in physical units $L_4=\sqrt2$ this is $L_4^6/60480=1/7560=1.322751322751323\times10^{-4}$, as stated. The orbit amplitude
$$A=\sum_{\mathrm{orbits}}\frac1{q^3}=1.1520278413\ldots,\qquad a_\eta(\sqrt2)=\frac{A}{\log(1+\sqrt2)}=1.3070823283\ldots \tag{5.2}$$
is certified by `audit_stage8.py`: representatives $1\le n_4+n_0\sqrt2<3+2\sqrt2$ with $q>0$, Richardson extrapolation in $1/N^2$ of $A(N)$ from $N=50,\dots,3200$ gives $1.15202784126$ (note: $1.15202784$), and $A(N)/\log(1+\sqrt2)=1.30708232829$ (note: $1.307082$). The envelope $S(k)=\zeta(6)+a_\eta\operatorname{artanh}(\sqrt2/k)+O(1)$ holds with an $O(1)$ fluctuation of size up to the largest jump: at $k=1.5^+$ the difference is $-2.0347$, exactly minus the jump (5.1) at $3/2$; it decreases to $-1.55,-1.30,-1.14$ at $k=1.6,1.7,2.0$.

### Result 4.4 (the golden-ratio discrepancy resolved) {#r16}

Let $\varphi=(1+\sqrt5)/2$. Define
$$\sigma_*:=\frac{5\sqrt5}{8\varphi^3}\,\zeta(3)L(3,\chi_5)=a_\eta(\varphi)\log\varphi=0.3390035311938111574\ldots \tag{5.3}$$
Then (`phi_consts.py`, `audit_stage2.py` §B):
$$a_\eta(\varphi)=\frac{5\sqrt5}{8\varphi^3\log\varphi}\,\zeta(3)L(3,\chi_5)=0.7044788044263496476\ldots,\qquad \zeta(3)L(3,\chi_5)=1.0275480117416704481\ldots \tag{5.4}$$

**(a) Erratum E8.** `kk-phi-lean.md` prints $\Sigma_*=\frac{5\sqrt5}{8}\zeta(3)L(3,\chi_5)=0.3390035\ldots$; the printed formula is missing $\varphi^3$ (its numeric value $0.3390035$ is $\sigma_*$, whereas $\frac{5\sqrt5}{8}\zeta(3)L=1.4360420027$). With $\sigma_*$ as in (5.3), the note's $\Phi(T)=\frac{T}{2\log\varphi}\Sigma_*+O(1)$ is the one-sign sum (half the chamber), and $a_\eta=2\lim\Phi(T)/T=\sigma_*/\log\varphi$; the paper `results/tex/rapidity.tex` Theorem 13.1 states this correctly.

**(b) The coefficient $2.742368\ldots$.** (Independent corroboration: direction d1, member m7, `.ultramath/smxut12bf/m7/REPORT.md`, reports the same ratio $4/Z$ and the same missing $\varphi^{-3}$ in the display, with sharper rigorous bounds $0.404104$ and $0.808209$; their scripts were not re-run here.) The number
$$\frac{5\sqrt5}{2\varphi^3\log\varphi}=2.7423684202639802249\ldots=4\cdot 0.6855921050659950562\ldots \tag{5.5}$$
satisfies
$$\frac{5\sqrt5/(2\varphi^3\log\varphi)}{a_\eta(\varphi)}=\frac{4}{\zeta(3)L(3,\chi_5)}=3.8927621427830814585\ldots \tag{5.6}$$
(exact to 30 digits). The single Fibonacci coset contributes $(2\varphi/\sqrt5)^{-3}/\log\varphi=0.685592105066$; the full chamber amplitude is that times $\zeta(3)L(3,\chi_5)=1.027548\ldots$; hence (5.5) is what one gets if the arithmetic orbit sum $\sum_{d\in\mathcal D}N(d)^{-3}=\zeta(3)L(3,\chi_5)$ is replaced by its naive norm-$1$ count $4$. It is **not** the coefficient of the literal sum.

**(c) Direct verification that the literal chamber sum has coefficient $a_\eta$.** `bigbox.py` sums $S_{\rm box}(N)=\sum_{n_4>\varphi|n_0|,\ |n_0|\le N}q^{-3}$ ($q=n_4^2-\varphi^2n_0^2$; both signs of $n_0$; $n_4$ up to $\varphi N+8000+6|n_0|$) for $N$ up to $10^7$. Dyadic increments of $S_{\rm box}$: $0.0175,0.6671,0.6724,0.0166,0.6675,0.6720,0.6769,0.0175,0.6671,0.6729$ (oscillating because the dominant even-indexed Fibonacci points arrive with period $2\log\varphi$ in rapidity); the sum of the seven dyadic increments from $N=2000$ to $256000$ is $3.390$, and $3.390/\ln(128)=0.6987$; $S_{\rm box}(10^7)/\ln(10^7)=0.72197$, decreasing towards $a_\eta=0.70448$ with $O(1)/\ln N$ corrections. There is no evidence of $2.742$ or $1.0397$ as slopes.

**(d) The bound on $\Phi(T)$.** Direct summation of the one-cone sum $\Phi(T)=\sum_{n_0\ge1}\sum_{n_4>\varphi n_0/\tanh T}q^{-3}$ (`audit_stage2.py`; $N_{\max}=1200$) gives $\Phi(T)-T\sigma_*/(2\log\varphi)=-0.3105,-0.3293,-0.0200,-0.0557$ at $T=2,4,6,8$, inside the paper's bound $0.42$ for $T\ge1.1242$. For $S(k)=\zeta(6)+2\Phi(\operatorname{artanh}(\varphi/k))$, $S(k)-\zeta(6)-a_\eta T=-0.516,-0.782,-0.534,-0.424,-0.236,-0.115$ at $k=1.7,2,2.5,3,5,10$, inside the paper's bound $1.6$.

**(e) Erratum E9.** `kk-simul.md` §4b says the light-cone slope per $\ln N$ “alternates about the mean $1/(2\ln\varphi)=1.0397$”. Numerically $1/(2\ln\varphi)=1.03904346$ is the density of chamber points per unit rapidity (one sign), not the weighted slope of $q^{-3}$, which is $a_\eta=0.704479$; the quoted numbers $1.457\times10^{-4},1.425\times10^{-4},1.417\times10^{-4}$ are not reproducible in the stated normalisation.

**(f) Conclusion.** The coefficient $a_\eta(\varphi)=0.7044788044263496\ldots$ belongs to the literal rapidity-truncated chamber sum (equivalently $2\Phi(T)/T$); the number $2.7423684202639\ldots$ is $a_\eta(\varphi)\cdot 4/(\zeta(3)L(3,\chi_5))$ and belongs to the same sum with the arithmetic orbit sum replaced by the constant $4$.

### Result 4.5 (rational ratio $r=2$: exact value $2^{-9}$) {#r17}

With $\pi^{-6}$ included, the symmetric-box value of $\sum'(n_4^2-4n_0^2)^{-3}$ is exactly $2^{-9}$:
$$\sum_{\substack{(n_0,n_4)\in\mathbb Z^2\\ n_4^2\ne4n_0^2}}\frac{1}{(n_4^2-4n_0^2)^3}\;(\text{any exhaustion})=\;2\beta(3)^2=\frac{\pi^6}{512},\qquad \pi^{-6}\cdot 2\beta(3)^2=\frac1{512}=2^{-9}. \tag{5.7}$$
**Proof.** Set $u=n_4-2n_0$, $v=n_4+2n_0$. Then $(n_0,n_4)\mapsto(u,v)$ is a bijection of $\mathbb Z^2$ onto $\{(u,v)\in\mathbb Z^2:u\equiv v\pmod4\}$, and $n_4^2-4n_0^2=uv$. The sum is absolutely convergent because $\sum_{u\equiv v(4)}|uv|^{-3}\le(\sum_{u\ne0}|u|^{-3})^2<\infty$. It factors over residue classes:
$$\sum_{a=0}^3\Big(\sum_{\substack{u\in\mathbb Z\setminus\{0\}\\u\equiv a\ (4)}}u^{-3}\Big)^2.$$
The class sums vanish for $a=0,2$ by $u\mapsto-u$, and equal $\pm\beta(3)$ for $a=1,3$ (since $\sum_{k\in\mathbb Z}(4k+1)^{-3}=\sum_{k\ge0}(4k+1)^{-3}-\sum_{k\ge0}(4k+3)^{-3}=\beta(3)$). Hence the total is $2\beta(3)^2=2(\pi^3/32)^2=\pi^6/512$. $\square$
*Certificate (`audit_stage3.py`):* symmetric boxes $N=20,40,80$ give $1.87766396,1.87770697,1.87771247$; divided by $\pi^6$: $0.0019530737,0.0019531185,0.0019531242$ versus $2^{-9}=0.0019531250$. This confirms `kk-simul.md` §5b's $2^{-9}$.

### Result 4.6 (CTC/6D spot corrections) {#r18}

* **E10.** In `kk-ctc.md` §2 the null windings for $L_4/L_0=1,2,3/2,3/8,2/5$ are listed as $(n,m)=(1,1),(1,2),(2,3),(8,3),(5,2)$; the correct solutions of $mL_4=nL_0$ are $(1,1),(2,1),(3,2),(3,8),(2,5)$ (checked in `audit_stage3.py`).
* **E11.** The claim “for $\sqrt2$ and $\pi$ no $n,m\le60$ comes closer than $10^{-2}$” is true for $\sqrt2$ ($\min|m\sqrt2-n|=0.012193$ at $(41,29)$) and false for $\pi$: $(n,m)=(22,7)$ gives $|7\pi-22|=0.008851<10^{-2}$.
* **E12.** “355/339” is the convergent $355/339=1.04719755\ldots$ of $\pi/3$ (it gives $355^2-(\pi/3)^2 339^2=0.02140\ldots$); for $\pi$ the corresponding convergent is $355/113$ ($355^2-\pi^2\cdot113^2=0.02140\ldots$; cf. `kk-6d-2time.md`'s “$\approx0.021$”).
* **E14.** In `kk-6d-2time.md`, $|Q|=4\pi^2$ and $|Q|^{-3}=1.62525\times10^{-5}$ along the Pell sequence require $Q=(2\pi)^2(n_4^2-2n_0^2)$, i.e. $L_4=1$, $L_0=1/\sqrt2$ (ratio $\sqrt2$); with $L_0=1,L_4=\sqrt2$ one has $|Q|=2\pi^2$ and $|Q|^{-3}=1/(8\pi^6)=1.3002\times10^{-4}$. The script `kk_6d_2time.py` uses the former convention, so its numbers are self-consistent.
* The corrected statement in `kk-ctc.md` that for irrational ratio closed null *curves* exist for every ratio but closed null *geodesics* only for rational ratios is correct; the explicit null curve $\gamma'(s)=(1,0,\cos2\pi s,\sin2\pi s,0,0)$ has $|\gamma'|^2=0$ and displacement $(1,0,0,0,0,0)$.

---

## 6. Result 5 — Lean formalisation audit

All four files in `results/lean/` were copied read-only into this directory and compiled with `lean` 4.33.1 (Mathlib on `LEAN_PATH`), exit code 0, no `sorry`:

| file | compile | content / axioms |
|---|---|---|
| `phi_rapidity.lean` | exit 0, 276 lines | 11 theorems (`sub_G`, `abs_sub_G`, `qFib_closed`, `qFib_exact`, `qFib_bound`, `E_eq`, `E_closed`, `E_pos`, `Etwo_ratio`, `rapidity_spacing`, `eta_spacing`), all `[propext, Classical.choice, Quot.sound]` |
| `amplitude_phi.lean` | exit 0, 768 lines | Steps 2–3 of Thm 13.1 plus algebraic interface (`chamber_decomposition`, `X_iter`, `E_iter`, `Z_iter`, `Q_iter`, `Qinf_eq`, `Q_monotone`, `Q_tendsto`, `eta_bounds`, `eta_strictMono`, `count_bounds`, `eta_smul`, `Q_smul`, `Q_smul_inv_cube`, `Fund.*`, `Qinf_cube_eq`, `Qinf_eq_paper`, `amplitude_constant`) |
| `phi_reciprocity.lean` | exit 0, 351 lines | `Q_swap`, `stair_reciprocity`, `box_reciprocity`, `reciprocity_limit`, `reciprocity_limit_iff`, `special_form_iff`, `stair_reciprocity_phi`, `fract_shift` |
| `phi_refuted.lean` | exit 0, 418 lines | arithmetic of $\mathbb Z[\varphi]$ and the conditional ratio statements of Cor. 14.6 |

*Outputs:* `lean_phi.out`, `lean_amplitude_phi.out`, `lean_phi_reciprocity.out`, `lean_phi_refuted.out`.
**E15.** `kk-phi-lean.md` says its Lean file proves “ten statements” (the file has eleven named theorems) and describes the amplitude theorem as proved in the note; in fact `amplitude_phi.lean`'s own header states that the $O(1)$ bound (Step 4, summation over infinitely many orbits) and the class-number-one count (Step 5, $\#\{d\in\mathcal D:N(d)=N\}=\sum_{e\mid N}\chi_5(e)$) are **not** formalised. The full analytic proof is the paper proof in `results/tex/rapidity.tex`; the Lean part certifies the algebraic renormalisation and the constant interface.

---

## 7. Statement-level dependency graph

```
[Classical KK reduction D=4+n -> 4 on T^n]
  (Einstein frame action, tower masses, charge quantisation; direction d5)
        |
        v
[Poisson resummation on T^n, Bessel master formula]  <-- Result 3.1 (kk-sum.md §§2-3)
        |
        +--> Casimir energies, thermal/spatial duality, regimes beta>>L, L>>beta  (Result 3.2, 3.3)
        |
        +--> Prime restriction: replace sum_k by sum_{|k| prime}
                |
                +--> momentum tower: divergence eps^{-2}/log, no counterterm, no continuation (Result 3.4)
                |       |
                |       v
                |   P(s) = sum_p p^{-s}  <--- Möbius/log-zeta (Result 2.1)
                |       |
                |       +--> singularities 1/k, rho/k; natural boundary Re s=0 (Result 2.2)
                |       +--> RH <=> P analytic on 1/2<Re s<1; PNT <=> line Re s=1 (Result 2.3)
                |       +--> constants at s=1, 1/2, rho_1 (Result 2.4)
                |       +--> values P(2), P(4), P(6), ... (Result 2.5)
                |
                +--> winding restriction: 2P(D)/L^D (contrast ensemble) (Result 3.4(iii))
                |
                +--> finite sieve stages: exact Poisson-Ramanujan duality (Result 1.1)
                |       +--> exact sieve decomposition of prime sums (Result 1.2)
                |       +--> dual width ~ P sqrt(t log(1/eps))/pi (Result 1.3)
                |       +--> limit P->infinity loses uniform locality (d3/m4)
                |
                +--> second quantisation / primon gas: zeta(beta)=prod_p(1-p^{-beta})^{-1},
                |       log zeta = sum_k P(k beta)/k, Hagedorn at beta=1 (direction d4)
                |
                +--> explicit formula: primes <-> zeros; Weil positivity <=> RH (direction d6)
                
[Indefinite/Lorentzian torus]  Q = (2 pi n4/L4)^2 - (2 pi n0/L0)^2
        |
        +--> timelike circle: cot/sin sums, poles, tachyons, CTCs, imaginary temperature (kk-lorentz.md)
        +--> closed null curves/geodesics: rational ratios (kk-ctc.md; Result 4.6)
        +--> cone restriction: convergence iff Re s>1; full chamber dichotomy (Result 4.1)
        +--> staircase jumps 2 zeta(2s)/(p^2-r^2q^2)^s (Result 4.2)
        +--> rapidity envelope S(k)=a_eta eta_max+O(1):
                |-- r = sqrt2: A=1.1520278413, a_eta=1.3070823283 (Result 4.3)
                |-- r = phi: a_eta=0.7044788044263496, sigma_*=0.3390035311938112,
                |            2.742368420264 = (4/(zeta(3)L(3,chi5))) a_eta (Result 4.4)
                |-- rational r=2: 2 beta(3)^2/pi^6 = 2^{-9} (Result 4.5)
```

## 8. What is new, what is re-derivation, what is numerical

**Re-derivations (proofs given here, agreeing with the notes after correction):** Results 1.1, 1.2, 2.1, 2.2, 2.3, 3.1, 3.2, 3.3, 3.4(i), 4.1, 4.2, 4.4(a)-(b), 4.5, 4.6.

**New or sharpened statements:**
* Result 1.1 exact range/normalisation statement (and the $P=1$ corollary); Result 1.2 exact composite restriction and boundary terms in the sieve decomposition; Result 1.3 explicit truncation bound (with the $O(P\sqrt t\sqrt{\log(1/\varepsilon)+\log\varphi(P)})$ refinement communicated by member m4).
* Result 2.2 self-contained natural-boundary proof from the Riemann–von Mangoldt density; Results 2.4 exact constants $c_{1/2}$ and the $\rho_1$ limit with explicit formulas.
* Result 3.3 the two asymptotic regimes with the corrected power $L^{-3}$ for $F/(AL)$ and the verified exponential correction in $\beta\gg L$.
* Result 4.4 the exact identity $5\sqrt5/(2\varphi^3\log\varphi)=\frac{4}{\zeta(3)L(3,\chi_5)}a_\eta(\varphi)$ and the direct numerical determination that the literal chamber sum has slope $a_\eta=0.7044788\ldots$, not $2.742\ldots$; Result 4.5 the exact evaluation $\sum'(n_4^2-4n_0^2)^{-3}=2\beta(3)^2=\pi^6/512$.
* §11 errata list.

**Only numerical (no proof attempted):** the Richardson extrapolation of the $\sqrt2$ orbit amplitude $A$ (Result 4.3); the evaluations of $\Phi(T)$ and $S(k)$ at finite $T,k$ (Result 4.4(d)); the validation of the truncation bounds; the enumeration of zeros in the natural-boundary check; the CTC/6D spot checks.

**Open/conjecture:** none of the audited main claims is left as an open conjecture by this audit, but two points remain outside the audited scope: (i) the existence of the limit $a_\eta(r)$ for general badly approximable $r$ (the paper `rapidity.tex` discusses it; not independently verified here); (ii) a proof that the class-number-one count used in Theorem 13.1 holds for all $N$ beyond the checked range (the paper proves it via $\#\{d\in\mathcal D:N(d)=N\}=\sum_{e\mid N}\chi_5(e)$; I checked it for $N\le40000$ indirectly through the value of $\zeta(3)L(3,\chi_5)$ and the orbit sum, not by exhaustive enumeration).

---

## 9. Verified literature ledger

Only sources whose content or bibliographic record was actually fetched/opened are listed. “Fetched” = retrieved in this session; “record” = bibliographic metadata from Crossref or Wikipedia raw text.

1. **Prime zeta function.** J. W. L. Glaisher, *On the sums of inverse powers of the prime numbers*, Quart. J. Math. **25** (1891) 347–362; C.-E. Fröberg, *On the prime zeta function*, BIT **8** (1968) 187–202, DOI 10.1007/BF01933420. Verified: Wikipedia “Prime zeta function” raw text (fetched) reproduces the Möbius/log-$\zeta$ identities, the continuation to $\Re s>0$, the natural boundary $\Re s=0$, and the digits $P(2)=0.45224\,74200\,41065\,49850\ldots$ (OEIS A085548), $P(4)=0.07699\,31397\,64246\,84494\ldots$ (A085964), $P(6)=0.01707\,00868\,50636\,51295\ldots$ (A085966), all matching my independent values.
2. **Natural boundary.** T. Estermann, *On a Problem of Analytic Continuation*, Proc. London Math. Soc. (2) **27** (1928) 471–482, DOI 10.1112/plms/s2-27.1.471 (Crossref record verified; also T. Estermann, *On Certain Functions Represented by Dirichlet Series*, Proc. LMS (2) **27** (1928) 435–448, DOI 10.1112/plms/s2-27.1.435). The statement that the imaginary axis is a natural boundary for prime-supported Dirichlet series is standard; modern restatements: L. Delabarre, *Extension of Estermann's theorem to Euler products associated to a multivariate polynomial*, arXiv:1001.3838 (abstract fetched: “we extend a well known result for one variable polynomials due to Estermann from 1928”). My Result 2.2 proves the prime-zeta case directly.
3. **Cone-restricted indefinite zeta functions.** G. S. Kopp, *Indefinite zeta functions*, Res. Math. Sci. (2021), arXiv:1912.12364v3 (abstract page fetched: indefinite zeta functions are Mellin transforms of Zwegers indefinite theta functions, with analytic continuation and functional equation; 35 pages; accepted in Research in the Mathematical Sciences). The quote of §1.4 in `kk-lit-review.md` (opened there) was not re-opened here; the object and the $\Re s>1$ restriction are consistent with the abstract and with Result 4.1.
4. **Explicit formula.** B. Riemann (1859), H. von Mangoldt (1895); A. Weil, *Sur les “formules explicites” de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund, Tome Supplémentaire (1952) 252–265; A. P. Guinand, *Fourier reciprocities and the Riemann zeta-function*, Proc. London Math. Soc. (2) **51** (1949) 401–414, DOI 10.1112/plms/s2-51.6.401 (Crossref record verified). Wikipedia “Explicit formulae for L-functions” (fetched) gives Weil's formula with $\Phi(1)+\Phi(0)-\sum_\rho\Phi(\rho)$ and the prime-power sum.
5. **Bost–Connes system.** J.-B. Bost and A. Connes, *Hecke algebras, type III factors and phase transitions with spontaneous symmetry breaking in number theory*, Selecta Math. (N.S.) **1** (1995) 411–457, DOI 10.1007/BF01589495 (Wikipedia “Bost–Connes system” raw text fetched; bibliographic record matches).
6. **Jacobi four-square theorem.** C. G. J. Jacobi (1834): $r_4(n)=8\sum_{d\mid n,\ 4\nmid d}d$, in particular $r_4(p)=8(p+1)$ (Wikipedia “Jacobi's four-square theorem” raw text fetched). For two squares, $r_2(p)=4(1+\chi_{-4}(p))$ is elementary (checked by hand and used only as context).
7. **Landau–Ramanujan constant.** E. Landau (1908), S. Ramanujan (1913): $b=\frac1{\sqrt2}\prod_{p\equiv3(4)}(1-p^{-2})^{-1/2}=0.7642236535\ldots$ (Wikipedia raw text fetched). Not used numerically in the audited claims.
8. **Lean/Mathlib.** Lean 4.33.1; the four files compile against the installed Mathlib with standard axioms `[propext, Classical.choice, Quot.sound]`. The Mathlib lemmas quoted by `phi_rapidity.lean` (`goldenRatio_sq`, `inv_goldenRatio`, `coe_fib_eq`, `fib_succ_sub_goldenRatio_mul_fib`, `tendsto_fib_succ_div_fib_atTop`) were exercised by the successful compilation.

*Not verified in this audit (do not cite as checked):* the contents of Cassels (1957) and Schmidt (1980) beyond their tables of contents (already flagged in `kk-lit-review.md`); Matsuda–Seki; the literature status of the rational/irrational dichotomy beyond the above.

---

## 10. Reproduction

All scripts are in `results/kk_audit/` (outputs `*.out` alongside). Run from `results/kk_audit/`:

```
python3 check_ram.py          # Ramanujan identity, P=1,30,210
python3 audit_stage1.py       # Poisson/Bessel/Casimir, P(s) constants, sieve, heat trace, divergence
python3 audit_stage2.py       # sqrt2 subcone, jumps, phi constants, Phi(T), S(k), CTC/6D spot
python3 audit_stage3.py       # coth/cot, character FE, CTC pairs/pi, rational r=2 sum
python3 audit_stage4.py       # coth/cot (mp.nsum), sqrt2 A(N), zeros density
python3 audit_stage7.py       # beta>>L and L>>beta asymptotics
python3 audit_stage8.py       # sqrt2 orbit amplitude and S(k) envelope
python3 audit_stage9.py       # Poisson 1.5e-36, P values/ratios, two-prime sum
python3 audit_stage10.py      # P(3/2), P(6/5), P(0.65+12i)
python3 phi_consts.py         # phi/L(3,chi5)/a_eta constants
python3 bigbox.py             # box sum S_box(N) at phi, N up to 1e7
```

Tested: Python 3.12, mpmath 1.3.x, numpy, sympy; Lean 4.33.1 via `lean <file>` for the copied `*_copy.lean` files; outputs in `*.out`.

---

## 11. Errata (summary table)

| # | location | statement in the note | correction | evidence |
|---|---|---|---|---|
| E1 | `kk-modular.md` eq. (1) | $\sum_{(n,P)=1}f(n)=\frac1{2P}\sum_m\hat f(m/P)c_m(P)$ | holds for $n\ge1$, $P>1$; for $n\in\mathbb Z$ the factor is $1/P$; $P=1$ needs $-\frac12f(0)$ | `check_ram.py`, Result 1.1 |
| E2 | `kk-modular.md` §1 | dual widths “200 vs 2600 at $t=3$” | input cutoffs `mx`; true $M\approx P\sqrt{t\log(1/\varepsilon)}/\pi$: 126, 878 (ε=1e−25) | `audit_stage1.py` §C |
| E3 | `kk-modular.md` §1 | $\sum_p f(p)=\sum_{(n,P)=1}f(n)-\sum_{n\ge y^2}(\text{corrections})$ | last sum over **composite** $n$ (equivalently add $+\sum_{p\ge y^2}f(p)$ to the unrestricted unit tail); also add $-f(1)+\sum_{p\le y}f(p)$ | Result 1.2; `audit_stage1.py` §C |
| E4 | `kk-modular.md` §0 | $P(s)$ “has the Euler product” | $P$ has none; $\prod_p(1+p^{-s})=\zeta(s)/\zeta(2s)$ | §2 |
| E5 | `kk-sum.md` §5(iii) | $F/(AL)$ correction $-\zeta(3)T/(2\pi L^2)$, falls $L^{-2}$ | $F/(AL)$ correction $-\zeta(3)T/(2\pi L^3)$, falls $L^{-3}$ ($F/A$ has $L^{-2}$) | Result 3.3, `audit_stage7.py` |
| E6 | `kk-rh.md` §2 | $c_{1/2}=0.3612675$ | $0.36126371135132857311\ldots$ | Result 2.4 |
| E7 | `kk-rh.md` §2 | $P-\log(s-\rho_1)\to-0.521414+0.241172i$ | limit $-0.5214343723596+0.2411959164256i$; quoted value is at $\delta=10^{-4}$ | Result 2.4 |
| E8 | `kk-phi-lean.md` §4 | $\Sigma_*=\frac{5\sqrt5}{8}\zeta(3)L(3,\chi_5)=0.3390035$ | $\Sigma_*=\frac{5\sqrt5}{8\varphi^3}\zeta(3)L(3,\chi_5)$; printed value was $\sigma_*$ | Result 4.4, `phi_consts.py` |
| E9 | `kk-simul.md` §4b | slope per $\ln N$ “about $1/(2\ln\varphi)=1.0397$” | $1/(2\ln\varphi)=1.039043$ is the point density; weighted slope $a_\eta=0.704479$; 1.457e−4 not reproduced | `bigbox.py`, Result 4.4(c) |
| E10 | `kk-ctc.md` §2 | null pairs $(1,1),(1,2),(2,3),(8,3),(5,2)$ | $(1,1),(2,1),(3,2),(3,8),(2,5)$ | `audit_stage3.py` |
| E11 | `kk-ctc.md` §2 | π: no $n,m\le60$ closer than $10^{-2}$ | false: $(22,7)$ gives 0.008851 | `audit_stage3.py` |
| E12 | `kk-ctc.md` §2 | “for π the convergent 355/339” | 355/339 is a convergent of π/3; for π use 355/113 | `audit_stage3.py` |
| E13 | `kk-primes.md` §2 | general $p$: $\varepsilon^{-(1+p)}/\log$ | regulator-dependent; displayed momentum sum is $p=1$ | Result 3.4(ii) |
| E14 | `kk-6d-2time.md` §3 | $|Q|=4\pi^2$, $|Q|^{-3}=1.62525\,10^{-5}$ along Pell | requires $L_4=1,L_0=1/\sqrt2$; with $L_0=1,L_4=\sqrt2$: $2\pi^2$, $1.3002\,10^{-4}$ | `audit_stage2.py` §C |
| E15 | `kk-phi-lean.md` §§1,4 | “ten statements”; amplitude proved in Lean | 11 theorems; `amplitude_phi.lean` covers Steps 2–3 + interface, not Steps 4–5 | §6, `lean_*.out` |

---

## 12. Proposed outline for a single deep-dive document

The dependency graph of §7 suggests the following self-contained chapter order; the numbered Results referred to are those of this report, and directions d4–d6 are the corresponding swarm directions.

1. **KK reduction $D=4+n\to4$ on $T^n$** — metric ansatz, Ricci decomposition, Weyl rescaling to Einstein frame, dilaton/gauge kinetic terms, charge quantisation, tower masses (direction d5).
2. **Free one-loop sums on $T^n$** — Poisson resummation (3.1), Bessel master formula, exact Casimir values (3.2), thermal–spatial duality and the two regimes (3.3).
3. **Restriction to prime momenta** — failure of the Poisson step, divergence and absence of a finite Casimir energy (3.4); winding-restricted contrast $2P(D)/L^D$.
4. **The prime zeta $P(s)$** — Möbius/log-$\zeta$ continuation (2.1), natural boundary at $\Re s=0$ (2.2), RH/PNT equivalences (2.3), exact constants at $1,\tfrac12,\rho_1$ (2.4), values (2.5).
5. **Finite sieve stages** — exact Poisson–Ramanujan duality (1.1), exact prime extraction (1.2), dual width (1.3); loss of uniformity as $P\to\infty$.
6. **Multiplicative weights and second quantisation** — primon Fock space, $\zeta(\beta)=\prod_p(1-p^{-\beta})^{-1}$, $\log\zeta(\beta)=\sum_kP(k\beta)/k$, Hagedorn singularity, canonical asymptotics (direction d4).
7. **Explicit formula and zeros as dual spectrum** — Guinand–Weil formula, Weil positivity $\Leftrightarrow$ RH, absence of a lattice/scale interpretation (direction d6).
8. **Indefinite/Lorentzian torus** — cot/sin sums, tachyons, CTCs (4.6), cone-restricted convergence dichotomy (4.1), staircase jumps (4.2), rapidity envelope (4.3), golden ratio (4.4), rational exact value $2^{-9}$ (4.5).
9. **Formalisation and computational certificates** — Lean audit (§6) and the scripts of §10.
10. **Errata, open problems, literature status** — §11, §8, §9.

**Statement inventory.** Numbered results: 1.1–1.3 (sieve duality), 2.1–2.5 ($P(s)$), 3.1–3.4 (KK sums and prime restriction), 4.1–4.6 (indefinite sums, rapidity, CTC), §6 (Lean); each carries a proof, a certificate, or an explicit scope label. **Cross-cutting dependencies:** 1 $\to$ 2 $\to$ 3 $\to$ \{4,5,6,7\}; 1 $\to$ 8; 9,10 cross-cutting. **Known gaps (explicitly open in this audit):** the limit $a_\eta(r)$ for general badly approximable $r$, and a Lean formalisation of Steps 4–5 of the golden-ratio amplitude (the paper proof is in `results/tex/rapidity.tex`).

*End of report.*
