# Both members strictly positive in a Sonine pair with negative storage modulus

**Swarm:** `smy56pqk6`, member `m8` (direction `d1`).  
**Target:** the question explicitly left open in `results/friction_findings_ii/swarm_smy54hzfw_m8/report.md` (§ "Scope"): whether a Sonine pair \((\kappa,G)\) with **both** members nonnegative can have negative storage modulus \(E'_G(\omega)<0\) at some positive frequency. Earlier Part-II work produced a strictly positive power-singular kernel \(G\) with \(C_G\ge0\) and \(E'_G<0\), but its Sonine partner was not asserted to be nonnegative.

**Answer proved here.** Yes. There is an explicit rational-value Sonine pair \((\kappa,G)\) in \(C_{-1,0}(0,\infty)^2\) such that both \(G(t)>0\) and \(\kappa(t)>0\) for every \(t>0\), while
\[
E'_G\!\left(\frac{11}{60}\right)
=-\sqrt{\frac{11}{120}}\,\frac{29340910}{74191403}
=-0.119736\ldots<0.
\]
Moreover no simultaneous assertion about the sign of the loss modulus \(E''_G\) at the same frequency is needed for the conclusion; the pair already settles the storage part of the question while keeping both Sonine kernels strictly positive.

**Scope.** This is a counterexample theorem: it proves existence, with explicit constants and a complete proof of positivity. It does not classify all positive Sonine pairs, does not determine sharp positivity thresholds, and makes no literature-priority claim. No archived or accepted result is re-proved as new; inherited definitions and facts are listed in `sources.md`.

---

## 1. Definitions and inherited setting

On \((0,\infty)\) write
\[
h_\beta(t):=\frac{t^{\beta-1}}{\Gamma(\beta)}\quad(\beta>0),\qquad
(f*g)(t):=\int_0^t f(t-s)g(s)\,ds .
\]
We use the same class and convention as Part II of `results/friction_findings.tex` and `swarm_smy54hzfw_m8`:
\[
C_{-1,0}(0,\infty)=\{t^p f_1(t):-1<p<0,\ f_1\in C[0,\infty)\},
\]
a **Sonine pair** is \((\kappa,G)\in C_{-1,0}\times C_{-1,0}\) with \(\kappa*G=1\) on \((0,\infty)\). For a Laplace transform \(\widehat f(p)=\int_0^\infty e^{-pt}f(t)\,dt\), the complex modulus and its storage part are
\[
E_G(p):=p\widehat G(p),\qquad
E_G(i\omega)=E'_G(\omega)+iE''_G(\omega)\quad(\omega>0),
\]
with boundary values taken from \(\Re p>0\). In particular \(\widehat\kappa(p)\widehat G(p)=1/p\) implies \(\kappa*G=1\).

We use the classical fact (and only this) that for \(\Re\lambda>0\),
\[
F_\lambda(t):=\mathcal L^{-1}\!\left[\frac{p^{-1/2}}{p+\lambda}\right](t)
=\int_0^t h_{1/2}(t-s)e^{-\lambda s}\,ds,
\qquad h_{1/2}(t)=\frac1{\sqrt{\pi t}}.
\tag{1.1}
\]
This follows directly from the convolution theorem; no special-function theorem is needed below.

---

## 2. The rational multiplier and the two kernels

Define
\[
\boxed{\quad
P(p)=(p+9)\left(p^2+\frac{p}{200}+\frac1{30}\right),\qquad
Q(p)=(p+11)\left(p^2+\frac{p}{400}+\frac{17}{500}\right),
\quad}
\tag{2.1}
\]
and put
\[
R(p):=\frac{P(p)}{Q(p)}.
\]
Both \(P\) and \(Q\) are monic cubic polynomials. Their roots are explicit:
\[
\begin{aligned}
P(p)&=(p+9)\left(p+\frac1{400}-i\gamma_n\right)\left(p+\frac1{400}+i\gamma_n\right),
&\gamma_n^2&=\frac1{30}-\frac1{160000}=\frac{15997}{480000},\\
Q(p)&=(p+11)\left(p+\frac1{800}-i\beta_d\right)\left(p+\frac1{800}+i\beta_d\right),
&\beta_d^2&=\frac{17}{500}-\frac1{640000}=\frac{21759}{640000}.
\end{aligned}
\tag{2.2}
\]
In particular all six roots have strictly negative real part.

Define the two causal kernels by
\[
\boxed{\quad
\widehat G(p):=p^{-1/2}R(p),\qquad
\widehat\kappa(p):=p^{-1/2}R(p)^{-1}.
\quad}
\tag{2.3}
\]
Then \(\widehat\kappa(p)\widehat G(p)=p^{-1}\) on \(\Re p>0\), so once \(G,\kappa\in C_{-1,0}\) are established, they form a Sonine pair. Moreover
\[
E_G(p)=p^{1/2}R(p).
\tag{2.4}
\]

Because \(P,Q\) are monic and have simple roots disjoint from \(0\), partial fractions give, for \(\Re p>0\),
\[
R(p)=1+\frac{A_1}{p+11}+\frac{A_c}{p+\lambda_d}+\frac{\overline{A_c}}{p+\overline{\lambda_d}},
\quad
\lambda_d:=\frac1{800}+i\beta_d,
\tag{2.5}
\]
and
\[
R(p)^{-1}=1+\frac{B_1}{p+9}+\frac{B_c}{p+\lambda_n}+\frac{\overline{B_c}}{p+\overline{\lambda_n}},
\quad
\lambda_n:=\frac1{400}+i\gamma_n,
\tag{2.6}
\]
with the real residues
\[
A_1=\frac{P(-11)}{Q'(-11)}<0,\qquad
B_1=\frac{Q(-9)}{P'(-9)}>0.
\]
(The exact values are not needed; the bounds in Lemma 3.3 suffice.) Therefore
\[
G(t)=h_{1/2}(t)+A_1F_{11}(t)+2\Re\!\big(A_cF_{\lambda_d}(t)\big),
\tag{2.7}
\]
\[
\kappa(t)=h_{1/2}(t)+B_1F_{9}(t)+2\Re\!\big(B_cF_{\lambda_n}(t)\big).
\tag{2.8}
\]

---

## 3. Auxiliary estimates

### Lemma 3.1 (normalized kernel \(F_\lambda/h\))

For \(\lambda=\alpha+i\beta\) with \(\alpha>0,\beta>0\), put
\[
m_\lambda(t):=\frac{F_\lambda(t)}{h_{1/2}(t)}.
\]
Then
\[
|m_\lambda(t)|\le \frac{2\sqrt2}{|\lambda|}
+\frac{J_0}{\sqrt{\alpha\beta e}}\qquad(t>0),
\tag{3.1}
\]
where
\[
J_0:=\sup_{X>0}\left|\int_0^X y^{-1/2}e^{iy}\,dy\right|.
\]
For real \(\lambda>0\),
\[
0<m_\lambda(t)\le \frac{\sqrt2\,(1+2/e)}{\lambda}\qquad(t>0).
\tag{3.2}
\]

**Proof.** From (1.1), the substitutions \(u=t-s\), then \(u=tv\) and \(w=1-v\), give
\[
m_\lambda(t)
=t\int_0^1 (1-w)^{-1/2}e^{-\lambda tw}\,dw .
\tag{3.3}
\]
Split the \(w\)-integral at \(1/2\).

For \(0<w<1/2\), integration by parts with \(g(w)=(1-w)^{-1/2}\) and \(dv=e^{-\lambda tw}dw\) gives
\[
\left|\int_0^{1/2}g(w)e^{-\lambda tw}dw\right|
\le \frac{g(0)+g(1/2)}{|\lambda|t}
+\frac{g(1/2)-g(0)}{|\lambda|t}
=\frac{2\sqrt2}{|\lambda|t}.
\tag{3.4}
\]
For \(1/2<w<1\), set \(z=1-w\in(0,1/2)\); then
\[
\int_{1/2}^1(1-w)^{-1/2}e^{-\lambda tw}dw
=e^{-\lambda t}\int_0^{1/2}z^{-1/2}e^{\lambda tz}\,dz .
\]
Since \(e^{\alpha tz}\le e^{\alpha t/2}\) on \(0\le z\le1/2\), and with \(y=\beta tz\),
\[
|e^{-\lambda t}\int_0^{1/2}z^{-1/2}e^{\lambda tz}dz|
\le e^{-\alpha t/2}\frac{1}{\sqrt{\beta t}}
\left|\int_0^{\beta t/2}y^{-1/2}e^{iy}\,dy\right|
\le \frac{J_0e^{-\alpha t/2}}{\sqrt{\beta t}}.
\tag{3.5}
\]
Multiplying (3.4) and (3.5) by \(t\) and using
\(\max_{t>0}\sqrt t\,e^{-\alpha t/2}=(\alpha e)^{-1/2}\) gives (3.1).

If \(\lambda>0\) is real, the term (3.4) is bounded by
\(t\cdot \sqrt2\int_0^{1/2}e^{-\lambda tw}dw\le\sqrt2/\lambda\), while in the second integral \(e^{-\lambda t}e^{\lambda tz}\le e^{-\lambda t/2}\), giving at most \(\sqrt2\,t e^{-\lambda t/2}\le 2\sqrt2/(\lambda e)\); adding yields (3.2). Positivity follows from (3.3). \(\square\)

### Lemma 3.2 (explicit Fresnel estimate)

For every \(R\ge0\),
\[
\left|\int_0^R e^{iu^2}\,du\right|\le 1.38,
\qquad\text{hence}\qquad
J_0\le 2.76.
\tag{3.6}
\]

**Proof.** Write \(F(R)=C(R)+iS(R)\), \(C(R)=\int_0^R\cos u^2du\), \(S(R)=\int_0^R\sin u^2du\). In the variable \(t=u^2\),
\[
C(R)=\frac12\int_0^{R^2}t^{-1/2}\cos t\,dt,\qquad
S(R)=\frac12\int_0^{R^2}t^{-1/2}\sin t\,dt.
\]
Because \(t^{-1/2}\) is decreasing, the integrals over successive half-periods of \(\sin\) alternate in sign with decreasing moduli; therefore \(0\le S(R)\le a_0\), where
\(a_0=\frac12\int_0^\pi t^{-1/2}\sin t\,dt\).
Using the elementary bound \(\sin t\le4t(\pi-t)/\pi^2\) on \([0,\pi]\) gives
\[
a_0\le \frac12\frac4{\pi^2}\int_0^\pi(\pi t^{1/2}-t^{3/2})\,dt
=\frac{8\sqrt\pi}{15}<0.946.
\tag{3.7}
\]
For \(C\), let \(b_0=\frac12\int_0^{\pi/2}t^{-1/2}\cos t\,dt\) and let
\(J_k=\frac12\int_{k\pi-\pi/2}^{k\pi+\pi/2}t^{-1/2}|\cos t|\,dt\) for \(k\ge1\).
Then \(J_k\) decreases to \(0\) and the full lobes contribute alternately
\(-J_1,+J_2,-J_3,\dots\). Moreover
\[
J_1\le \frac12\left(\frac{\pi}{2}\right)^{-1/2}
\int_{\pi/2}^{3\pi/2}(-\cos t)\,dt
=\sqrt{\frac{2}{\pi}}<0.798,
\]
while, using \(\cos t\ge1-2t/\pi\) on \([0,\pi/2]\),
\[
b_0\ge\frac12\int_0^{\pi/2}t^{-1/2}(1-2t/\pi)\,dt
=\frac23\sqrt{\frac{\pi}{2}}>0.835.
\]
Thus \(J_1<b_0\), and the alternating decreasing-lobe series implies \(0\le C(R)\le b_0\).
Using \(\cos t\le1-4t^2/\pi^2\) on \([0,\pi/2]\),
\[
b_0\le \frac45\sqrt{\frac{\pi}{2}}<1.003.
\tag{3.8}
\]
Consequently
\[
|F(R)|^2=C(R)^2+S(R)^2<\left(\frac45\sqrt{\frac\pi2}\right)^2+\left(\frac{8\sqrt\pi}{15}\right)^2<1.90,
\]
so \(|F(R)|<1.38\). Finally,
\[
\int_0^X y^{-1/2}e^{iy}\,dy
=2\int_0^{\sqrt X}e^{iu^2}\,du,
\]
which yields \(J_0<2.76\). (The two calculus inequalities used above are checked by differentiation: \(1-\frac{4t^2}{\pi^2}-\cos t\ge0\) on \([0,\pi/2]\), and \(4t(\pi-t)/\pi^2-\sin t\ge0\) on \([0,\pi]\).) \(\square\)

### Lemma 3.3 (bounds on residues and on the pole moduli)

For the roots of (2.2):
\[
\beta_d\in(0.184,0.185),\quad \alpha_d=\frac1{800},\quad
|\lambda_d|=\sqrt{\frac{17}{500}}<0.185,
\]
\[
\gamma_n\in(0.182,0.185),\quad \alpha_n=\frac1{400},\quad
|\lambda_n|=\sqrt{\frac1{30}}<0.183.
\]
The residues in (2.5)–(2.6) satisfy
\[
|A_1|<2,\quad A_1<0,\qquad |A_c|<0.00183,
\tag{3.9}
\]
\[
B_1>0,\qquad |B_c|<0.0029.
\tag{3.10}
\]

**Proof.** The assertions on the roots are immediate from their squares:
\[
\frac{21759}{640000}>0.184^2,\qquad
\frac{15997}{480000}>0.182^2,
\]
and \(|\lambda_d|^2=17/500\), \(|\lambda_n|^2=1/30\).

For \(A_1\), write \(Q(p)=(p+11)Q_2(p)\) with \(Q_2(p)=p^2+p/400+17/500\). Then
\[
|A_1|=\frac{|P(-11)|}{|Q_2(-11)|}
=\frac{2\,(121-\frac{11}{200}+\frac1{30})}{121-\frac{11}{400}+\frac{17}{500}}<2,
\]
and \(A_1<0\) because \(P(-11)<0\) and \(Q'(-11)>0\).

For \(A_c\), the root relation \(\lambda_d^2-\lambda_d/400+17/500=0\) gives
\[
A_c=\frac{(9-\lambda_d)(-\lambda_d/400-1/1500)}
{(11-\lambda_d)(-2\lambda_d+1/400)}
=\frac{(9-\lambda_d)(\lambda_d/400+1/1500)}{(11-\lambda_d)(2i\beta_d)}.
\]
Using \(|\lambda_d|<0.185\),
\[
|9-\lambda_d|^2\le 9^2+\beta_d^2<81.035,\qquad
|\lambda_d/400+1/1500|^2
=\left(\frac1{1500}+\frac{\alpha_d}{400}\right)^2+
\left(\frac{\beta_d}{400}\right)^2
<0.000000663,
\]
while
\[
|11-\lambda_d|^2=(11-\alpha_d)^2+\beta_d^2>121-22\alpha_d>120.97,
\qquad 2\beta_d>0.366.
\]
These rational inequalities give \(|A_c|<0.00183\).

For \(B_1\), \(P(p)=(p+9)P_2(p)\) with \(P_2(p)=p^2+p/200+1/30\), so
\[
B_1=\frac{Q(-9)}{P_2(-9)}>0.
\]
For \(B_c\), the root relation \(\lambda_n^2-\lambda_n/200+1/30=0\) gives
\[
B_c=\frac{(11-\lambda_n)(\lambda_n/400+1/1500)}
{(9-\lambda_n)(2i\gamma_n)}.
\]
Using \(|\lambda_n|<0.183\), \(|11-\lambda_n|<11.183\), \(|9-\lambda_n|>8.817\),
\[
|\lambda_n/400+1/1500|^2
=\left(\frac1{1500}+\frac{\alpha_n}{400}\right)^2+
\left(\frac{\gamma_n}{400}\right)^2
<0.0000012,
\]
and \(2\gamma_n>0.364\), one gets \(|B_c|<0.0029\). \(\square\)

---

## 4. Positivity of both kernels

**Lemma 4.1.** Both functions \(G\) and \(\kappa\) defined by (2.3) belong to \(C_{-1,0}(0,\infty)\), and
\[
G(t)>0,\qquad \kappa(t)>0\qquad\text{for every }t>0.
\tag{4.1}
\]

**Proof.** First, for every \(\lambda\) with \(\Re\lambda>0\),
\[
|F_\lambda(t)|\le \int_0^t h_{1/2}(t-s)e^{-\Re\lambda\,s}ds
\le \int_0^t h_{1/2}(u)du=\frac{2\sqrt t}{\sqrt\pi}=O(\sqrt t)
\quad(t\downarrow0).
\]
Hence (2.7)–(2.8) give \(t^{1/2}G(t)\to1/\sqrt\pi\) and \(t^{1/2}\kappa(t)\to1/\sqrt\pi\) as \(t\downarrow0\), and the corresponding functions \(f_1(t)=t^{1/2}G(t)\), \(t^{1/2}\kappa(t)\) are continuous on \((0,\infty)\). Moreover, for \(\Re\lambda=\alpha>0\), writing (3.3) in the form \(m_\lambda(t)=\int_0^t(1-u/t)^{-1/2}e^{-\lambda u}\,du\) and splitting at \(u=t/2\) shows that \(m_\lambda(t)\to\int_0^\infty e^{-\lambda u}du=1/\lambda\) as \(t\to\infty\) (the upper piece is \(O(\sqrt t\,e^{-\alpha t/2})\), and dominated convergence applies to the lower piece). Together with the bounds of Lemma 3.1, this shows that \(t^{1/2}G(t)\) and \(t^{1/2}\kappa(t)\) are bounded and have finite limits as \(t\to\infty\), namely \(R(0)/\sqrt\pi>0\) and \(R(0)^{-1}/\sqrt\pi>0\). Thus \(G,\kappa\in C_{-1,0}\).

Now estimate (2.7). By (3.2) with \(\lambda=11\),
\[
A_1F_{11}(t)\ge -|A_1|\,\frac{\sqrt2(1+2/e)}{11}h_{1/2}(t)
> -2\cdot\frac{2.455}{11}h_{1/2}(t)> -0.447\,h_{1/2}(t).
\]
By (3.1), Lemma 3.2 and the constants \(\alpha_d=1/800\), \(\beta_d>0.184\), \(|\lambda_d|>0.184\),
\[
|m_{\lambda_d}(t)|
\le \frac{2\sqrt2}{|\lambda_d|}
+\frac{2.76}{\sqrt{\alpha_d\beta_d e}}
<15.34+\frac{2.76}{\sqrt{0.00125\cdot0.184\cdot e}}
<128.
\]
Therefore, using \(|A_c|<0.00183\),
\[
2\Re\big(A_cF_{\lambda_d}(t)\big)
\ge -2|A_c|\,128\,h_{1/2}(t)
>-0.469\,h_{1/2}(t).
\]
Consequently
\[
G(t)/h_{1/2}(t)>1-0.447-0.469=0.084>0.
\tag{4.2}
\]

For (2.8), the real term \(B_1F_9(t)\) is positive and is discarded. With
\(\alpha_n=1/400\), \(\beta_n>0.182\), \(|\lambda_n|>0.182\),
\[
|m_{\lambda_n}(t)|
\le \frac{2\sqrt2}{|\lambda_n|}
+\frac{2.76}{\sqrt{\alpha_n\beta_n e}}
<15.50+\frac{2.76}{\sqrt{0.0025\cdot0.182\cdot e}}
<100.
\]
Using \(|B_c|<0.0029\),
\[
\kappa(t)/h_{1/2}(t)>1-2\cdot0.0029\cdot100=0.42>0.
\tag{4.3}
\]
This proves (4.1). Since \(\widehat\kappa\widehat G=1/p\), inverse Laplace convolution gives \(\kappa*G=1\), so \((\kappa,G)\) is a Sonine pair. \(\square\)

---

## 5. Negative storage modulus at an explicit frequency

**Theorem 5.1.** The Sonine pair \((\kappa,G)\) defined by (2.1)–(2.3) has both members strictly positive in \(C_{-1,0}(0,\infty)^2\), and at \(\omega_0=11/60\),
\[
E'_G(\omega_0)
=\Re\!\big(i\omega_0\widehat G(i\omega_0)\big)
=\Re\!\big(p^{1/2}R(p)\big)_{p=i\omega_0}
=-\sqrt{\frac{11}{120}}\,\frac{29340910}{74191403}<0.
\tag{5.1}
\]
Numerically \(E'_G(11/60)=-0.119736\ldots\).

**Proof.** By (2.4), \(E_G(i\omega)=\sqrt{\omega/2}\,(1+i)R(i\omega)\). For \(\omega=11/60\), an exact rational computation gives
\[
\Re\!\big((1+i)R(i\cdot 11/60)\big)
=-\frac{29340910}{74191403}<0.
\]
Multiplying by \(\sqrt{\omega/2}=\sqrt{11/120}>0\) gives (5.1). Positivity of both kernels was proved in Lemma 4.1, and the Sonine identity follows from \(\widehat\kappa\widehat G=1/p\). \(\square\)

---

## 6. Relation to archived/project material and what is not claimed

* **Inherited, not new:** the definition of \(C_{-1,0}\) and of a Sonine pair; the frequency convention \(E_G=p\widehat G\), \(E'_G=\Re E_G(i\omega)\); the Abel/Laplace boundary interpretation; elementary Laplace calculus and of course the classical Laplace convolution theorem. The open question itself is the first item of §"Open problems" in the archived Part II report and the explicit scope remark in `swarm_smy54hzfw_m8`.
* **New here:** the explicit rational pair (2.1)–(2.3); the two elementary kernel estimates in Lemmas 3.1–3.2 (including the explicit Fresnel bound); the residue bounds of Lemma 3.3; and the resulting proof that both Sonine members are strictly positive while \(E'_G(11/60)<0\).
* **Not claimed:** sharpness or classification of positive Sonine pairs with negative storage; any assertion that \(E''_G\ge0\) is needed at the same frequency; any physical realizability claim beyond positivity in the Sonine class; and no literature-priority assertion.
* **Verification:** `verify.py` performs exact symbolic/rational checks of the polynomial identities, the residue signs and the sign certificate (5.1), checks the analytic bounds numerically, and evaluates \(G/h_{1/2}\), \(\kappa/h_{1/2}\) and their minimum margins on a dense log-grid. Its saved output is `verify_output.txt`, ending in `ALL CHECKS PASSED`.
