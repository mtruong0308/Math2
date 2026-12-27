# The completed explicit formula and the Weil matrix

Companion note to `hurwitz_zeros.md`. It records the explicit formula used on the arithmetic side
of the truncated Weil form, the one place where it is easy to misapply, the numerical verification,
and the repair of `hurwitz_zeros_weilmatrix_arith.py` (whose prime side previously disagreed with
the zero side by 6.07e-4; it now agrees to 1.4e-9).

## 1. The formula

For $h$ even and entire, with

$$ h(r)=\int_{-\infty}^{\infty}\hat h(t)\,e^{irt}\,dt, \qquad \hat h(t)=\frac1{2\pi}\int_{-\infty}^{\infty}h(r)e^{-irt}\,dr, $$

and $\gamma_\rho=(\rho-\tfrac12)/i$ for the nontrivial zeros $\rho$ of $\zeta$,

$$ \boxed{\ \begin{aligned}
\sum_\rho h(\gamma_\rho)={}&\frac1{2\pi}\int_{\mathbb R}h(r)\Big[\operatorname{Re}\psi\big(\tfrac14+\tfrac{ir}2\big)-\log\pi\Big]dr \;+\;h(\tfrac i2)+h(-\tfrac i2)\\
&-\;\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}\big[\hat h(\log n)+\hat h(-\log n)\big].
\end{aligned}\ } $$

The trivial zeros do not appear: they are absorbed into the digamma term. That is why the formula
survives a straddling $\hat h$ (one with $\hat h(0)\neq0$), for which the trivial-zero series
$\sum_n h(i(2n+\tfrac12))$ diverges. The $\log\pi$ is not optional: without it the identity is off
by exactly $\log\pi\,\hat h(0)$.

## 2. Where the constants come from

Put $H(s)=h\big((s-\tfrac12)/i\big)$, so $H(\rho)=h(\gamma_\rho)$, and recall
$\xi(s)=\tfrac12s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)$, $\xi(s)=\xi(1-s)$. For even $h$ one has
$H(1-s)=H(s)$, hence $\xi'/\xi(1-s)=-\xi'/\xi(s)$, and the two vertical sides of the rectangle
$[-1,2]\times[-T,T]$ are equal. The horizontal sides vanish because $|h(x+iy)|\to0$ as
$|x|\to\infty$ uniformly for $|y|\le\tfrac32$. Therefore

$$ \sum_\rho H(\rho)=\frac1{\pi i}\int_{(2)}\frac{\xi'}{\xi}(s)H(s)\,ds . $$

No closing to the left is involved, so exponential growth $e^{2|\mathrm{Im}\,r|}$ of $h$ in the
strip — i.e. compactly supported $\hat h$ — is harmless. The only hypotheses are: $h$ entire and
even, decay in $|\mathrm{Re}\,r|$ uniform in a strip, and $\sum_\rho|h(\gamma_\rho)|<\infty$.

Splitting $\xi'/\xi=\frac1s+\frac1{s-1}-\frac12\log\pi+\frac12\psi(\frac s2)+\frac{\zeta'}{\zeta}$
on $\mathrm{Re}\,s=2$ and using $\int e^{iyt}n^{-2-iy}dy=2\pi\delta(t-\log n)$ gives the four terms
of the boxed formula: $-(1/2)\log\pi$ produces $-\log\pi\,\hat h(0)$; $\frac12\psi(\frac s2)$
produces the digamma integral; $\frac1s+\frac1{s-1}$ produces the two pole terms
$h(\pm\tfrac i2)$; and $\zeta'/\zeta$ produces the von Mangoldt sum.

## 3. The trap: $h$ is entire, so $h(\pm i/2)$ is not a modulus

For an orthonormal basis $\{\varphi_k\}$ of $L^2([-1,1])$ the matrix entries are

$$ h_{kl}(r)=\hat g_k(\tfrac12+ir)\,\overline{\hat g_l(\tfrac12+ir)},\qquad \hat g_k(s)=\int_{-1}^1\varphi_k(u)e^{su}du . $$

On the real axis this is shorthand for the **entire** function

$$ h_{kl}(z)=\hat g_k(\tfrac12+iz)\,\hat g_l(\tfrac12-iz). $$

At $z=\pm\tfrac i2$ the two factors sit at $0$ and $1$, and they do not recombine into moduli:

$$ h_{kl}(\tfrac i2)=\hat g_k(0)\hat g_l(1),\qquad h_{kl}(-\tfrac i2)=\hat g_k(1)\hat g_l(0). $$

Reading $h$ off the real axis as $|\hat g_k|^2$ instead gives $|\hat g_k(0)|^2+|\hat g_l(1)|^2$,
which is wrong by $(\hat g_k(0)-\hat g_k(1))^2$ per diagonal entry (4.6e-1 for $k=1$ on the sine
basis) and, worse, fails to vanish where it must: $\hat g_k(0)=0$ for even $k$, so the true pole
term of an even-$k$ row is $0$.

## 4. Verification

`hurwitz_zeros_weilformula_check.py` (mpmath, 40 digits; zeros from `.pulse_gammas.npy`):

| $h$ | residual $\sum_\rho h-\text{(RHS)}$ |
|---|---|
| $\lvert\hat g(\tfrac12+ir)\rvert^2$, $\varphi=(1-u^2)^6$ | $1.5\times10^{-15}$ |
| $\hat h=(1-(t/3)^2)^6\cos 14t$ (compact support, mass at $\gamma\approx14$) | $1.4\times10^{-12}$ |
| $\hat h=(1-(t/2)^2)^6$ | $-6.8\times10^{-11}$ |
| sine basis, $k=1$ diagonal | $1.9\times10^{-10}$ |
| sine basis, $k=2$ diagonal | $1.1\times10^{-10}$ |
| $e^{-(r/10)^2}$ (Gaussian) | $-7.6\times10^{-17}$ |

The residues are quadrature/truncation floors, not constants: for the compactly supported families
the archimedean integral carries an $r^{-7}$ tail and needs $R\sim80$; for the sine basis
($\hat g_k\sim r^{-2}$, hence $h\sim r^{-4}$) it needs $R\sim1000$. At $R=60$ the sine rows stall
at $10^{-5}$, which is what a coarse run looks like.

Pushed further, the same computation gives the identity to 27 digits: a run at 70 digits with the
archimedean integral taken to $R=\infty$ by tanh-sinh and 700 zeros ($\gamma\le1062.9$) leaves
$-6.8\times10^{-28}$, and the residual tracks $h(\gamma_{\text{last}})$ — it is the zero-side tail,
not a constant. A zero-free calibration does the same for the constants: for a Gaussian $h$ the zero
side vanishes identically, so $\text{arch}+h(\tfrac i2)+h(-\tfrac i2)-\text{prime}=0$ pins
$\log\pi$ and the pole terms with no zero data at all (residual $5.9\times10^{-39}$ at 70 digits).

The defect has a closed form. Write $F_c=\varphi_m e^{cu}$ and $h_c(r)=\hat g(c+ir)\hat g(c-ir)$;
then the naive pole term exceeds the correct one by exactly

$$ \big(\hat g_m(c-\tfrac12)-\hat g_m(c+\tfrac12)\big)^2, $$

which is $5.3222854468428307818\times10^{-4}$ for $m=6$, $c=\tfrac12$ — the observed defect — and
which **vanishes identically for the symmetric weight $c=0$**. That is why plain bumps and the
unweighted control pass at $10^{-15}\ldots10^{-20}$ and could never reveal the error: the $e^{cu}$
weight is what breaks $\hat g_m(s)=\hat g_m(-s)$. In the same way the hypothesis that the contour
argument actually uses can be checked directly: the horizontal-edge bound
$\sup_x|(\xi'/\xi)(x+iY)H(x+iY)|$ falls $3.8\times10^{-2},3.2\times10^{-2},1.5\times10^{-3},
1.1\times10^{-7},2.0\times10^{-11},1.5\times10^{-15},7.2\times10^{-20}$ at
$Y=2,4,8,16,32,64,128$ — the $Y^{-13}\log Y$ rate of $|h|\sim|\mathrm{Re}\,r|^{-14}$ — while
$|h(iy)|/|h(0)|$ grows only to $1.80$ by $y=3$ and never enters.

These three refinements (27-digit residual, closed-form defect and symmetric-weight control,
hypotheses audit) come from the same swarm run `smxi1d491`, members m1, m3 and m4; each was
reproduced by running the member's script in this VM before being accepted.

## 5. The truncated Weil matrix

Bombieri's form: for $\{\varphi_k\}$ orthonormal on $L^2([-1,1])$ the matrix
$M_{kl}=\sum_\rho\hat g_k(\rho)\overline{\hat g_l(\rho)}$ is positive semidefinite for the true
zeros, and $k$ conjugate pairs moved off the line produce $2k$ negative eigenvalues. Two scripts:

- `hurwitz_zeros_weilmatrix.py` — the zero side. Basis, counts and the $2k$ law. (The basis in the
  first version carried a stray factor $\sqrt w$ and `eigh` mixing; the eigenvalue *counts* are
  invariant under that, so the conclusions were unaffected. Now corrected and asserted
  orthonormal.) At basis 32 the counts for $k=1,2,3,4$ are $2,4,6,7$ against the prediction $2,4,6,8$;
  they increase monotonically with the basis (at basis 8 one gets $1,1,1,1$), the expected
  truncation behaviour of Bombieri's theorem, not a defect of the count.
- `hurwitz_zeros_weilmatrix_arith.py` — the prime side, i.e. the boxed formula applied entrywise.
  It previously reported $\max|M^{\text{zero}}-M^{\text{arith}}|=6.07\times10^{-4}$; that number
  was four numerical defects, in decreasing order:

| defect | size of the effect |
|---|---|
| pole term read as $\lvert\hat g_k(0)\rvert^2+\lvert\hat g_l(1)\rvert^2$ | $4.6\times10^{-1}$ |
| basis not normalised ($\int\Phi_j^2=du=1/600$) and arbitrarily mixed by `eigh` | entries were $2.8\times10^{-6}$ of their size, so the old "agreement" $6.07\times10^{-4}$ was *larger* than the entries (~$1\times10^{-4}$) |
| archimedean trapezoid too coarse (spacing 0.2 on $[-220,220]$; $\operatorname{Re}\psi$ has poles at $\mathrm{Im}\,r=\pm\tfrac12$) | $1.9\times10^{-5}$ |
| digamma asymptotic used beyond $r=60$: the coefficients $B_{2n}/(2n)$ were divided by $2n$ a second time (error $1/(24z^2)$) | $4.6\times10^{-5}$ in the weight at $r=60$; fixing it moves the agreement from $8.6\times10^{-9}$ to $1.4\times10^{-9}$ |

  With all four fixed: **$\max|M^{\text{zero}}-M^{\text{arith}}|=1.37\times10^{-9}$** (rms
  $3.8\times10^{-10}$, median $1.9\times10^{-10}$), and the prime-side matrix is positive
  semidefinite (lowest eigenvalue
  $-1\times10^{-12}$, i.e. zero within the $10^{-9}$ floor). The floor is the zero-sum truncation:
  the sum uses the 899 cached zeros ($\gamma\le1301.5$) and is completed by the density integral
  $\int_T^\infty 2\operatorname{Re}h_{kl}(t)\frac{\log(t/2\pi)}{2\pi}dt$.

The same localisation was found independently by the Ultramath swarm `smxi1d491` (member m5,
direction d2): reproduction of 6.066e-4, the pole-term correction, the basis defect, and a
reference table on an independently computed zero set whose archimedean, pole and prime pieces
agree with the ones here to $10^{-12}$. On the sine basis the defect can be checked entry by
entry: for all eight diagonal entries the on-disk residual equals
$(\hat g_k(0)-\hat g_k(1))^2$ — $1.0472,8.4539,6.0657,1.3083,1.2327,1.6332,0.2047,0.5491$
in units of $10^{-4}$ — with the maximum $6.0657\times10^{-4}$ against the reported
$6.066\times10^{-4}$. Four independent implementations now close the identity to $10^{-22}$ or
better ($9.6\times10^{-24}$, $4.1\times10^{-22}$, $2.6\times10^{-20}$, $6.8\times10^{-28}$).

## 6. What is and is not established

Established numerically (not proved): the boxed formula at the stated constants, on six families
including the one that used to fail; that the 6.07e-4 was numerical; that the prime-side matrix
is PSD at the $10^{-9}$ level.

Not established: any statement about RH. The PSD property here is a numerical check of the
truncated form, not a criterion; the falsification side (the $2k$ law) is a consistency test of
Bombieri's theorem, not evidence for the hypothesis. The zero-sum completion is a density model,
and the $10^{-9}$ floor is where it stops being exactly the zero sum.

## 7. Reproduction

```
python3 results/hurwitz_zeros_weilformula_check.py     # table of section 4        (~45 s)
python3 results/hurwitz_zeros_weilmatrix_arith.py      # prime side, 1.4e-9        (~15 s)
python3 results/hurwitz_zeros_weilmatrix.py            # zero side, 2k law         (~1 s)
```
