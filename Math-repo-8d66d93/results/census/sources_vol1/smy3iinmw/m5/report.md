# Fractional Calculus of Black-Hole Horizon Thermodynamics: Exact Obstructions, Fractional Critical Orders, and Euclidean-Periodicity Tests

**Member:** m5 (swarm `smy3iinmw`)  
**Scope and status:** Self-contained verified findings in a deliberately restricted arena: equilibrium thermodynamics of static black holes, critical (Davies) points of their temperature, and Euclidean near-horizon periodicity. No claim is made that fractional calculus replaces Einstein gravity, and no priority claim is made. The results are exact identities, no-go statements, sharp thresholds, and explicit black-hole families, with symbolic/numerical verification in `verify.py` and saved output in `verify_output.txt`.

---

## 1. Conventions, definitions, dimensions, and hypotheses

### 1.1 Black-hole background

Unless explicitly noted, we work in Planck units \(G=c=\hbar=k_B=1\). Where dimensions are stated separately, they can be restored using
\[
S_{\rm BH}=\frac{k_B c^3}{4G\hbar}A,\qquad
T_H=\frac{\hbar c\,\kappa}{2\pi k_B},\qquad
\ell_{\rm P}^{\,2}=\frac{G\hbar}{c^3}.
\]
In these units a nondegenerate isolated horizon has radius \(r_h\) of dimension \(L\), Hawking temperature \(T_H\) of dimension \(L^{-1}\), and Bekenstein--Hawking entropy of dimension \(L^2\). Restoring units is straightforward in every formula because all equations below are homogeneous.

We consider four-dimensional static, spherically symmetric metrics
\[
 ds^2=-f(r)\,dt^2+\frac{dr^2}{f(r)}+r^2d\Omega_2^2 ,
\tag{1.1}
\]
at a nondegenerate Killing horizon \(r=r_h\), \(f(r_h)=0\), \(f'(r_h)>0\). Then
\[
 \kappa=\frac{f'(r_h)}2,\qquad
 T_H=\frac{\kappa}{2\pi}=\frac{f'(r_h)}{4\pi},\qquad
 A=4\pi r_h^2,\qquad S_{\rm BH}=\frac{A}{4}=\pi r_h^2 ,
\tag{1.2}
\]
and the first law at fixed electric charge \(Q\) and angular momentum \(J\) reads
\[
 dM=T_H\,dS+\Phi_H\,dQ+\Omega_H\,dJ .
\tag{1.3}
\]
For static spherical Einstein--Maxwell--\(\Lambda\) solutions with \(\Lambda=-3/L^2\),
\[
 f(r)=1-\frac{2M}{r}+\frac{Q^2}{r^2}+\frac{r^2}{L^2},
\tag{1.4}
\]
where \(L=\infty\) denotes asymptotic flatness and \(L^2<0\) (i.e. \(\Lambda>0\)) gives the Schwarzschild--de Sitter sign. As usual,
\[
 M(r_h)=\frac12\left(r_h+\frac{Q^2}{r_h}+\frac{r_h^3}{L^2}\right),\qquad
 T_H(r_h)=\frac{1}{4\pi}\left(\frac1{r_h}-\frac{Q^2}{r_h^3}+\frac{3r_h}{L^2}\right).
\tag{1.5}
\]
For Kerr--Newman we use the horizon radius \(r_+\), \(b^2=a^2+Q^2\), and
\[
 T_H(r_+)=\frac{r_+^2-a^2-Q^2}{4\pi r_+(r_+^2+a^2)},\qquad
 S_{\rm BH}=\pi(r_+^2+a^2).
\tag{1.6}
\]

### 1.2 Fractional operators used below

Let \(I=[a,b]\) be an interval and \(f\in L^1(I)\). The left Riemann--Liouville (RL) integral of order \(\alpha>0\) is
\[
 (I_{a+}^{\alpha}f)(x)=\frac{1}{\Gamma(\alpha)}\int_a^x (x-t)^{\alpha-1}f(t)\,dt .
\tag{1.7}
\]
For \(0<\alpha<1\), the left RL and Caputo derivatives are
\[
 ({}^{RL}D_{a+}^{\alpha}f)(x)=\frac{d}{dx}I_{a+}^{1-\alpha}f(x),\qquad
 ({}^{C}D_{a+}^{\alpha}f)(x)=\frac{1}{\Gamma(1-\alpha)}\int_a^x\frac{f'(t)}{(x-t)^{\alpha}}\,dt .
\tag{1.8}
\]
For \(1<\alpha<2\),
\[
 ({}^{C}D_{a+}^{\alpha}f)(x)=\frac{1}{\Gamma(2-\alpha)}\int_a^x\frac{f''(t)}{(x-t)^{\alpha-1}}\,dt .
\tag{1.9}
\]
The same definitions with reversed integration are called right-sided. In Section 6 we also use the translation-invariant periodic (Weyl-type) multiplier on a thermal circle of circumference \(\beta\):
\[
 f(\tau)=\sum_{n\in{\mathbb Z}}\hat f_n e^{i\omega_n\tau},\qquad \omega_n=\frac{2\pi n}{\beta},
\qquad
 ({}^{W}D_{\beta}^{\alpha}f)(\tau)=\sum_{n\ne0}(i\omega_n)^{\alpha}\hat f_n e^{i\omega_n\tau},
\tag{1.10}
\]
with the principal branch \(-\pi<\arg z\le \pi\) and zero-mode set to zero.

### 1.3 Dimensional warning

A fractional derivative of order \(\alpha\) with respect to temperature carries physical dimension \([F][T]^{-\alpha}\). Hence its numerical value at a critical point is not dimensionless unless a temperature scale is supplied; fractional operators are not scale-invariant under \(T\mapsto \lambda T\) (the operator changes by \(\lambda^{\alpha}\) and its lower terminal changes). By contrast, statements such as the *existence threshold* for a Caputo derivative, or whether it is finite or divergent, are dimensionless and are the robust content proved below. Likewise a fractional RL integral of order \(\beta\) with respect to area \(A\) carries dimension \([A]^{\beta}\); it must be multiplied by a reference scale \(\ell_*^{-2\beta}\) before comparing it with entropy.

### 1.4 No additional regularity assumptions hidden in the notation

Where a second derivative is used in (1.9), the given function is assumed to be twice differentiable away from the critical point and to have integrable \(f''\) up to it; at the critical points below the relevant singularities are powers \(x^{\eta}\) with \(\eta>-1\), so this is satisfied exactly in the stated range. At integer orders one uses the ordinary derivative; those are not the threshold cases here.

---

## 2. Fractional entropy--area relations versus the first law

### Theorem 2.1 (Area-only entropy is fixed by the Hawking temperature and the first law)

Consider the static spherical Einstein--Maxwell--\(\Lambda\) family (1.4) at fixed \(Q\), and let \(S=S(A)\in C^1\) depend only on the horizon area \(A=4\pi r_h^2\). Suppose that the first law
\[
 dM=T_H\,dS+\Phi_H\,dQ
\tag{2.1}
\]
holds along every non-extremal horizon branch with the Hawking temperature (1.2). Then, on the entire non-extremal domain,
\[
 \frac{dS}{dA}=\frac{1}{4G},
\tag{2.2}
\]
i.e. in Planck units \(S(A)=A/4+\text{constant}\).

#### Proof

At fixed \(Q\), equation (1.5) gives
\[
 \frac{dM}{dr_h}=\frac12 X(r_h),\qquad
 X(r_h):=1-\frac{Q^2}{r_h^2}+\frac{3r_h^2}{L^2}.
\]
The Hawking temperature is \(T_H=X/(4\pi r_h)\), while \(dA/dr_h=8\pi r_h\). If \(S=S(A)\), then
\[
 \frac{dS}{dr_h}=S'(A)\,8\pi r_h.
\]
The fixed-\(Q\) part of (2.1) is \(dM/dr_h=T_H\,dS/dr_h\), hence
\[
 \frac12 X
 =\frac{X}{4\pi r_h}\cdot S'(A)\cdot 8\pi r_h
 =2X\,S'(A).
\]
Every non-extremal horizon has \(X>0\), so \(S'(A)=1/4\). Continuity extends the result to the extremal endpoint when \(S\in C^1\). ∎

The proof includes Schwarzschild (\(Q=0,L=\infty\)), Reissner--Nordstr\"om (\(L=\infty\)), Schwarzschild--(A)dS, and Reissner--Nordstr\"om--AdS/dS for all nondegenerate horizons. It also shows exactly where a loophole could occur: only at an isolated extremal point where \(X=0\), not on any open thermodynamic branch.

### Corollary 2.2 (Riemann--Liouville fractional cumulation of area cannot obey the Hawking first law)

Let \(S_0(A)=A/4\) be the Bekenstein--Hawking entropy density, let \(\beta>0\), and let \(\ell_*\) be any fixed positive reference length needed to keep dimensions consistent. Define the normalized order-\(\beta\) RL cumulation
\[
 \widetilde S_\beta(A):=\ell_*^{-2\beta}\,(I_{0+}^{\beta}S_0)(A)
 =\frac{\ell_*^{-2\beta}A^{\beta+1}}{4\Gamma(\beta+2)}.
\tag{2.3}
\]
Then
\[
 \frac{d\widetilde S_\beta}{dA}
 =\frac{A^\beta}{4\Gamma(\beta+1)\,\ell_*^{2\beta}}.
\tag{2.4}
\]
Consequently, with the Hawking temperature fixed by geometry, the temperature \(T_{\rm imp}\) that would be required by the first law using \(\widetilde S_\beta\) obeys
\[
 \frac{T_{\rm imp}}{T_H}
 =\frac{dS_0/dA}{d\widetilde S_\beta/dA}
 =\Gamma(\beta+1)\left(\frac{\ell_*^2}{A}\right)^\beta .
\tag{2.5}
\]
For every \(\beta>0\) this ratio depends on \(A\) and cannot equal \(1\) for all horizons. Equality can hold at at most one area, namely \(A=\ell_*^2\Gamma(\beta+1)^{1/\beta}\).

#### Proof

For \(\beta>0\),
\[
 (I_{0+}^{\beta}S_0)(A)
 =\frac{1}{4\Gamma(\beta)}\int_0^A (A-A')^{\beta-1}A'\,dA'
 =\frac{A^{\beta+1}}{4\Gamma(\beta+2)},
\]
using the beta integral \(\int_0^1(1-u)^{\beta-1}u\,du=\Gamma(\beta)/\Gamma(\beta+2)\). Differentiating (2.3) gives (2.4). The first-law relation in the Schwarzschild family is \(dM/dA=T_H dS_0/dA\), so setting \(dM/dA=T_H d\widetilde S_\beta/dA\) yields (2.5). ∎

#### Remark 2.3 (Relation to nonlinear entropy proposals)

The obstruction is not tied to RL integration: every nonlinear area-only entropy \(S=f(A)\) with \(f'\ne 1/4\) contradicts the same first law unless either the temperature or the first law is changed. Thus Tsallis power laws, Rényi logarithms, or other entropy deformations can only be consistent with a modified temperature or a generalized first law; they cannot be inserted simultaneously with the Hawking temperature and the ordinary first law on the full Schwarzschild/RN--AdS family. This is a consistency theorem, not a claim about their origin in a different microscopic theory.

### Counterexample 2.4 (A particular fractional cumulation that matches at one mass only)

Take \(\beta=1\), \(\ell_*=\ell\), so \(\widetilde S_1(A)=A^2/(8\ell^2)\). The first law with the Hawking temperature holds at \(A=\ell^2\) (where \(d\widetilde S_1/dA=1/4\)) but fails for every other horizon; for \(A>\ell^2\) the required temperature is \(T_{\rm imp}<T_H\), and for \(A<\ell^2\) it is \(T_{\rm imp}>T_H\). The mismatch is not a small correction vanishing at infinity: \(T_{\rm imp}/T_H=\ell^2/A\to0\) as \(A\to\infty\).

---

## 3. Davies points and a universal Caputo order

A Davies point of a black-hole horizon family is a point where the heat capacity at fixed external charges diverges, equivalently where
\[
 C_X=T_H\left(\frac{\partial S}{\partial T_H}\right)_X
 =T_H\frac{S'(r_h)}{T_H'(r_h)}
\tag{3.1}
\]
diverges, i.e. \(T_H'(r_D)=0\) with \(S'(r_D)\ne0\). The following lemma isolates the fractional content at such a point.

### Lemma 3.1 (Caputo derivative of a power)

For \(0<\alpha<\gamma\), or more generally whenever the beta integral converges, the left Caputo derivative (1.9) of \(x^\gamma\) on \(x>0\) is
\[
 {}^{C}D_{0+}^{\alpha}(x^\gamma)
 =\frac{\Gamma(\gamma+1)}{\Gamma(\gamma+1-\alpha)}\,x^{\gamma-\alpha},
 \qquad 1<\alpha<2,\ \gamma>1.
\tag{3.2}
\]
In particular, at \(\alpha=\gamma\),
\[
 \lim_{x\downarrow0}{}^{C}D_{0+}^{\gamma}(x^\gamma)
 =\Gamma(\gamma+1)\in(0,\infty),
\tag{3.3}
\]
while for \(1<\alpha<\gamma\) the limit is \(0\), and for \(\gamma<\alpha<2\) it diverges as \(x^{\gamma-\alpha}\).

#### Proof

By (1.9),
\[
 {}^{C}D_{0+}^{\alpha}x^\gamma
 =\frac{\gamma(\gamma-1)}{\Gamma(2-\alpha)}
 \int_0^x (x-t)^{1-\alpha}t^{\gamma-2}\,dt .
\]
Set \(t=ux\). The integral equals
\[
 x^{\gamma-\alpha}\int_0^1(1-u)^{1-\alpha}u^{\gamma-2}\,du
 =x^{\gamma-\alpha}B(2-\alpha,\gamma-1).
\]
Multiplying by \(\gamma(\gamma-1)/\Gamma(2-\alpha)\) and using
\(\gamma(\gamma-1)\Gamma(\gamma-1)=\Gamma(\gamma+1)\) and
\(\Gamma(2-\alpha)\Gamma(\gamma-1)/\Gamma(\gamma+1-\alpha)=B(2-\alpha,\gamma-1)\) gives (3.2). The three limits are immediate. ∎

### Theorem 3.2 (Universal fractional order \(1+1/m\) at a Davies point)

Let a one-parameter fixed-charge horizon family have smooth \(S(r_h)\) with \(S'(r_D)>0\) and smooth \(T_H(r_h)\). Suppose at \(r_D>0\)
\[
 T_H'(r_D)=\cdots=T_H^{(m-1)}(r_D)=0,\qquad
 T_m:=T_H^{(m)}(r_D)\ne0,\qquad m\ge2,
\tag{3.4}
\]
and write \(T_D=T_H(r_D)\), \(S_D=S(r_D)\), and
\[
 \gamma:=1+\frac1m .
\tag{3.5}
\]
Then, writing \(x:=|T-T_D|\ge0\), on every real local branch of the horizon family near \(T_D\) the entropy has the Puiseux expansion
\[
 S(T)=S_D+\sigma\,\kappa_S\,x^{1/m}+O\!\left(x^{2/m}\right),
 \qquad \sigma\in\{+1,-1\},
 \qquad
 \kappa_S:=S'(r_D)\left(\frac{m!}{|T_m|}\right)^{1/m}>0,
\tag{3.6}
\]
and the Helmholtz free energy \(F=M-TS\) (at fixed charges, so \(dF=-S\,dT\)) has the singular expansion
\[
 F(T)=F_D-S_D(T-T_D)-s\,\sigma\,B\,x^{\gamma}
 +O\!\left(x^{\gamma+1/m}\right),
 \qquad
 s:=\operatorname{sgn}(T-T_D),\qquad
 B:=\frac{m}{m+1}\kappa_S>0.
\tag{3.7}
\]
For \(m\) odd both signs \(s\) may occur (one real branch on each side of the inflection); for \(m\) even only \(s=\operatorname{sgn}(T_m)\) is allowed, and there are two branches \(\delta=\pm\cdots\) giving the two signs \(\sigma=\pm1\).

Moreover, with the Caputo derivative taken from the transition point along an allowed branch (the one-sided critical-anchored derivative), \(1<\alpha<2\),
\[
 \lim_{T\to T_D\pm}{}^{C}D_{T_D\pm}^{\alpha}
 \bigl[F(T)-F_D+S_D(T-T_D)\bigr]
 =\begin{cases}
 0, & \alpha<\gamma,\\[1mm]
 \text{finite nonzero (magnitude }B\,\Gamma(\gamma+1)), & \alpha=\gamma,\\[1mm]
 \text{diverges as }|T-T_D|^{\gamma-\alpha}, & \alpha>\gamma .
 \end{cases}
\tag{3.8}
\]
Thus \(\gamma=1+1/m\) is the sharp Caputo differentiability threshold, and it depends only on the multiplicity \(m\) of the stationary temperature, not on the particular metric.

#### Proof

Put \(\delta=r_h-r_D\). Taylor expansion and (3.4) give
\[
 T_H(r_D+\delta)-T_D
 =\frac{T_m}{m!}\delta^m\bigl(1+O(\delta)\bigr).
\tag{3.9}
\]
Solving (3.9) locally in real Puiseux series gives
\[
 \delta=\pm\left(\frac{m!\,|T_H-T_D|}{|T_m|}\right)^{1/m}
 \bigl(1+O(|T_H-T_D|^{1/m})\bigr),
\tag{3.10}
\]
with the sign restrictions stated above. Since \(S(r_D+\delta)=S_D+S'(r_D)\delta+O(\delta^2)\), substitution of (3.10) yields (3.6) with \(\kappa_S=S'(r_D)(m!/|T_m|)^{1/m}\).

Because \(F(T)\) at fixed charges satisfies \(F'(T)=-S(T)\) (from \(F=M-TS\) and \(dM=T\,dS\)), integration of (3.6) gives a linear term \(-S_D(T-T_D)\) plus a singular part. If \(s=\operatorname{sgn}(T-T_D)\), then \(dT=s\,dx\) and
\[
 -\int_{T_D}^{T}\sigma\kappa_S\,|u-T_D|^{1/m}\,du
 =-s\,\sigma\,\frac{m}{m+1}\kappa_S\,x^{1+1/m}
 =-s\,\sigma\,B\,x^\gamma,
\]
which is (3.7).

Finally, after subtracting the linear term and the leading singular term \(B x^\gamma\), every remaining Puiseux term has exponent \(\eta\ge\gamma+1/m=1+2/m\), including possible integer analytic terms of order at least \(2\). For \(m\ge2\) one has \(\eta-2>-1\), so its second derivative is integrable at \(0\), and the beta estimate of Lemma 3.1 gives a Caputo derivative of order \(\alpha\le\gamma<\eta\) of order \(x^{\eta-\alpha}\to0\). Terms with integer order at least \(2\) satisfy the same conclusion directly since their second derivative is bounded near \(0\) and the convolution integral is \(O(|T-T_D|^{2-\alpha})\). Hence only the leading singular term \(B x^\gamma\) contributes to the limit. Applying Lemma 3.1 to \(x=|T-T_D|\) (the change of variable \(T\mapsto x\) only changes the orientation sign) gives exactly (3.8); for \(\alpha>\gamma\) the leading divergence \(x^{\gamma-\alpha}\) likewise dominates every remainder term. ∎

#### Remark 3.3 (Comparison with the classical Ehrenfest order)

The usual integer Ehrenfest order is the first integer derivative of \(F\) that is discontinuous/divergent. At a Davies point \(F\) is \(C^1\) because \(S\) is finite, while \(F''=-S_T=-S'(r_h)/T_H'(r_h)\) diverges like \(|T-T_D|^{-1+1/m}\). Thus the classical integer classification sees only “second-order” for every \(m\). The fractional threshold (3.8) resolves different multiplicities \(m\), exactly as in the generalized Ehrenfest proposal; the derivation above makes the regularity assumptions, endpoint convention and dependence on \(m\) explicit. In particular \(m=2\) gives \(\gamma=3/2\) and \(m=3\) gives \(\gamma=4/3\).

---

## 4. Exact black-hole thresholds and amplitudes

### Corollary 4.1 (Reissner--Nordstr\"om and Schwarzschild--AdS: \(m=2\), $\gamma=3/2$)

(a) For Reissner--Nordstr\"om (\(L=\infty\), fixed \(Q>0\)),
\[
 T_H(r)=\frac{1}{4\pi}\left(\frac1r-\frac{Q^2}{r^3}\right),\qquad
 T_H'(r)=\frac{3Q^2-r^2}{4\pi r^4}.
\tag{4.1}
\]
There is exactly one positive Davies point
\[
 r_D=\sqrt3\,|Q|,\qquad
 T_D=\frac{\sqrt3}{18\pi |Q|},\qquad
 T_H''(r_D)=-\frac{\sqrt3}{18\pi |Q|^3}<0,
\tag{4.2}
\]
so it is a temperature maximum and \(m=2\). Therefore \(\gamma=3/2\), and the free-energy singular amplitude is
\[
 B_{\rm RN}=8\,3^{1/4}\pi^{3/2}|Q|^{5/2}.
\tag{4.3}
\]

(b) For Schwarzschild--AdS\(_4\) (\(Q=0\), \(\Lambda=-3/L^2<0\), \(L>0\)),
\[
 T_H(r)=\frac{1+3r^2/L^2}{4\pi r},\qquad
 T_H'(r)=\frac{3r^2-L^2}{4\pi L^2r^2}.
\tag{4.4}
\]
The unique positive Davies point is a minimum:
\[
 r_D=\frac{L}{\sqrt3},\qquad
 T_D=\frac{\sqrt3}{2\pi L},\qquad
 T_H''(r_D)=\frac{3\sqrt3}{2\pi L^3}>0,
\tag{4.5}
\]
so \(m=2\), \(\gamma=3/2\), and
\[
 B_{\rm SAdS}=\frac{8\,3^{3/4}\pi^{3/2}L^{5/2}}{27}.
\tag{4.6}
\]
(c) For Schwarzschild--de Sitter (\(\Lambda=+3/L^2\)),
\[
 T_H(r)=\frac{1}{4\pi}\left(\frac1r-\frac{3r}{L^2}\right),\qquad
 T_H'(r)=-\frac{1}{4\pi}\left(\frac1{r^2}+\frac{3}{L^2}\right)<0,
\tag{4.7}
\]
and for Schwarzschild (\(L=\infty\)) \(T_H'(r)=-1/(4\pi r^2)<0\); neither has a finite Davies point.

#### Proof

Statements follow by direct differentiation; (4.3) and (4.6) follow from \(B=\frac23 S'(r_D)(2/|T_H''(r_D)|)^{1/2}\) with \(S'(r)=2\pi r\). ∎

### Corollary 4.2 (Reissner--Nordstr\"om--AdS: sharp threshold \(Q=L/6\) and order \(4/3\))

For Reissner--Nordstr\"om--AdS\(_4\) at fixed \(Q,L\),
\[
 T_H(r)=\frac{1}{4\pi}\left(\frac1r-\frac{Q^2}{r^3}+\frac{3r}{L^2}\right).
\tag{4.8}
\]
Then
\[
 T_H'(r)=\frac{3L^2Q^2-L^2r^2+3r^4}{4\pi L^2r^4},\qquad
 T_H''(r)=\frac{r^2-6Q^2}{2\pi r^5}.
\tag{4.9}
\]
Writing \(y=r^2\), the equation \(T_H'=0\) becomes
\[
 3y^2-L^2y+3L^2Q^2=0,
\tag{4.10}
\]
whose discriminant is
\[
 \Delta=L^4-36L^2Q^2=L^2(L^2-36Q^2).
\tag{4.11}
\]
Thus:

- If \(0<Q<L/6\) (\(\Delta>0\)), there are two distinct positive simple zeros of \(T_H'\), each with \(m=2\) and threshold \(\gamma=3/2\).
- If \(Q=L/6\), these merge at
  \[
  r_c=\frac{L}{\sqrt6}=\sqrt6\,Q,
  \qquad T_c=\frac{\sqrt6}{3\pi L}=\frac{\sqrt6}{18\pi Q},
  \tag{4.12}
  \]
  with
  \[
  T_H'(r_c)=T_H''(r_c)=0,\qquad
  T_H'''(r_c)=\frac{36}{\pi L^4}>0.
  \tag{4.13}
  \]
  Hence \(m=3\) and \(\gamma=4/3\).
- If \(Q>L/6\) (\(\Delta<0\)), there is no Davies point.

At the codimension-one critical case \(Q=L/6\) the free-energy singular amplitude is
\[
 B_c=\frac{6^{1/6}}{4}\,\pi^{4/3}L^{7/3},
\tag{4.14}
\]
and the critical-anchored Caputo derivative at order \(4/3\) has finite nonzero one-sided limit \(\pm B_c\Gamma(7/3)\), whereas at every \(4/3<\alpha<2\) it diverges.

#### Proof

Substitute \(y=r^2\) in the numerator of \(T_H'\); the discriminant statement and the roots follow. At \(Q=L/6\), \(y=L^2/6\) is a double root of \(T_H'\) and one checks \(T_H''=0\); the displayed \(T_H'''\) follows from differentiating (4.8). The value \(B_c\) uses \(S'(r_c)=2\pi r_c=2\pi L/\sqrt6\), \(m=3\), and
\[
 B_c=\frac34\cdot\frac{2\pi L}{\sqrt6}\left(\frac{6}{36/(\pi L^4)}\right)^{1/3}
 =\frac{6^{1/6}}4\pi^{4/3}L^{7/3}.
\]
∎

### Proposition 4.3 (Kerr and Kerr--Newman have a unique \(m=2\) Davies point)

(a) For Kerr with \(Q=0\) and \(a>0\),
\[
 T_H(r)=\frac{r^2-a^2}{4\pi r(r^2+a^2)},\qquad
 \operatorname{num}(T_H')=a^4+4a^2r^2-r^4.
\tag{4.15}
\]
The unique positive zero is
\[
 r_D=a\sqrt{2+\sqrt5}>a,\qquad T_H''(r_D)<0,
\tag{4.16}
\]
so it is a maximum with \(m=2\) and threshold \(\gamma=3/2\).

(b) For Kerr--Newman with fixed \(a,Q\) and \(b^2=a^2+Q^2\),
\[
 T_H(r)=\frac{r^2-b^2}{4\pi r(r^2+a^2)},
\tag{4.17}
\]
and with \(y=r^2\),
\[
 T_H'(r)=0
 \iff y^2-(a^2+3b^2)y-a^2b^2=0
 \iff y=y_D:=\frac{a^2+3b^2+\sqrt{(a^2+3b^2)^2+4a^2b^2}}2 .
\tag{4.18}
\]
For \(b>0\), \(y_D>b^2\) is the unique positive root and gives a unique temperature maximum, hence again \(m=2\) and \(\gamma=3/2\). In the limit \(a\to0\) it reduces to \(y_D=3Q^2\) of Corollary 4.1(a); for \(Q=0\), \(b=a\) gives \(y_D=a^2(2+\sqrt5)\) of part (a).

#### Proof

For (4.15), set \(y=r^2\) in \(a^4+4a^2y-y^2=0\) to get \(y=a^2(2+\sqrt5)\); direct substitution in \(T_H''\) gives the negative expression
\[
 T_H''(r_D)=-\frac{25+11\sqrt5}{8\pi a^3\sqrt{2+\sqrt5}(38+17\sqrt5)}<0.
\]
For (4.17), multiplying the derivative by the positive denominator gives the polynomial \(N(y)=a^2b^2+(4a^2+3Q^2)y-y^2\). At \(y=b^2\), \(N(b^2)=2b^2(2a^2+Q^2)>0\), and \(N(y)\to-\infty\) as \(y\to\infty\), with product of roots \(-a^2b^2<0\). Thus there is exactly one positive root \(y_D>b^2\). Since \(T_H\) is positive just outside the horizon, tends to \(0\) at infinity, and has only one stationary point, that point is a maximum. ∎

#### Remark 4.4 (Dependence on the extrinsic parameters)

The threshold \(1+1/m\) is universal once the fixed-charge family is specified, but the location and even existence of the Davies point depends on which thermodynamic parameters are held fixed. The RN--AdS calculation above fixes \(Q,L\); the Kerr--Newman calculation fixes \(a,Q\). Varying \(Q\) simultaneously at \(Q=L/6\) can select different directions in the \((T,Q)\)-plane and changes the coefficient (not the exponent) when the path is non-tangential; the one-parameter statements here are the unambiguous ones. This is another reason a fractional “order” must be accompanied by its thermodynamic path.

---

## 5. Anchor dependence: a fractional derivative is not a thermodynamic state function

### Proposition 5.1 (History dependence at regular points)

For \(0<\alpha<1\) and any differentiable \(F\), the difference between two Caputo derivatives with lower terminals \(T_0<T_1\) is
\[
 {}^{C}D_{T_0+}^{\alpha}F(T)-{}^{C}D_{T_1+}^{\alpha}F(T)
 =\frac{1}{\Gamma(1-\alpha)}\int_{T_0}^{T_1}\frac{F'(t)}{(T-t)^{\alpha}}\,dt
 \qquad (T>T_1).
\tag{5.1}
\]
For \(1<\alpha<2\) the analogous difference is the integral of \(F''\) over \([T_0,T_1]\) divided by \(\Gamma(2-\alpha)\). Thus a Caputo derivative of a thermodynamic potential is not determined by the equilibrium state at \(T\); it depends on the whole thermal history between the lower terminal and \(T\). Only integer derivatives \(\alpha\in{\mathbb N}_0\) are state functions.

#### Proof

Insert (1.8) and split the integration interval \([T_0,T]=[T_0,T_1]\cup[T_1,T]\). ∎

### Theorem 5.2 (Critical-point limit depends on the anchor; the apparent finite jump is not universal)

Let \(F_{\rm s}(T)=B(T_D-T)^\gamma\) with \(B>0\), \(\gamma\in(1,2)\), defined for \(T<T_D\), as in the singular part of a temperature maximum (e.g. RN or Kerr with \(m=2\), \(\gamma=3/2\)). Compare two legitimate Caputo prescriptions of order \(1<\alpha<2\):

(i) **Critical-anchored right-sided derivative** from \(T_D\) toward \(T=T_D-x\), \(x\downarrow0\): set \(x=T_D-T>0\) and \(G(x):=F_{\rm s}(T_D-x)=B x^\gamma\). The right-sided Caputo derivative of order \(1<\alpha<2\) in \(T\) equals the left Caputo derivative of \(G\) in \(x\), so applying Lemma 3.1 gives
\[
 {}^{C}D_{\rm crit}^{\alpha}F_{\rm s}(T_D-x)
 =B\,\frac{\Gamma(\gamma+1)}{\Gamma(\gamma+1-\alpha)}\,x^{\gamma-\alpha},
\tag{5.2}
\]
and therefore its limit is \(0\) for \(\alpha<\gamma\), \(B\Gamma(\gamma+1)\) for \(\alpha=\gamma\), and divergent as \(B x^{\gamma-\alpha}\) for \(\alpha>\gamma\).

(ii) **Fixed lower-terminal left Caputo derivative** with \(T_0<T_D\), evaluated at \(T=T_D-\delta\), \(\delta\downarrow0\):
\[
 {}^{C}D_{T_0+}^{\alpha}F_{\rm s}(T_D-\delta)
 =\frac{B\gamma(\gamma-1)}{\Gamma(2-\alpha)}
 \int_{\delta}^{x_0}(x-\delta)^{1-\alpha}x^{\gamma-2}\,dx,
 \qquad x_0:=T_D-T_0>0.
\tag{5.3}
\]
Then:
\[
 \lim_{\delta\downarrow0}{}^{C}D_{T_0+}^{\alpha}F_{\rm s}(T_D-\delta)
 =
 \frac{B\gamma(\gamma-1)}{\Gamma(2-\alpha)}
 \frac{x_0^{\gamma-\alpha}}{\gamma-\alpha}\neq0
 \quad\text{for }1<\alpha<\gamma,
\tag{5.4}
\]
while at \(\alpha=\gamma\),
\[
 {}^{C}D_{T_0+}^{\gamma}F_{\rm s}(T_D-\delta)
 \sim \frac{B\gamma(\gamma-1)}{\Gamma(2-\gamma)}
 \log\frac{x_0}{\delta}\longrightarrow+\infty
 \qquad(\delta\downarrow0),
\tag{5.5}
\]
and for \(\gamma<\alpha<2\) it diverges as a power \(\delta^{\gamma-\alpha}\).

#### Proof

In (5.3), change variable from \(t\) to \(x=T_D-t\); then \(T_D-\delta-t=x-\delta\), \(F_{\rm s}''(t)=B\gamma(\gamma-1)x^{\gamma-2}\). At \(\alpha<\gamma\), dominated convergence as \(\delta\to0\) gives
\[
 \int_0^{x_0}x^{1-\alpha+\gamma-2}\,dx
 =\frac{x_0^{\gamma-\alpha}}{\gamma-\alpha}.
\]
At \(\alpha=\gamma\), the integrand near \(x=0\) is \(\sim x^{-1}\), producing the stated logarithm. For \(\alpha>\gamma\) it is \(\sim x^{\gamma-\alpha-1}\), giving power divergence. ∎

#### Consequence 5.3

The statement “the fractional derivative vanishes below order \(\gamma\), has a finite value at \(\alpha=\gamma\), and diverges above it”, used in the generalized Ehrenfest literature, is the **critical-anchored** statement (i). It is a valid and useful convention, but it is not the same as evaluating a left Caputo derivative from a fixed low-temperature reference point: in that case the same singularity gives a nonzero finite limit already for \(\alpha<\gamma\) and a logarithmic divergence at \(\alpha=\gamma\). Thus the *threshold* \(\gamma\) is robust, while the finite-jump claim depends on the anchor. Any physical interpretation of a fractional phase-transition order must state its fractional convention and lower terminal.

---

## 6. Fractional time derivatives on the Euclidean horizon circle and KMS periodicity

The previous sections concern thermodynamic potentials. We now test the other natural place where fractional calculus touches horizon temperature: the Euclidean time circle of a black hole instanton.

### Proposition 6.1 (Euclidean regularity fixes the period)

For a static metric (1.1) with a nondegenerate horizon, put \(t=-i\tau\). Near \(r=r_h\), let \(\rho\) be proper radial distance, \(d\rho=dr/\sqrt{f(r)}\). Then
\[
 \rho=\frac{2\sqrt{r-r_h}}{\sqrt{f'(r_h)}}\bigl(1+O(r-r_h)\bigr),
\]
and the Euclidean metric takes the regular polar form
\[
 ds_E^2=d\rho^2+\rho^2\left(\frac{f'(r_h)}2\right)^2d\tau^2+\cdots .
\tag{6.1}
\]
Absence of a conical singularity at \(\rho=0\) requires \(\frac{f'(r_h)}2\,\tau\) to have period \(2\pi\), hence
\[
 \tau\sim\tau+\beta,\qquad
 \beta=\frac{4\pi}{f'(r_h)}=\frac{2\pi}{\kappa}=\frac1{T_H}.
\tag{6.2}
\]
In a Hartle--Hawking/KMS thermal state, bosonic Euclidean Green functions obey \(G(\tau+\beta)=G(\tau)\). This relation is exact and independent of any fractional modification.

### Counterexample 6.2 (Anchored Caputo derivative destroys KMS periodicity)

Let \(f\) be a smooth \(\beta\)-periodic function on the Euclidean thermal circle, and let an anchored Caputo derivative on one period be given by (1.8) starting at \(\tau=0\). For \(0<\alpha<1\),
\[
 {}^{C}D_{0+}^{\alpha}f(0)=0,\qquad
 {}^{C}D_{0+}^{\alpha}f(\beta)
 =\frac{1}{\Gamma(1-\alpha)}
 \int_0^\beta(\beta-s)^{-\alpha}f'(s)\,ds .
\tag{6.3}
\]
Therefore the seam defect is
\[
 \Delta_\beta^{\alpha}[f]
 := {}^{C}D_{0+}^{\alpha}f(\beta)-{}^{C}D_{0+}^{\alpha}f(0)
 =\frac{1}{\Gamma(1-\alpha)}
 \int_0^\beta(\beta-s)^{-\alpha}f'(s)\,ds .
\tag{6.4}
\]
Take \(\beta=1\), \(f(\tau)=\cos(2\pi\tau)\), and \(\alpha=\tfrac12\). Since \(f'(\tau)=-2\pi\sin(2\pi\tau)\), substitution \(u=1-s\) gives
\[
 \Delta_1^{1/2}[f]
 =\frac{2\pi}{\sqrt{\pi}}\int_0^1 u^{-1/2}\sin(2\pi u)\,du .
\tag{6.5}
\]
With \(u=x^2\),
\[
 \int_0^1u^{-1/2}\sin(2\pi u)\,du
 =2\int_0^1\sin(2\pi x^2)\,dx
 =S_{\rm F}(2),
\tag{6.6}
\]
where \(S_{\rm F}(z)=\int_0^z\sin(\pi t^2/2)\,dt\) is the Fresnel sine integral. Hence
\[
 \Delta_1^{1/2}[\cos(2\pi\tau)]
 =2\sqrt{\pi}\,S_{\rm F}(2)
 \approx 1.217376883154134>0.
\tag{6.7}
\]
Thus a \(\beta\)-periodic function is mapped to a non-periodic function: \(f(0)=f(1)\) but its Caputo derivative takes different values at the two identified points. Any KMS correlator containing this mode (or any mode with nonzero linear functional (6.4)) has its periodicity broken by the anchored derivative. The same conclusion holds for the RL derivative with an anchor, even more strongly: its derivative of a constant is \(\tau^{-\alpha}/\Gamma(1-\alpha)\), which is singular at the anchor.

### Proposition 6.3 (The only translation-invariant fractional derivative on the thermal circle is nonlocal Fourier multiplication)

If a linear operator \(D_\beta^{\alpha}\) commutes with translations \(\tau\mapsto\tau+s\) on \(L^2(S^1_\beta)\), then in the Fourier basis it is diagonal:
\[
 D_\beta^{\alpha}e^{i\omega_n\tau}=\lambda_n e^{i\omega_n\tau},\qquad \omega_n=\frac{2\pi n}{\beta}.
\tag{6.8}
\]
The canonical fractional choice \(\lambda_n=(i\omega_n)^\alpha\) (with \(\lambda_0=0\)) preserves periodicity and is given by (1.10). For noninteger \(\alpha\notin2{\mathbb Z}\), these eigenvalues are complex; for real scalar fields the Hermitian part of the quadratic form is proportional to \(\cos(\pi\alpha/2)| \omega_n|^\alpha\), while any symmetrized absolute-order operator has eigenvalues \(|\omega_n|^\alpha\). In either case it is a nonlocal functional involving all Matsubara modes on the entire thermal circle, and it is not a finite-order local differential operator. The only finite-order translation-invariant operators on the circle are polynomials in \(\partial_\tau\), i.e. integer orders.

#### Proof

Translation invariance means the matrix of \(D_\beta^\alpha\) in the Fourier basis is diagonal. The eigenvalue statement is then definition. A finite-order local operator has polynomial symbol in \(\omega_n\) (hence integer powers of \(i\omega_n\)); a symbol \(|\omega_n|^\alpha\) or \((i\omega_n)^\alpha\) for \(\alpha\notin{\mathbb N}\) is not a polynomial. ∎

### Corollary 6.4 (Consequences for fractional modifications of horizon thermal physics)

(a) A fractional derivative with an arbitrary fixed base point on the Euclidean section cannot be inserted into a horizon operator while preserving the exact KMS periodicity fixed by (6.2), except on the special accidental subspace where (6.4) vanishes (or at integer order).

(b) A periodic Fourier/Weyl fractional operator can preserve KMS periodicity, but it is nonlocal along the entire thermal circle and its dimensional coefficient must carry a scale \(T_H^{1-\alpha}\) or another mass scale. It therefore cannot define a local, background-independent correction to Einstein dynamics; it is a thermal effective description at a specified inverse temperature.

(c) Only integer-order local derivatives preserve both finite order and the geometry-fixed KMS period. This is a sharp obstruction to naive fractional-general-relativity constructions based on a fixed Euclidean time slice.

---

## 7. What fractional calculus can and cannot contribute in this arena

The exact results above give a narrow but definite answer.

**Can contribute:**

1. A finer diagnostic of critical points of black-hole temperature: the multiplicity \(m\) of a stationary temperature produces a universal Puiseux exponent \(\gamma=1+1/m\); the corresponding critical-anchored Caputo derivative has the sharp threshold \(\alpha=\gamma\). This distinguishes \(m=2\) Davies extrema (\(\gamma=3/2\)) from the \(m=3\) RN--AdS critical point (\(\gamma=4/3\)) and generalizes to Kerr/Kerr--Newman and Schwarzschild--AdS.
2. Exact consistency tests: fractional RL cumulations of entropy and periodic fractional time operators can be tested against the first law and KMS periodicity, producing explicit contradictions when misapplied.
3. Dimensionless threshold classifications that can be verified symbolically and numerically.

**Cannot contribute (under the stated hypotheses):**

1. An area-only fractional entropy deformation cannot coexist with the standard Hawking temperature and ordinary first law on the full Schwarzschild/RN--AdS family; the derivative must be \(1/4G\) and hence the entropy is uniquely Bekenstein--Hawking plus a constant.
2. A Caputo or RL derivative anchored at a fixed point on the Euclidean horizon circle cannot preserve KMS periodicity; a translation-invariant fractional replacement exists but is nonlocal in all Matsubara modes and requires a temperature/mass scale.
3. The finite-jump fractional phase-transition criterion is anchor-dependent; the robust invariant is the threshold exponent \(\gamma=1+1/m\), not the finite value of a particular anchored derivative.
4. Nothing in these calculations supplies a covariant local replacement for the Einstein equations; the Euclidean-circle analysis shows why time-fractional nonlocality conflicts with the geometric regularity that fixes Hawking temperature.

---

## 8. Computational verification

All symbolic identities and numerical asymptotics are checked in `verify.py`, with complete output saved in `verify_output.txt`. The checks include:

1. The required entropy-area derivative \(S'(A)=1/4\) from the Schwarzschild first law, and the exact ratio \(T_{\rm imp}/T_H=\Gamma(\beta+1)(\ell_*^2/A)^\beta\) for the RL cumulation.
2. Exact derivatives and critical radii for Schwarzschild--AdS, RN, RN--AdS (including the discriminant \(L^2(L^2-36Q^2)\), \(Q_c=L/6\), and \(T_H'''(r_c)=36/(\pi L^4)\)), Kerr (root \(a\sqrt{2+\sqrt5}\)) and Kerr--Newman.
3. The Caputo power formula (3.2), giving limit \(0\) below \(\gamma\), finite \(\Gamma(\gamma+1)\) at \(\gamma\), and divergence above \(\gamma\) at 60-digit precision.
4. The fixed-anchor calculation (5.3): convergence to the finite nonzero value (5.4) for \(\alpha<\gamma\), logarithmic growth with coefficient \(\gamma(\gamma-1)B/\Gamma(2-\gamma)\) at \(\alpha=\gamma\), and power divergence for \(\alpha>\gamma\).
5. The Fresnel identity \(\Delta_1^{1/2}[\cos(2\pi\tau)]=2\sqrt\pi S_{\rm F}(2)=1.217376883154134\ldots\), matching numerical quadrature to 40 digits.

No unverified numerical parameter is used in any theorem.

---

## 9. Open points

1. **Multiparameter critical surfaces.** At the RN--AdS critical point \(Q=L/6\), varying temperature and charge along arbitrary paths changes the finite coefficient of the fractional derivative. A complete path-independent definition of fractional order on a multidimensional thermodynamic manifold would require a choice of vector field; its geometric invariance under reparametrizations of the state space is not established here.
2. **Dynamical (nonlinear, non-equilibrium) horizons.** The present results are equilibrium and near-equilibrium statements. Fractional derivatives in dynamical horizon equations (e.g. viscous or memory horizons) would have to address the same slicing and base-point issues as the Euclidean KMS obstruction; no claim is made here.
3. **Full generally covariant fractional gravity.** This direction does not construct a generally covariant nonlocal action and does not address the constraint algebra or initial-value problem; those are separate questions (and are being treated by other directions of the swarm).
4. **Integer-order limits and anomalous dimensions.** The coefficients \(B_{\rm RN}\), \(B_{\rm SAdS}\), \(B_c\) are exact at leading Puiseux order; subleading corrections from the analytic metric functions are computable but do not affect the threshold \(\gamma\). Whether the dimensionless amplitudes \(B T_D^\gamma\) have a universal interpretation across black-hole families is left open.

---

### References and separation of prior vs derived results

See `references.md` for the separation between classical/prior literature and the exact results established in this report.
