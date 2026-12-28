# Second and fourth moments of the fractional gravitational-wave energy density in the Gaussian fractional-noise model

**Member:** m7 (swarm `smy55p1ko`, direction `d5`; Target P10, Part VIII open point 3)  
**Status:** self-contained exact result. All statements below are proved in this report; all numerical and symbolic checks are performed by `verify.py`, whose saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. No literature-priority claim is made.

---

## 0. Scope and relation to the prior volume

This report settles the third open point of Part VIII of `results/fractional_general_relativity_findings.tex` and of the accepted report of member m3 of swarm `smy3iinmw`: the computation of the fluctuations (second and fourth moments) of the quadratic transverse-traceless (TT) gravitational-wave energy density in the Gaussian fractional-noise model, and the question whether the finite-mean ultraviolet regime also has finite fluctuations.

We use the model and notation of the archived Part VIII report exactly as stated in its equations (2.7)--(2.13), (4.1)--(4.13) and (5.1)--(5.4). In particular, the background is flat \(D=d+1\) dimensional Minkowski space with a preferred time, the noise is Gaussian and factorized in Fourier space, and the quadratic TT energy density is the Isaacson/quadrupole expression whose expectation is equation (2.13) of that report. Nothing already proved there is re-proved; the mean-density thresholds and high-momentum mode asymptotics are quoted as prior input.

The new results are:

1. the exact local covariance matrix of \(\dot h_{ij}\) and \(\partial_k h_{ij}\) at a point, which reduces the random local energy density to a sum of \(d+1\) independent squares of Gaussians;
2. the exact cumulant generating function, all cumulants, the variance and the fourth cumulant of the local energy density, with explicit constants \(V_0,V_1\) and the sharp equivalence
   \[
   \text{finite mean}\iff \text{finite local variance}\iff \text{finite local fourth cumulant}\iff \beta+H>\frac{d+1}{2};
   \]
3. the exact finite-mean fluctuation ratios (variance-to-mean-squared and excess kurtosis) and their sharp universal bounds;
4. the exact finite-volume averaged second cumulant, its \(1/\mathcal V\) thermodynamic scaling, and its UV convergence condition \(\beta+H>(d+2)/4\), which is strictly weaker than the mean condition;
5. closed forms at the Markov endpoint \(H=1/2\), including a late-time universal limit of the relative fluctuation, and the exact borderline \((\log\Lambda)^2\) divergence under a sharp UV cutoff.

This direction is disjoint from the active de Sitter Volterra memory direction and from the causal Lorentz-covariant noise-kernel classification; neither is touched here. The scope limitations are collected in Section 7.

---

## 1. Model, conventions, and the random energy density

We keep the conventions of the archived Part VIII report:

\[
C_\beta(k)=A^2(k^2+\mu^2)^{-\beta},\qquad k=|\mathbf k|,\qquad A>0,\quad \mu>0,\quad \beta\in\mathbb R,
\tag{1.1}
\]
with spatial dimension \(d\ge 1\), Hurst index \(H\in[1/2,1)\), and \(\sigma>0\). For each Fourier mode \(\mathbf k\) and each polarization \(\lambda=1,\dots,N_{\rm pol}\) (with \(N_{\rm pol}=2\) in \(D=4\)), the centered circular complex Gaussian source \(\xi_{\mathbf k\lambda}(t)\) satisfies \(\xi_{-\mathbf k,\lambda}=\xi_{\mathbf k,\lambda}^*\) and
\[
\mathbb E\!\left[\xi_{\mathbf k\lambda}(t)\overline{\xi_{\mathbf q\mu}(s)}\right]
=(2\pi)^d\delta(\mathbf k-\mathbf q)\,C_\beta(k)\,C_H^{\rm time}(t-s)\,\delta_{\lambda\mu},
\tag{1.2}
\]
where \(C_H^{\rm time}(\tau)=\sigma^2H(2H-1)|\tau|^{2H-2}\) for \(H\in(1/2,1)\) and \(C_{1/2}^{\rm time}(\tau)=\sigma^2\delta(\tau)\).

Each real scalar polarization amplitude \(h_\lambda(t,\mathbf x)\) is defined by
\[
h_\lambda(t,\mathbf x)=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}\,h_{\mathbf k\lambda}(t)\,e^{i\mathbf k\cdot\mathbf x},
\qquad
h_{\mathbf k\lambda}(t)=\int_0^t\frac{\sin k(t-s)}{k}\,\xi_{\mathbf k\lambda}(s)\,ds,
\qquad
\dot h_{\mathbf k\lambda}(t)=\int_0^t\cos k(t-s)\,\xi_{\mathbf k\lambda}(s)\,ds.
\tag{1.3}
\]
This is the scalar-polarization representation equivalent to the archived equations (2.8)--(2.12): the archived energy density (2.13) is the sum over \(N_{\rm pol}\) identical polarization sectors. Define the equal-time mode covariances
\[
P_h(k,t):=\mathbb E|h_{\mathbf k\lambda}(t)|^2,\qquad
P_{\dot h}(k,t):=\mathbb E|\dot h_{\mathbf k\lambda}(t)|^2,
\]
and the real cross covariance
\[
P_{h\dot h}(k,t):=\mathbb E\!\left[h_{\mathbf k\lambda}(t)\overline{\dot h_{\mathbf k\lambda}(t)}\right]
\quad\text{(independent of }\lambda\text{ and real),}
\tag{1.4}
\]
so that, for \(H>1/2\),
\[
P_{\dot h}=C_\beta\gamma_H I_c,\qquad k^2P_h=C_\beta\gamma_H I_s,
\qquad \gamma_H:=\sigma^2H(2H-1),
\tag{1.5}
\]
with \(I_c,I_s\) the archived absolutely convergent double integrals (4.5)--(4.6) and one-dimensional forms (4.7)--(4.8). At \(H=1/2\) the archived closed forms are
\[
P_{\dot h}(k,t)=C_\beta(k)\sigma^2\left(\frac t2+\frac{\sin(2kt)}{4k}\right),
\qquad
k^2P_h(k,t)=C_\beta(k)\sigma^2\left(\frac t2-\frac{\sin(2kt)}{4k}\right).
\tag{1.6}
\]

**Random local energy density.** The random quadratic TT energy density whose expectation is the archived equation (2.13) is
\[
\rho(t,\mathbf x):=\frac{1}{32\pi G}\sum_{\lambda=1}^{N_{\rm pol}}
\left[\,\dot h_\lambda(t,\mathbf x)^2+\sum_{a=1}^d\bigl(\partial_a h_\lambda(t,\mathbf x)\bigr)^2\right].
\tag{1.7}
\]
Indeed, by the covariance (1.2) and spatial homogeneity,
\[
\mathbb E\rho(t,\mathbf x)
=\frac{N_{\rm pol}}{32\pi G}\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}
\left[P_{\dot h}(k,t)+k^2P_h(k,t)\right]
=\rho_{\rm GW}(t),
\tag{1.8}
\]
which is exactly the archived (2.13). The representation (1.7) is the natural random variable of which (2.13) is the mean; for the standard 4D TT field with \(N_{\rm pol}=2\) and polarization normalization absorbed in the archived convention, it is the usual Isaacson expression \((32\pi G)^{-1}\langle\dot h_{ij}\dot h_{ij}+\partial_k h_{ij}\partial_k h_{ij}\rangle\). All thresholds and dimensionless ratios below are independent of the overall energy-density normalization.

Define the two coincidence variances (finite or \(+\infty\))
\[
V_0(t):=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}\,P_{\dot h}(k,t),
\qquad
V_1(t):=\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}\,k^2P_h(k,t),
\tag{1.9}
\]
and their sharp-cutoff versions \(V_j^\Lambda(t)\) obtained by restricting \(|\mathbf k|\le\Lambda\). Then
\[
\mathbb E\rho(t,\mathbf x)=\frac{N_{\rm pol}}{32\pi G}\bigl(V_0(t)+V_1(t)\bigr).
\tag{1.10}
\]
We will prove in Section 4 that both \(V_0\) and \(V_1\) are finite if and only if \(\beta+H>(d+1)/2\), the archived mean-energy threshold.

For the finite-volume discussion of Section 5 we also use a periodic box of side \(L\), volume \(\mathcal V=L^d\), and wavevectors \(\mathbf k\in K_L=(2\pi/L)\mathbb Z^d\), with box-normalized modes \(h_{\mathbf k\lambda}=\mathcal V^{-1/2}\int_{\mathcal V}d^dx\,h_\lambda(t,\mathbf x)e^{-i\mathbf k\cdot\mathbf x}\) satisfying \(\mathbb E[h_{\mathbf k\lambda}\overline{h_{\mathbf q\mu}}]=\delta_{\mathbf k\mathbf q}\delta_{\lambda\mu}P_h(k,t)\) and \(\mathbb E[h_{\mathbf k\lambda}h_{\mathbf q\mu}]=\delta_{\mathbf k,-\mathbf q}\delta_{\lambda\mu}P_h(k,t)\), and analogously for \(\dot h\). The spatially averaged random energy density is
\[
\bar\rho_{\mathcal V}(t):=\frac{1}{\mathcal V}\int_{\mathcal V}d^dx\,\rho(t,\mathbf x)
=\frac{1}{32\pi G\,\mathcal V}\sum_{\lambda=1}^{N_{\rm pol}}\sum_{\mathbf k\in K_L}
\left[\,|\dot h_{\mathbf k\lambda}(t)|^2+k^2|h_{\mathbf k\lambda}(t)|^2\right].
\tag{1.11}
\]
Its expectation tends to (1.8) as \(L\to\infty\); its variance is computed exactly in Section 5.

---

## 2. Mode covariance identities

We need one additional mode covariance, \(P_{h\dot h}\), and its ultraviolet behavior.

### Lemma 1 (cross mode covariance)

Let \(t>0\), \(k>0\), and \(H\in[1/2,1)\).

1. For \(H\in(1/2,1)\),
   \[
   P_{h\dot h}(k,t)
   =\frac{C_\beta(k)\gamma_H}{2k^2}\int_0^t \tau^{2H-2}
   \bigl[\cos(k\tau)-\cos(2kt-k\tau)\bigr]\,d\tau ,
   \tag{2.1}
   \]
   where \(\gamma_H=\sigma^2H(2H-1)\).
2. At \(H=1/2\),
   \[
   P_{h\dot h}(k,t)=C_\beta(k)\sigma^2\,\frac{\sin^2(kt)}{2k^2}.
   \tag{2.2}
   \]
3. For every \(H\in[1/2,1)\), \(P_{h\dot h}(k,t)\) is real, continuous in \(k\ge0\), and bounded at \(k=0\) by
   \[
   P_{h\dot h}(0,t)=C_\beta(0)\sigma^2\,\frac{t^{2H+1}}{2},
   \tag{2.3}
   \]
   with the convention \(t^{2}\) at \(H=1/2\). As \(k\to+\infty\), for \(H\in(1/2,1)\),
   \[
   P_{h\dot h}(k,t)=O\!\left(C_\beta(k)\,k^{-1-2H}\right);
   \tag{2.4}
   \]
   at \(H=1/2\), (2.2) gives the sharper \(O(C_\beta(k)k^{-2})\).

#### Proof

Put \(u=t-s\), \(v=t-s'\) in the defining double integral
\[
I_{h\dot h}:=\int_0^t\!\!\int_0^t \frac{\sin k(t-s)}{k}\cos k(t-s')\,|s-s'|^{2H-2}\,ds\,ds'
=\frac1k\int_0^t\!\!\int_0^t \sin(ku)\cos(kv)\,|u-v|^{2H-2}\,du\,dv .
\]
The domain and \(|u-v|\) are symmetric under \(u\leftrightarrow v\). Adding the integrand to its swap gives
\[
I_{h\dot h}=\frac{1}{2k}\int_0^t\!\!\int_0^t \sin(k(u+v))\,|u-v|^{2H-2}\,du\,dv .
\]
Let \(\tau=u-v\), use the two symmetric halves \(u\ge v\) and \(v\ge u\), and integrate over \(v\in[0,t-\tau]\):
\[
\int_0^{t-\tau}\sin(k(2v+\tau))\,dv
=\frac{\cos(k\tau)-\cos(2kt-k\tau)}{2k}.
\]
Substitution gives (2.1) for \(H>1/2\). For (2.2), start from the white-noise covariance \(C_{1/2}^{\rm time}(s-s')=\sigma^2\delta(s-s')\):
\[
P_{h\dot h}(k,t)=C_\beta(k)\sigma^2\int_0^t\frac{\sin k(t-s)}{k}\cos k(t-s)\,ds
=C_\beta(k)\sigma^2\frac{\sin^2(kt)}{2k^2}.
\]
For (2.3), expand \(\cos(k\tau)-\cos(2kt-k\tau)\) at small \(k\):
\[
\cos(k\tau)-\cos(2kt-k\tau)
=\frac{(2kt-k\tau)^2-(k\tau)^2}{2}+O(k^4)
=2k^2t(t-\tau)+O(k^4).
\]
Dividing by \(2k^2\) and integrating against \(\tau^{2H-2}\) gives
\[
\int_0^t \tau^{2H-2}\,t(t-\tau)\,d\tau
=\frac{t^{2H+1}}{2H(2H-1)}.
\]
Multiplying by \(\gamma_H=\sigma^2H(2H-1)\) gives (2.3). At \(H=1/2\), (2.2) gives \(k^{-2}\sin^2(kt)\to t^2/2=C_\beta(0)^{-1}P_{h\dot h}(0,t)\).

For (2.4), write the bracket in (2.1) as
\[
\bigl(1-\cos(2kt)\bigr)\cos(k\tau)-\sin(2kt)\sin(k\tau).
\]
With \(\lambda:=2H-1\in(0,1)\), both integrals
\[
\int_0^t \tau^{\lambda-1}\cos(k\tau)\,d\tau,\qquad
\int_0^t \tau^{\lambda-1}\sin(k\tau)\,d\tau
\]
are \(O(k^{-\lambda})\) as \(k\to\infty\): the singularity at \(\tau=0\) produces \(\Gamma(\lambda)e^{\pm i\pi\lambda/2}k^{-\lambda}\) and the endpoint at \(\tau=t\) contributes \(O(k^{-1})\), which is smaller since \(\lambda<1\). Hence the bracket integral in (2.1) is \(O(k^{-\lambda})\), and division by \(2k^2\) gives \(O(k^{-2-\lambda})=O(k^{-1-2H})\). This proves (2.4). \(\square\)

We record the archived high-momentum asymptotics in a form used below. For \(H\in[1/2,1)\), set
\[
D_0(t):=A^2\sigma^2\Gamma(1+2H)\sin(\pi H)\,t>0.
\tag{2.5}
\]
Then, as \(k\to+\infty\) at fixed \(t>0\),
\[
P_{\dot h}(k,t)=\frac12 D_0(t)\,k^{-2\beta-2H+1}\bigl(1+o(1)\bigr),
\qquad
k^2P_h(k,t)=\frac12 D_0(t)\,k^{-2\beta-2H+1}\bigl(1+o(1)\bigr).
\tag{2.6}
\]
For \(H\in(1/2,1)\) this is exactly the archived (4.11)--(4.12) with \(S_H(k)=\sigma^2\Gamma(1+2H)\sin(\pi H)k^{1-2H}\) and \(C_\beta(k)\sim A^2k^{-2\beta}\); for \(H=1/2\) it follows directly from (1.6) with \(\Gamma(2)\sin(\pi/2)=1\). More precisely, the remainders are \(O(C_\beta(k)k^{-2H})\), which at \(H=1/2\) is \(O(C_\beta(k)k^{-1})\). Thus the sum satisfies
\[
P_{\dot h}(k,t)+k^2P_h(k,t)=D_0(t)\,k^{-2\beta-2H+1}\bigl(1+o(1)\bigr).
\tag{2.7}
\]

---

## 3. Local covariance matrix and the exact distribution at a point

We first work with a sharp ultraviolet cutoff \(\Lambda<\infty\) so that all fields and derivatives at a point are smooth finite-variance Gaussian variables. At the end we let \(\Lambda\to\infty\). Let
\[
h_\lambda^\Lambda(t,\mathbf x):=\int_{|\mathbf k|\le\Lambda}\frac{d^dk}{(2\pi)^d}\,h_{\mathbf k\lambda}(t)e^{i\mathbf k\cdot\mathbf x},
\tag{3.1}
\]
and define \(X_0^\lambda:=\dot h_\lambda^\Lambda(t,0)\) and \(X_a^\lambda:=\partial_a h_\lambda^\Lambda(t,0)\), \(a=1,\dots,d\).

### Lemma 2 (coincidence covariance matrix)

For every \(\Lambda<\infty\), every \(\lambda\), and every \(t>0\),
\[
\mathbb E\bigl[(X_0^\lambda)^2\bigr]=V_0^\Lambda(t),\qquad
\mathbb E\bigl[X_a^\lambda X_b^\lambda\bigr]=\frac{\delta_{ab}}d\,V_1^\Lambda(t),\qquad
\mathbb E\bigl[X_0^\lambda X_a^\lambda\bigr]=0,
\tag{3.2}
\]
where \(V_0^\Lambda,V_1^\Lambda\) are the cutoff versions of (1.9). Moreover the polarization sectors are independent, and for each \(\lambda\)
\[
Q_\lambda^\Lambda:=32\pi G\,\rho_\lambda^\Lambda(t,0)
:=(\dot h_\lambda^\Lambda)^2+\sum_{a=1}^d(\partial_a h_\lambda^\Lambda)^2
\ \stackrel{d}{=}\ V_0^\Lambda Z_0^2+\frac{V_1^\Lambda}{d}\sum_{a=1}^d Z_a^2,
\tag{3.3}
\]
where \(Z_0,Z_1,\dots,Z_d\) are independent standard normal variables.

#### Proof

From (1.2) and (1.3),
\[
\mathbb E\bigl[\dot h_{\mathbf k\lambda}(t)\overline{\dot h_{\mathbf q\mu}(t)}\bigr]
=(2\pi)^d\delta(\mathbf k-\mathbf q)\delta_{\lambda\mu}P_{\dot h}(k,t),
\tag{3.4}
\]
and, because the real field obeys \(\dot h_{-\mathbf k,\lambda}=\dot h_{\mathbf k,\lambda}^*\),
\[
\mathbb E\bigl[\dot h_{\mathbf k\lambda}(t)\dot h_{\mathbf q\mu}(t)\bigr]
=(2\pi)^d\delta(\mathbf k+\mathbf q)\delta_{\lambda\mu}P_{\dot h}(k,t).
\tag{3.5}
\]
Analogous formulas hold with \(P_h\) and with the cross covariance \(P_{h\dot h}\). Consequently, at coincident points,
\[
\mathbb E\bigl[\dot h_\lambda^\Lambda(t,0)^2\bigr]
=\int_{|\mathbf k|\le\Lambda}\frac{d^dk}{(2\pi)^d}P_{\dot h}(k,t)=V_0^\Lambda(t),
\]
and
\[
\mathbb E\bigl[\partial_a h_\lambda^\Lambda(t,0)\,\partial_b h_\lambda^\Lambda(t,0)\bigr]
=\int_{|\mathbf k|\le\Lambda}\frac{d^dk}{(2\pi)^d}\,k_ak_bP_h(k,t)
=\frac{\delta_{ab}}d\,V_1^\Lambda(t),
\]
the last step by isotropy of \(P_h(k,t)\). Finally,
\[
\mathbb E\bigl[\dot h_\lambda^\Lambda(t,0)\,\partial_a h_\lambda^\Lambda(t,0)\bigr]
=-i\int_{|\mathbf k|\le\Lambda}\frac{d^dk}{(2\pi)^d}\,k_aP_{h\dot h}(k,t)=0,
\]
because \(P_{h\dot h}(k,t)\) is radial (Lemma 1) and the integrand is odd in \(\mathbf k\). Different polarizations are uncorrelated by the \(\delta_{\lambda\mu}\) in (1.2) and Gaussian, hence independent. At finite \(\Lambda\), the vector \((X_0^\lambda,X_1^\lambda,\dots,X_d^\lambda)\) is jointly centered Gaussian with diagonal covariance \(\operatorname{diag}(V_0^\Lambda,V_1^\Lambda/d,\dots,V_1^\Lambda/d)\), which gives (3.3). \(\square\)

**Remark 1.** The vanishing of the cross covariance at a point is a parity/isotropy effect. For spatially separated points the cross covariance is nonzero and enters the finite-volume variance through \(P_{h\dot h}^2\) in (5.9) and (5.16) below.

---

## 4. Main theorem: local variance, fourth cumulant, and threshold

For a random variable \(X\), let \(\kappa_n(X)\) denote its \(n\)-th cumulant. We recall that for \(Z\sim N(0,1)\) and \(s>0\),
\[
\mathbb E\,e^{u\,sZ^2}=(1-2su)^{-1/2}\quad\bigl(u<(2s)^{-1}\bigr),
\qquad
\kappa_n(sZ^2)=2^{n-1}(n-1)!\,s^n\qquad(n\ge1).
\tag{4.1}
\]
Cumulants add for independent variables and scale by \(c^n\) under \(X\mapsto cX\).

### Theorem 1 (local second and fourth moments)

Let \(d\ge1\), \(H\in[1/2,1)\), \(\beta\in\mathbb R\), \(A,\mu,\sigma>0\), \(t>0\), and let \(\rho(t,\mathbf x)\) be the random local energy density (1.7). Let \(V_0(t),V_1(t)\) be defined by (1.9), and \(D_0(t)\) by (2.5).

1. **(Mean.)**
   \[
   \mathbb E\rho(t,\mathbf x)=\frac{N_{\rm pol}}{32\pi G}\bigl(V_0(t)+V_1(t)\bigr)=\rho_{\rm GW}(t).
   \tag{4.2}
   \]

2. **(Sharp finiteness equivalence.)** The following are equivalent:
   \[
   V_0(t)<\infty,\qquad V_1(t)<\infty,\qquad
   \beta+H>\frac{d+1}{2},\qquad
   \mathbb E\rho(t,\mathbf x)<\infty,
   \]
   and they are also equivalent to finiteness of the local variance, of the local fourth cumulant, and of every local moment of \(\rho(t,\mathbf x)\).

3. **(All cumulants.)** Whenever \(\beta+H>(d+1)/2\), every \(n\ge1\) cumulant is finite and
   \[
   \kappa_n\bigl(\rho(t,\mathbf x)\bigr)
   =\frac{N_{\rm pol}}{(32\pi G)^n}\,
   2^{n-1}(n-1)!\left(V_0(t)^n+d^{\,1-n}V_1(t)^n\right).
   \tag{4.3}
   \]
   In particular,
   \[
   \operatorname{Var}\rho(t,\mathbf x)
   =\frac{N_{\rm pol}}{(32\pi G)^2}\,
   2\left(V_0(t)^2+\frac{V_1(t)^2}{d}\right),
   \tag{4.4}
   \]
   \[
   \kappa_4\bigl(\rho(t,\mathbf x)\bigr)
   =\frac{N_{\rm pol}}{(32\pi G)^4}\,
   48\left(V_0(t)^4+\frac{V_1(t)^4}{d^3}\right),
   \tag{4.5}
   \]
   and the fourth central moment is
   \[
   \mathbb E\left[(\rho-\mathbb E\rho)^4\right]
   =\kappa_4+3\bigl(\operatorname{Var}\rho\bigr)^2.
   \tag{4.6}
   \]

4. **(Moment generating function.)** Under the same condition, for
   \(u<32\pi G/(2\max\{V_0,V_1/d\})\),
   \[
   \mathbb E\,e^{u\rho(t,\mathbf x)}
   =\left(1-\frac{2uV_0}{32\pi G}\right)^{-N_{\rm pol}/2}
    \left(1-\frac{2uV_1}{32\pi G\,d}\right)^{-dN_{\rm pol}/2}.
   \tag{4.7}
   \]

5. **(Dimensionless fluctuation and kurtosis bounds.)** Whenever the moments are finite,
   \[
   R:=\frac{\operatorname{Var}\rho}{(\mathbb E\rho)^2}
   =\frac{2}{N_{\rm pol}}\,
   \frac{V_0^2+V_1^2/d}{(V_0+V_1)^2}
   \in\left[\frac{2}{N_{\rm pol}(d+1)},\,\frac{2}{N_{\rm pol}}\right],
   \tag{4.8}
   \]
   and the excess kurtosis satisfies
   \[
   \gamma_2:=\frac{\kappa_4}{(\operatorname{Var}\rho)^2}
   =\frac{12}{N_{\rm pol}}\,
   \frac{V_0^4+V_1^4/d^3}{(V_0^2+V_1^2/d)^2}
   \in\left[\frac{12}{N_{\rm pol}(d+1)},\,\frac{12}{N_{\rm pol}}\right].
   \tag{4.9}
   \]
   The lower bounds are attained when all \(d+1\) Gaussian component variances coincide, \(V_1=dV_0\); the upper bounds of \(R\) and \(\gamma_2\) are attained in the limits \(V_1/V_0\to0\) (and for \(R\) also \(V_1/V_0\to\infty\)).

6. **(Sharp UV cutoff and borderline divergence.)** If \(|\mathbf k|\le\Lambda\) is imposed in (1.9), then \(V_j^\Lambda<\infty\) for every \(\Lambda<\infty\). At the critical value \(\beta+H=(d+1)/2\),
   \[
   V_0^\Lambda(t)\sim V_1^\Lambda(t)\sim
   \frac{c_d}{2}\,D_0(t)\log\Lambda,
   \qquad
   c_d:=\frac{1}{2^{d-1}\pi^{d/2}\Gamma(d/2)},
   \tag{4.10}
   \]
   and consequently
   \[
   \mathbb E\rho^\Lambda(t,\mathbf x)\sim
   \frac{N_{\rm pol}}{32\pi G}\,c_dD_0(t)\log\Lambda,
   \tag{4.11}
   \]
   \[
   \operatorname{Var}\rho^\Lambda(t,\mathbf x)\sim
   \frac{N_{\rm pol}}{(32\pi G)^2}\,
   \frac{c_d^2}{2}\left(1+\frac1d\right)D_0(t)^2(\log\Lambda)^2,
   \tag{4.12}
   \]
   while the relative fluctuation \(R^\Lambda:=\operatorname{Var}\rho^\Lambda/(\mathbb E\rho^\Lambda)^2\) tends to
   \[
   \lim_{\Lambda\to\infty}R^\Lambda
   =\frac{1+1/d}{2N_{\rm pol}}.
   \tag{4.13}
   \]
   If \(\beta+H<(d+1)/2\), then with \(\delta:=d+1-2\beta-2H>0\),
   \[
   V_0^\Lambda(t)\sim V_1^\Lambda(t)\sim
   \frac{c_d}{2}\,D_0(t)\,\frac{\Lambda^\delta}{\delta},
   \qquad
   \operatorname{Var}\rho^\Lambda\sim
   \frac{N_{\rm pol}}{(32\pi G)^2}\,
   \frac{c_d^2}{2}\left(1+\frac1d\right)D_0(t)^2\frac{\Lambda^{2\delta}}{\delta^2}.
   \tag{4.14}
   \]

#### Proof

**(a) Distribution and cumulants at finite cutoff.** By Lemma 2, for each polarization \(\lambda\), the random variable \(Q_\lambda^\Lambda=32\pi G\,\rho_\lambda^\Lambda(t,0)\) has the law (3.3). By (4.1) with \(s_0=V_0^\Lambda\) and \(s_1=V_1^\Lambda/d\) repeated \(d\) times,
\[
\mathbb E\,e^{uQ_\lambda^\Lambda}
=(1-2uV_0^\Lambda)^{-1/2}\bigl(1-2uV_1^\Lambda/d\bigr)^{-d/2},
\tag{4.15}
\]
and its cumulants are
\[
\kappa_n(Q_\lambda^\Lambda)
=2^{n-1}(n-1)!\left[(V_0^\Lambda)^n+d\left(\frac{V_1^\Lambda}{d}\right)^n\right]
=2^{n-1}(n-1)!\left[(V_0^\Lambda)^n+d^{1-n}(V_1^\Lambda)^n\right].
\tag{4.16}
\]
The \(N_{\rm pol}\) polarizations are independent and identically distributed, so \(\rho^\Lambda(t,0)=(32\pi G)^{-1}\sum_{\lambda=1}^{N_{\rm pol}}Q_\lambda^\Lambda\) has
\[
\kappa_n(\rho^\Lambda)
=\frac{N_{\rm pol}}{(32\pi G)^n}\,
2^{n-1}(n-1)!\left[(V_0^\Lambda)^n+d^{1-n}(V_1^\Lambda)^n\right],
\tag{4.17}
\]
and
\[
\mathbb E\,e^{u\rho^\Lambda}
=\left[\left(1-\frac{2uV_0^\Lambda}{32\pi G}\right)^{-1/2}
\left(1-\frac{2uV_1^\Lambda}{32\pi G\,d}\right)^{-d/2}\right]^{N_{\rm pol}},
\tag{4.18}
\]
which is (4.7) with \(\Lambda=\infty\) once the limit is justified. This proves the finite-\(\Lambda\) versions of (4.3)--(4.7).

**(b) Finiteness equivalence and threshold.** Since \(P_{\dot h}\ge0\) and \(P_h\ge0\) (they are variances), \(V_0,V_1\ge0\) and are monotone increasing in \(\Lambda\); by monotone convergence each is finite or diverges to \(+\infty\) as \(\Lambda\to\infty\). The large-\(k\) formulas (2.6) give, for the spherical measure
\[
\int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}f(k)
=c_d\int_0^\infty k^{d-1}f(k)\,dk,
\qquad
c_d=\frac{2\pi^{d/2}}{(2\pi)^d\Gamma(d/2)}=\frac{1}{2^{d-1}\pi^{d/2}\Gamma(d/2)},
\tag{4.19}
\]
the leading small-\(k\)-measure integrability condition for both \(V_0\) and \(V_1\):
\[
k^{d-1}\cdot k^{-2\beta-2H+1}=k^{d-2\beta-2H}
\in L^1(1,\infty)
\iff d-2\beta-2H<-1
\iff \beta+H>\frac{d+1}{2}.
\tag{4.20}
\]
The \(O(C_\beta(k)k^{-2H})\) remainders in (2.6) contribute integrands \(O(k^{d-1-2\beta-2H})\), integrable when \(d-1-2\beta-2H<-1\), i.e. \(\beta+H>d/2\), which is implied by (4.20); at equality they are integrable since \(d/2<(d+1)/2\). The infrared behavior \(k\downarrow0\) is finite: \(P_{\dot h}(k,t)\) has a finite limit (archived (4.9)) and \(k^2P_h(k,t)=O(k^2)\) (archived (4.10)), while \(C_\beta(k)\to A^2\mu^{-2\beta}<\infty\); since \(d\ge1\), \(\int_0^1 k^{d-1}dk<\infty\). Hence \(V_0,V_1<\infty\iff\beta+H>(d+1)/2\). By (4.2), finiteness of the mean is equivalent to \(V_0+V_1<\infty\), which for nonnegative quantities is equivalent to \(V_0,V_1<\infty\). Equations (4.3)--(4.7) then show that finiteness of the variance and of the fourth cumulant are also equivalent to \(V_0,V_1<\infty\), and the same holds for every moment because the moment generating function (4.7) is analytic in a neighborhood of \(u=0\) precisely when \(V_0,V_1<\infty\). If \(V_0\) or \(V_1\) diverges, the corresponding nonnegative term in \(\kappa_2\) and \(\kappa_4\) diverges, so the variance and fourth cumulant are infinite. This proves part 2.

**(c) Passage to \(\Lambda=\infty\).** When \(\beta+H>(d+1)/2\), \(V_0^\Lambda\uparrow V_0<\infty\) and \(V_1^\Lambda\uparrow V_1<\infty\). The Gaussian vector \((X_0^\lambda,X_1^\lambda,\dots,X_d^\lambda)\) converges in distribution (and in \(L^2\)) to the finite-variance Gaussian vector at the point, and all moments converge because all are polynomials in the covariance entries and the covariance entries converge; equivalently, the cumulant formulas (4.17) converge to (4.3), and the moment generating functions (4.18) converge on a complex neighborhood of \(0\) to (4.7). This proves parts 1, 3 and 4. Formula (4.6) is the standard relation between the fourth central moment and cumulants \(\kappa_4+3\kappa_2^2\).

**(d) Bounds.** Put \(x:=V_1/V_0\in[0,\infty]\) when \(V_0>0\). For (4.8),
\[
\frac{V_0^2+V_1^2/d}{(V_0+V_1)^2}=\frac{1+x^2/d}{(1+x)^2}.
\]
Differentiation gives
\[
\frac{d}{dx}\frac{1+x^2/d}{(1+x)^2}
=\frac{2(x/d-1)}{(1+x)^3},
\]
so the global minimum is at \(x=d\) with value \(1/(d+1)\), and the maximum is \(1\) (limits \(x\to0\) and \(x\to\infty\)). Multiplying by \(2/N_{\rm pol}\) gives (4.8). For (4.9), put \(y:=x^2/d\ge0\). Then
\[
\frac{V_0^4+V_1^4/d^3}{(V_0^2+V_1^2/d)^2}
=\frac{1+y^2/d}{(1+y)^2},
\]
whose minimum is \(1/(d+1)\) at \(y=d\) (i.e. \(x=d\), \(V_1=dV_0\)) and whose maximum is \(1\) at \(y=0\) (\(V_1=0\)); the limit \(y\to\infty\) is \(1/d\le1\). Multiplying by \(12/N_{\rm pol}\) gives (4.9). This proves part 5. (The claims about attainment are read as infimum/supremum when \(V_0,V_1>0\), since for finite \(t\), \(V_0,V_1>0\).)

**(e) Cutoff asymptotics.** At large \(k\), (2.6) gives
\[
P_{\dot h}(k,t)\sim \frac12 D_0(t)\,k^{-2\beta-2H+1},\qquad
k^2P_h(k,t)\sim \frac12 D_0(t)\,k^{-2\beta-2H+1}.
\tag{4.21}
\]
At \(\beta+H=(d+1)/2\), the exponent in the radial integral is \(k^{d-1}k^{-d}=k^{-1}\); hence
\[
V_0^\Lambda(t),V_1^\Lambda(t)
\sim \frac12 D_0(t)\,c_d\int_1^\Lambda \frac{dk}{k}
=\frac{c_d}{2}D_0(t)\log\Lambda,
\]
which is (4.10). Inserting into (4.2), (4.4) gives (4.11), (4.12), and
\[
R^\Lambda=\frac{2}{N_{\rm pol}}\frac{(V_0^\Lambda)^2+(V_1^\Lambda)^2/d}{(V_0^\Lambda+V_1^\Lambda)^2}
\longrightarrow \frac{2}{N_{\rm pol}}\frac{1+1/d}{4}
=\frac{1+1/d}{2N_{\rm pol}}.
\]
If \(\beta+H<(d+1)/2\), put \(\delta:=d+1-2\beta-2H>0\); then \(k^{d-2\beta-2H}=k^{\delta-1}\) and
\[
\int_1^\Lambda k^{\delta-1}dk=\frac{\Lambda^\delta-1}{\delta}\sim\frac{\Lambda^\delta}{\delta},
\]
giving (4.14). This completes the proof of Theorem 1. \(\square\)

#### Remark 2 (meaning of the result)
The theorem answers the open question whether the finite-mean regime has finite fluctuations: in the Gaussian response model, the finite-mean regime is exactly the regime of finite local variance, finite local fourth cumulant and, in fact, finite moments of every order. There is no additional ultraviolet fluctuation obstruction at the level of the local energy density. At criticality the mean diverges logarithmically and the local variance diverges quadratically in the logarithm, with the exact coefficients (4.11)--(4.13).

---

## 5. Closed forms at \(H=1/2\) and finite-volume averaged fluctuations

### Corollary 1 (Markov endpoint \(H=1/2\): exact constants and late-time ratio)

Let \(H=1/2\), \(d\ge1\), \(\beta>d/2\), \(c_d\) as in (4.19), and define
\[
J_{d-1,\beta}:=\int_0^\infty \frac{k^{d-1}}{(k^2+\mu^2)^\beta}\,dk
=\frac12\mu^{d-2\beta}\,
B\!\left(\frac d2,\beta-\frac d2\right),
\tag{5.1}
\]
\[
K_{d-2,\beta}(t):=\int_0^\infty \frac{k^{d-2}}{(k^2+\mu^2)^\beta}\sin(2kt)\,dk.
\tag{5.2}
\]
Then for every \(t>0\),
\[
V_0(t)=\frac{A^2\sigma^2 c_d}{2}\left[tJ_{d-1,\beta}+\frac12 K_{d-2,\beta}(t)\right],
\qquad
V_1(t)=\frac{A^2\sigma^2 c_d}{2}\left[tJ_{d-1,\beta}-\frac12 K_{d-2,\beta}(t)\right],
\tag{5.3}
\]
so that
\[
V_0(t)+V_1(t)=A^2\sigma^2t\,c_d J_{d-1,\beta}
=A^2\sigma^2t\,\frac{\Gamma(\beta-d/2)}{(4\pi)^{d/2}\Gamma(\beta)}\,\mu^{d-2\beta}.
\tag{5.4}
\]
Consequently the archived exact mean energy density (5.8) is recovered:
\[
\rho_{\rm GW}(t)=\frac{N_{\rm pol}}{32\pi G}\,A^2\sigma^2t\,c_d J_{d-1,\beta},
\tag{5.5}
\]
and the variance is
\[
\operatorname{Var}\rho(t,\mathbf x)
=\frac{N_{\rm pol}}{(32\pi G)^2}\,\frac{A^4\sigma^4 c_d^2}{2}
\left\{tJ_{d-1,\beta}+\frac12 K_{d-2,\beta}(t)\right\}^2
+\frac{N_{\rm pol}}{(32\pi G)^2}\,\frac{A^4\sigma^4 c_d^2}{2d}
\left\{tJ_{d-1,\beta}-\frac12 K_{d-2,\beta}(t)\right\}^2.
\tag{5.6}
\]
Finally, for every \(d\ge1\),
\[
\lim_{t\to\infty}R(t)
=\lim_{t\to\infty}\frac{\operatorname{Var}\rho(t,\mathbf x)}{(\mathbb E\rho(t,\mathbf x))^2}
=\frac{1+1/d}{2N_{\rm pol}}.
\tag{5.7}
\]

#### Proof

At \(H=1/2\), subtract and add the closed forms (1.6):
\[
P_{\dot h}+k^2P_h=C_\beta(k)\sigma^2t,\qquad
P_{\dot h}-k^2P_h=C_\beta(k)\sigma^2\,\frac{\sin(2kt)}{2k}.
\tag{5.8}
\]
Integrating over \(\mathbf k\) with the spherical measure (4.19) gives
\[
V_0+V_1=A^2\sigma^2t\,c_d\int_0^\infty\frac{k^{d-1}}{(k^2+\mu^2)^\beta}\,dk
=A^2\sigma^2t\,c_dJ_{d-1,\beta},
\]
where the beta integral is the standard substitution \(x=k^2/\mu^2\); finiteness requires \(\beta>d/2\), which is exactly \(\beta+H>(d+1)/2\) at \(H=1/2\). Similarly
\[
V_0-V_1=\frac{A^2\sigma^2c_d}{2}\int_0^\infty\frac{k^{d-2}}{(k^2+\mu^2)^\beta}\sin(2kt)\,dk
=\frac{A^2\sigma^2c_d}{2}K_{d-2,\beta}(t).
\]
Solving for \(V_0,V_1\) gives (5.3), and (5.4) follows from
\[
c_dJ_{d-1,\beta}
=\frac{1}{2^{d-1}\pi^{d/2}\Gamma(d/2)}\cdot\frac12\mu^{d-2\beta}
\frac{\Gamma(d/2)\Gamma(\beta-d/2)}{\Gamma(\beta)}
=\frac{\Gamma(\beta-d/2)}{(4\pi)^{d/2}\Gamma(\beta)}\mu^{d-2\beta},
\]
which is the archived (5.8) coefficient. Equation (5.6) is (4.4) substituted with (5.3). For the late-time limit, note that \(K_{d-2,\beta}(t)\) is bounded and \(K_{d-2,\beta}(t)/t\to0\) as \(t\to\infty\). Indeed, split the integral at \(k=\delta_0>0\): on \([0,\delta_0]\), \(|\sin(2kt)|\le2kt\) gives
\[
\left|\int_0^{\delta_0}k^{d-2}(k^2+\mu^2)^{-\beta}\sin(2kt)\,dk\right|
\le 2t\int_0^{\delta_0}k^{d-1}(k^2+\mu^2)^{-\beta}dk=:tA(\delta_0),
\]
with \(A(\delta_0)\to0\) as \(\delta_0\to0\); on \([\delta_0,\infty)\) the integral is bounded by \(\int_{\delta_0}^\infty k^{d-2}(k^2+\mu^2)^{-\beta}dk<\infty\) because \(\beta>d/2> (d-1)/2\). Hence
\[
\limsup_{t\to\infty}\frac{|K_{d-2,\beta}(t)|}{t}\le A(\delta_0)\xrightarrow[\delta_0\to0]{}0.
\]
Since \(V_0+V_1=A^2\sigma^2t\,c_dJ_{d-1,\beta}\) grows linearly and \(V_0-V_1=O(1)\), we have \(V_0/V_1\to1\) and (5.7) follows from (4.8). \(\square\)

### Proposition 2 (finite-volume averaged variance)

Let \(\mathcal V=L^d\) be a periodic box of volume \(\mathcal V\), let \(\mathbf k\in K_L=(2\pi/L)\mathbb Z^d\), and let \(\bar\rho_{\mathcal V}(t)\) be the spatially averaged random energy density (1.11). Let \(|\mathbf k|\le\Lambda\) be an optional sharp UV cutoff (with \(\Lambda=\infty\) allowed).

1. For every finite cutoff \(\Lambda<\infty\),
   \[
   \operatorname{Var}\bigl(\bar\rho_{\mathcal V}^\Lambda(t)\bigr)
   =\frac{2N_{\rm pol}}{(32\pi G)^2\,\mathcal V^2}
   \sum_{\substack{\mathbf k\in K_L\\|\mathbf k|\le\Lambda}}
   \left[(k^2P_h)^2+P_{\dot h}^2+2k^2P_{h\dot h}^2\right].
   \tag{5.9}
   \]
   In particular, the finite-volume second cumulant is finite for every finite \(\Lambda\), and for fixed \(\Lambda\) it vanishes as \(1/\mathcal V\) as \(L\to\infty\):
   \[
   \lim_{L\to\infty}\mathcal V\,\operatorname{Var}\bigl(\bar\rho_{\mathcal V}^\Lambda(t)\bigr)
   =\frac{2N_{\rm pol}}{(32\pi G)^2}
   \int_{|\mathbf k|\le\Lambda}\frac{d^dk}{(2\pi)^d}
   \left[(k^2P_h)^2+P_{\dot h}^2+2k^2P_{h\dot h}^2\right].
   \tag{5.10}
   \]
2. The integral on the right-hand side of (5.10) has a finite limit as \(\Lambda\to\infty\) if and only if
   \[
   \beta+H>\frac{d+2}{4}.
   \tag{5.11}
   \]
   This condition is strictly weaker than the mean condition \(\beta+H>(d+1)/2\) (their difference is \(d/4>0\)). Thus in the finite-mean regime the finite-volume averaged variance is always finite and of order \(1/\mathcal V\), with
   \[
   \lim_{L\to\infty}\mathcal V\,\operatorname{Var}\bigl(\bar\rho_{\mathcal V}(t)\bigr)
   =\frac{2N_{\rm pol}}{(32\pi G)^2}
   \int_{\mathbb R^d}\frac{d^dk}{(2\pi)^d}
   \left[(k^2P_h)^2+P_{\dot h}^2+2k^2P_{h\dot h}^2\right].
   \tag{5.12}
   \]

#### Proof

**Step 1: mode covariance in a box.** For a real field on the torus with \(\bar h_{\mathbf k,\lambda}=\bar h_{-\mathbf k,\lambda}^*\), inserting the box Fourier coefficients \(h_{\mathbf k\lambda}=\mathcal V^{-1/2}\int_{\mathcal V}d^dx\,h_\lambda e^{-i\mathbf k\cdot\mathbf x}\) into the continuum covariance (1.2)--(1.3) gives
\[
\mathbb E[h_{\mathbf k\lambda}\overline{h_{\mathbf q\mu}}]=\delta_{\mathbf k\mathbf q}\delta_{\lambda\mu}P_h(k,t),\qquad
\mathbb E[h_{\mathbf k\lambda}h_{\mathbf q\mu}]=\delta_{\mathbf k,-\mathbf q}\delta_{\lambda\mu}P_h(k,t),
\tag{5.13}
\]
and analogous relations for \(\dot h\), with \(P_{\dot h}\) and the cross covariance \(P_{h\dot h}\). Write \(z_{\mathbf k}=(h_{\mathbf k},\dot h_{\mathbf k})^T\), and define the real symmetric covariance matrix
\[
\mathcal C_k:=
\begin{pmatrix}
P_h(k,t)&P_{h\dot h}(k,t)\\
P_{h\dot h}(k,t)&P_{\dot h}(k,t)
\end{pmatrix},
\qquad
M_k:=\begin{pmatrix}k^2&0\\0&1\end{pmatrix}.
\tag{5.14}
\]
Then \(Q_{\mathbf k,\lambda}:=|\dot h_{\mathbf k\lambda}|^2+k^2|h_{\mathbf k\lambda}|^2=z_{\mathbf k\lambda}^\dagger M_kz_{\mathbf k\lambda}\). For a centered complex Gaussian vector with
\(\mathbb E[z_{\mathbf k}z_{\mathbf q}^\dagger]=\delta_{\mathbf k\mathbf q}\mathcal C_k\) and \(\mathbb E[z_{\mathbf k}z_{\mathbf q}^T]=\delta_{\mathbf k,-\mathbf q}\mathcal C_k\), Wick's theorem gives (for each pair of polarizations \(\lambda,\mu\))
\[
\operatorname{Cov}\bigl(Q_{\mathbf k,\lambda},Q_{\mathbf q,\mu}\bigr)
=\delta_{\lambda\mu}\bigl(\delta_{\mathbf k\mathbf q}+\delta_{\mathbf k,-\mathbf q}\bigr)
\operatorname{Tr}\bigl[(M_k\mathcal C_k)^2\bigr].
\tag{5.15}
\]
Indeed, the four-field expectation has two nontrivial pairings: the pairing of \(z_{\mathbf k}\) with \(\bar z_{\mathbf q}\) contributes \(\delta_{\mathbf k\mathbf q}\operatorname{Tr}[(M_k\mathcal C_k)^2]\), and the pairing of \(z_{\mathbf k}\) with \(z_{\mathbf q}\) contributes \(\delta_{\mathbf k,-\mathbf q}\operatorname{Tr}[(M_k\mathcal C_k)^2]\); the cross terms vanish because the pseudo-covariance is \(\delta_{\mathbf k,-\mathbf q}\mathcal C_k\) and \(\mathcal C_k\) is symmetric. Explicitly,
\[
\operatorname{Tr}\bigl[(M_k\mathcal C_k)^2\bigr]
=(k^2P_h)^2+P_{\dot h}^2+2k^2P_{h\dot h}^2.
\tag{5.16}
\]
Since \(\bar\rho_{\mathcal V}=(32\pi G\,\mathcal V)^{-1}\sum_{\lambda,\mathbf k}Q_{\mathbf k,\lambda}\), summing (5.15) over \(\lambda,\mathbf q\) and using independence of polarizations gives
\[
\operatorname{Var}\bigl(\bar\rho_{\mathcal V}\bigr)
=\frac{1}{(32\pi G\,\mathcal V)^2}\,2N_{\rm pol}\sum_{\mathbf k}\operatorname{Tr}\bigl[(M_k\mathcal C_k)^2\bigr],
\]
which is (5.9). With a finite cutoff \(\Lambda\), the sum is over a finite set of modes (for fixed \(L\)) and is finite.

**Step 2: thermodynamic limit.** As \(L\to\infty\),
\[
\frac1{\mathcal V}\sum_{\substack{\mathbf k\in K_L\\|\mathbf k|\le\Lambda}}F(\mathbf k)
\longrightarrow
\int_{|\mathbf k|\le\Lambda}\frac{d^dk}{(2\pi)^d}F(\mathbf k)
\tag{5.17}
\]
for every continuous integrable \(F\), and (5.9) gives (5.10).

**Step 3: UV convergence.** By (2.6) and Lemma 1(3),
\[
(k^2P_h)^2+P_{\dot h}^2
\sim \frac12 D_0(t)^2\,k^{-4\beta-4H+2},
\qquad
2k^2P_{h\dot h}^2=O\!\left(C_\beta(k)^2k^{-4H}\right)
=O\!\left(k^{-4\beta-4H}\right),
\tag{5.18}
\]
since \(P_{h\dot h}=O(C_\beta k^{-1-2H})\). The radial measure \(k^{d-1}dk\) therefore makes the leading integrand behave as
\[
k^{d-1}\cdot k^{-4\beta-4H+2}=k^{d+1-4\beta-4H},
\]
which is integrable at infinity iff \(d+1-4\beta-4H<-1\), i.e.
\[
\beta+H>\frac{d+2}{4}.
\]
The cross term behaves as \(k^{d-1-4\beta-4H}\), integrable when \(\beta+H>d/4\), which is weaker than \((d+2)/4\); hence it does not change the threshold. The infrared region is finite: at \(k\to0\), \(P_{\dot h}\) has a finite limit, \(k^2P_h=O(k^2)\), \(k^2P_{h\dot h}^2=O(k^2)\) (by (2.3)) and the measure \(k^{d-1}dk\) is integrable for \(d\ge1\). This proves (5.11). The comparison
\[
\frac{d+2}{4}<\frac{d+1}{2}
\]
is equivalent to \(d>0\), and the difference is \((d+1)/2-(d+2)/4=d/4>0\). In the finite-mean regime \(\beta+H>(d+1)/2\), both conditions hold, so the limit \(\Lambda\to\infty\) in (5.10) exists and gives (5.12). Moreover, (5.9) then shows that for fixed \(\mathcal V\) the variance is finite and, by (5.12), of order \(\mathcal V^{-1}\) as \(\mathcal V\to\infty\). \(\square\)

**Remark 3 (local versus finite-volume fluctuations).** The local variance (4.4) is controlled by the integrals \(V_0,V_1\) and has exactly the same UV threshold as the mean, \(\beta+H>(d+1)/2\). The finite-volume averaged variance (5.12) is controlled by the integrals of \((k^2P_h)^2+P_{\dot h}^2\), whose formal second-cumulant threshold \(\beta+H>(d+2)/4\) is strictly weaker. In the intermediate range \((d+2)/4<\beta+H\le(d+1)/2\), the second cumulant of the cutoff fluctuations is finite while the mean diverges; the random energy density itself is then not a finite random variable (its expectation is infinite), so this formal range does not contradict the equivalence in Theorem 1. In the physically relevant finite-mean regime, both local and averaged fluctuations are finite, and the averaged variance is suppressed by \(1/\mathcal V\).

---

## 6. Computational verification

The script `verify.py` performs deterministic symbolic and numerical checks of every new identity and threshold in this report. Its saved output is `verify_output.txt`, which ends with `ALL CHECKS PASSED`. The checks include:

- the closed forms (1.6), (2.2), and (2.3) against direct quadrature;
- the general-\(H\) one-dimensional formulas (2.1) and (4.7)--(4.8) of the archived report against direct two-dimensional quadrature and against the original double integrals;
- the high-momentum leading coefficients (2.6), the decay (2.4) of \(P_{h\dot h}\), and the threshold exponents in (4.20), (5.11) and (5.18);
- the Gaussian quadratic-form cumulants (4.1), (4.3)--(4.6), the moment generating function (4.7), the bounds (4.8)--(4.9), and the relative-variance/kurtosis identities symbolically with SymPy for \(d=1,2,3\) and \(N_{\rm pol}=1,2,3\);
- the exact finite-volume trace formula (5.15)--(5.16), including a deterministic Monte Carlo check of (5.15) for a pair of modes \(\pm\mathbf k\);
- the beta integral (5.1), the closed forms (5.3)--(5.6), and the late-time limit (5.7);
- the borderline logarithmic coefficient (4.10)--(4.13), including the equal-variance (\((\log\Lambda)^2\)) reduction, and the below-threshold power law (4.14);
- the sign/order of the two thresholds \((d+2)/4<(d+1)/2\).

---

## 7. Scope, limitations, and open points

**Established.** Within the explicitly defined Gaussian fractional-noise model of Part VIII, the local quadratic TT energy density has the exact coincidence distribution (3.3), exact cumulants (4.3), exact variance (4.4) and fourth cumulant (4.5), and exact moment generating function (4.7). The finite-mean UV regime \(\beta+H>(d+1)/2\) is exactly the regime of finite local variance, finite local fourth cumulant and finite moments of all orders; no additional fluctuation threshold appears. At criticality the exact logarithmic and \((\log\Lambda)^2\) divergence coefficients are (4.10)--(4.13). The finite-volume averaged second cumulant is given exactly by (5.9)--(5.10), its thermodynamic limit by (5.12), and its formal second-cumulant UV condition is the weaker (5.11). At \(H=1/2\), the closed forms (5.3)--(5.6) and the late-time universal relative fluctuation (5.7) hold.

**Not established / limitations.** (i) The theorem is restricted to \(H\in[1/2,1)\), where the time covariance is an ordinary function or white noise and the mode integrals are absolutely convergent; the distributional \(H<1/2\) regime requires a regularization of the noise and of the composite energy density and is not treated here. (ii) The noise is Gaussian and circular complex; non-Gaussian \(\alpha\)-stable fractional noise is outside scope. (iii) The background is flat Minkowski space with the preferred foliation of the archived model; curved FLRW or Schwarzschild backgrounds are not analyzed. (iv) We compute the moments of the quadratic TT energy density and do not analyze nonlinear backreaction or the stochastic-gravity equations beyond this controlled toy model. (v) The overall normalization of \(\rho\) is the archived convention; all dimensionless ratios such as (4.8), (4.9) and (5.7) are normalization-independent, while absolute variances depend on the convention through the explicit factor \((32\pi G)^{-2}\). (vi) The spatial two-point covariance of \(\rho(t,\mathbf x)\) at separated points is not needed here; the finite-volume formula (5.9) incorporates it through the cross term. (vii) No literature-priority claim is made.

---

## References and provenance

See `sources.md` for the separation between classical/archived inputs and the new results proved in this report.
