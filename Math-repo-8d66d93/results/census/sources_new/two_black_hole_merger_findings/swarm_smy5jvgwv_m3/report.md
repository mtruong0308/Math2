# Geroch–Hansen multipole moments of the static Israel–Khan/Bach–Weyl two-rod family

**Status key:** (P) proved or derived in this directory; (C) computed and checked by `verify.py`; (L) classical input verified against a primary source (see `sources.md`).

| Item | Location | Status |
|---|---|---|
| Axis Ernst potential, rational FHP generating function, pole/recurrence structure | §§2, `verify.py` §1 | (P)+(C) |
| Closed-form static moment-generating function and all-order recursion | §§3, `verify.py` §2–3 | (P)+(C) |
| Explicit moments, homogeneity/parity/factor theorems, special limits | §4, `verify.py` §3–4 | (P)+(C) |
| Centre-of-mass moments and exact near-merger law | §5, `verify.py` §5 | (P)+(C) |
| All-order large-gap leading asymptotics | §6, `verify.py` §6 | (P)+(C) |
| Schwarzschild, shifted-Schwarzschild, overlap and FHP/GH convention checks | §7, `verify.py` §4,7 | (P)+(L)+(C) |
| Scope and limitations | §8 | — |


**Summary of the main new results.**
* The axis Ernst–FHP function is rational, \(\xi(z)=\big(Mz+\tfrac12Dd\big)/\big(z^2-Dz-\tfrac14d(d+2M)\big)\), with an exact order-two recurrence for its FHP coefficients; these coincide with the Geroch–Hansen moments only for \(n\le3\).
* The static Geroch–Hansen generator has the closed algebraic input \(Y(u)=\big[\sqrt{1+(d+4m_1)u}+\sqrt{1-du}-\sqrt{1+du}-\sqrt{1-(d+4m_2)u}\big]/(2u)\), yielding an explicit all-order recursion and exact polynomial moments through order eight.
* For the centre-of-mass frame the quadrupole is exactly \(M_2^{\rm cm}=m_1m_2d(d+2M)/M=2m_1m_2d+O(d^2)>0\); all higher centre-of-mass moments vanish linearly with \(d\) as \(d\to0\), with exact linear coefficients displayed through \(n=8\).
* Exact structure theorems give homogeneity, rod-exchange parity, the factors \(d+2M\) (coordinate moments) and \(m_1m_2d(d+2M)/M^{n-1}\) (centre-of-mass moments), together with the all-order large-gap leading terms (6.1)–(6.2). Equal masses are reflection symmetric so odd moments vanish; unequal masses have nonzero odd moments.
* All identities are verified deterministically in `verify.py` (SymPy exact and mpmath 80-digit checks), whose output ends in `ALL CHECKS PASSED`.


## 1. Conventions, rods and definition of the moments

Use \(G=c=1\) and the static axisymmetric Weyl metric
\[
 ds^2=-e^{2U}dt^2+e^{-2U}\big[e^{2\gamma}(d\rho^2+dz^2)+\rho^2d\phi^2\big].
\]
The two rods are
\[
 I_1=[a_1,b_1]=\left[-\frac d2-2m_1,-\frac d2\right],\qquad
 I_2=[a_2,b_2]=\left[\frac d2,\frac d2+2m_2\right],
\]
with \(m_1,m_2>0\), \(d>0\). Following the archived audit, set
\[
 M:=m_1+m_2,\qquad D:=m_2-m_1,\qquad
 s:=d+2M=d+2m_1+2m_2,\qquad p:=m_1m_2=\frac{M^2-D^2}{4}.
\]
For a rod \([a,b]\) of length \(b-a=2m\), the Weyl potential is
\[
 e^{2U_{[a,b]}(\rho,z)}
 =\frac{\sqrt{\rho^2+(z-a)^2}+\sqrt{\rho^2+(z-b)^2}-(b-a)}
        {\sqrt{\rho^2+(z-a)^2}+\sqrt{\rho^2+(z-b)^2}+(b-a)}.
\]
In particular, on the upper symmetry axis \(z>b\),
\[
 e^{2U_{[a,b]}(0,z)}=\frac{z-b}{z-a}.
\]
The total potential is \(U=U_{[a_1,b_1]}+U_{[a_2,b_2]}\), so the spacetime is static, axisymmetric and asymptotically flat with ADM mass \(M\). We write the Ernst potential on the upper axis as
\[
 \mathcal E(z):=e^{2U(0,z)}=\frac{(z-b_1)(z-b_2)}{(z-a_1)(z-a_2)}.
\]

We use the standard scalar Geroch–Hansen mass moments \(M_n\) (and current moments \(J_n=0\), since the metric is static). The normalization is fixed by the scalar recursion of Fodor–Hoenselaers–Perjés and by the relation \(P_n=S_0^{(n)}/(2n-1)!!\) of Sotiriou–Apostolatos (L), and is equivalent to
\[
 M_n=\frac{1}{(2n-1)!!}\,y^{(n)}(0),\qquad
 \text{with }(-1)!!=1,\; M_0=M,
\]
where \(y(\rho)\) is the static axisymmetric generating function specified in §3. This normalization is also the one in which a displaced Schwarzschild mass \(M\) has scalar moments \(M D^n\), and in which the overlapping-rod model of Mejía–Manko–Ruiz has quadrupole \(-m_1m_2M\) (see §7).

Two translation frames are useful:
* **coordinate-origin moments** \(\widehat M_n\): the moments obtained with the conformal expansion based at the gap midpoint \(z=0\), i.e. the direct output of the generator in §3;
* **centre-of-mass moments** \(M_n^{\rm cm}\): the moments after translating the axis origin by
  \[
  z_{\rm cm}=\frac{\widehat M_1}{M}=\frac{D\,s}{2M},
  \]
  so that the mass dipole vanishes. This is the standard centre-of-mass Geroch–Hansen frame.

## 2. Axis Ernst potential, rational FHP function and its poles

On the upper axis the total Weyl potential gives, for \(z>b_2\),
\[
 \mathcal E(z)
 =\frac{(z+d/2)(z-d/2-2m_2)}{(z+d/2+2m_1)(z-d/2)}.
\]
The axis Ernst–FHP potential is
\[
 \xi(z):=\frac{1-\mathcal E(z)}{1+\mathcal E(z)}.
\]
A direct algebraic simplification, verified exactly in `verify.py` §1, gives
\[
 \boxed{\displaystyle
 \xi(z)=\frac{M z+\frac12 D d}
 {z^2-D z-\frac14 d(d+2M)} } .
\tag{2.1}
\]
Its denominator has real distinct roots
\[
 z_\pm=\frac{D\pm\Delta_z}{2},\qquad
 \Delta_z:=\sqrt{D^2+d(d+2M)}>0,
\tag{2.2}
\]
because \(D^2+d(d+2M)=(M+d)^2-4m_1m_2>0\). Expanding at infinity,
\[
 \xi(z)=\sum_{n=0}^{\infty}a_n z^{-n-1},
\tag{2.3}
\]
and (2.1) gives the exact second-order recurrence
\[
 \boxed{\displaystyle
 a_0=M,\qquad a_1=\frac{D(d+2M)}{2},\qquad
 a_{n+2}=D\,a_{n+1}+\frac{d(d+2M)}{4}\,a_n\quad(n\ge0).
 }
\tag{2.4}
\]
Equivalently, by partial fractions,
\[
 a_n=A_+\,z_+^{\,n}+A_-\,z_-^{\,n},
\qquad
 A_\pm=\pm\frac{M z_\pm+\frac12 D d}{\Delta_z}.
\tag{2.5}
\]
Thus the FHP generating function \(\xi(1/w)=\sum_{n\ge0}a_nw^{n+1}\) is rational with two simple poles at \(w=1/z_\pm\). In particular \(z_+>|z_-|\) when \(D>0\), \(|z_-|>z_+\) when \(D<0\), so the large-\(n\) exponential rate of \(|a_n|\) is exactly the larger modulus of the two poles. These are exact statements about the **FHP/axis coefficients** \(a_n\).

**Important distinction.** The coefficients \(a_n\) of \(\xi\) are the FHP moments. They agree with the Geroch–Hansen mass moments only for \(n=0,1,2,3\); beginning at \(n=4\) there are correction terms. For static vacuum the published FHP/GH conversion gives
\[
 \begin{aligned}
 M_0&=a_0,\quad M_1=a_1,\quad M_2=a_2,\quad M_3=a_3,\\
 P_4&=a_4-\frac17 a_0\big(a_0a_2-a_1^2\big),\\
 P_5&=a_5-\frac13a_0\big(a_0a_3-a_1a_2\big)
          -\frac1{21}a_1\big(a_0a_2-a_1^2\big),
 \end{aligned}
\tag{2.6}
\]
and `verify.py` §4 checks these against our independently generated \(\widehat M_4,\widehat M_5\). This distinction is essential: using the rational recurrence (2.4) alone as the Geroch–Hansen moments would be wrong from order four onwards.

A second expansion is used by the static moment-generating theorem. Near spatial infinity, writing \(R_0=\sqrt{\rho^2+z^2}\) and \(\cos\Theta=z/R_0\),
\[
 U(\rho,z)=-\sum_{n=0}^{\infty} w_n\,\frac{P_n(\cos\Theta)}{R_0^{n+1}},
\tag{2.7}
\]
where \(P_n\) are Legendre polynomials. On the upper axis \(R_0=z,\Theta=0\), and
\[
 -\frac{1}{t}U(0,1/t)=\sum_{n=0}^{\infty}w_n t^n.
\tag{2.8}
\]
For a single rod \([a,b]\), \( -t^{-1}U_{[a,b]}(0,1/t)=\frac1{2t}\ln\frac{1-at}{1-bt}\), so for two rods
\[
 \boxed{\displaystyle
 w_n=\frac{b_1^{\,n+1}-a_1^{\,n+1}+b_2^{\,n+1}-a_2^{\,n+1}}{2(n+1)},\qquad n\ge0,
 }
\tag{2.9}
\]
and \(w_0=M\). The \(w_n\) are the Weyl harmonic coefficients; they are not the same as the FHP coefficients \(a_n\) for \(n\ge2\). They are the input to the Geroch–Hansen generating function below.

## 3. Exact static generating function for the Geroch–Hansen moments

We use the following classical theorem (L: Herberthson 2004; Bäckdahl–Herberthson 2005, static axisymmetric theorem; verified against the primary arXiv source).

**Theorem 3.1 (static axisymmetric GH generating function).** *Let a static, axisymmetric, asymptotically flat vacuum spacetime be given by its Weyl potential \(U\), with harmonic coefficients \(w_n\) defined by (2.7). Define*
\[
 Y(u):=\sum_{n=0}^{\infty} w_n\,C_n\,u^n,\qquad
 C_n:=\frac{(2n)!}{2^n(n!)^2}.
\tag{3.1}
\]
*Put*
\[
 B(u):=\big(Y(u)+2uY'(u)\big)^2,\qquad
 H(u):=\int_0^u 2v\,B(v)\,dv,
\tag{3.2}
\]
\[
 K(u):=1-u\int_0^u \frac{e^{H(v)}-1}{v^2}\,dv,\qquad
 \kappa(u):=-\ln K(u),
\tag{3.3}
\]
*where the subtraction in \(K\) selects \(\kappa(0)=0,\ \kappa'(0)=0\) (the integration constant of the theorem is fixed by requiring \(\kappa'(0)=0\)). Put*
\[
 v(u):=u\,e^{\kappa(u)}.
\tag{3.4}
\]
*Since \(v(0)=0\), \(v'(0)=1\), there is a unique real-analytic inverse \(u(v)\) near \(v=0\). Define*
\[
 y(v):=e^{-\kappa(u(v))/2}Y(u(v)).
\tag{3.5}
\]
*Then \(y\) is real analytic near \(0\) and the standard scalar Geroch–Hansen mass moments are*
\[
 \boxed{\displaystyle M_n=\frac{y^{(n)}(0)}{(2n-1)!!}\qquad(n\ge0).}
\tag{3.6}
\]
*(The theorem in the literature first gives the derivatives \(y^{(n)}(0)\); the conversion to the standard scalar Hansen normalization is the factor \(1/(2n-1)!!\) of Sotiriou–Apostolatos (L).)*

**Applicability.** For our two rods \(U\) is flat-harmonic outside the rods, analytic near spatial infinity, and all \(w_n\) are given by (2.9). Hence Theorem 3.1 applies. Its proof is the scalar reduction of the tensorial Geroch–Hansen recursion; we do not reprove it here.

**Closed form of \(Y(u)\).** Using \(\sum_{n\ge0}C_n x^{n+1}/(n+1)=1-\sqrt{1-2x}\) and (2.9),
\[
 \begin{aligned}
 Y(u)
 &=\sum_{j=1}^{2}\frac{1}{2u}\Big(1-\sqrt{1-2b_j u}-1+\sqrt{1-2a_j u}\Big)\\
 &=\frac{\sqrt{1-2a_1u}+\sqrt{1-2a_2u}
        -\sqrt{1-2b_1u}-\sqrt{1-2b_2u}}{2u},
 \end{aligned}
\]
because the constant terms cancel. Substituting \(a_1=-d/2-2m_1,\ b_1=-d/2,\ a_2=d/2,\ b_2=d/2+2m_2\),
\[
 \boxed{\displaystyle
 Y(u)=\frac{
 \sqrt{1+(d+4m_1)u}+\sqrt{1-du}
 -\sqrt{1+du}-\sqrt{1-(d+4m_2)u}}{2u},
 \qquad Y(0)=M.}
\tag{3.7}
\]
The apparent \(2u\) denominator cancels at \(u=0\). The square-root series converge for
\[
 |u|<\rho_Y:=\min\!\left\{\frac1{d+4m_1},\,\frac1{d+4m_2},\,\frac1d\right\}
       =\frac1{d+4\max(m_1,m_2)}>0.
\tag{3.8}
\]
`verify.py` §2 checks that the Taylor coefficients of (3.7) equal \(w_nC_n\) through order 12.

**Explicit all-order coefficient recursion.** If one wants to generate any desired order without square roots, write
\[
 Y(u)=\sum_{n\ge0}Y_nu^n,\quad Y_n=C_nw_n,\quad
 Y(u)+2uY'(u)=\sum_{n\ge0}(2n+1)Y_nu^n.
\]
Then \(Y_n\) are polynomials in \(m_1,m_2,d\) of homogeneous degree \(n+1\), and the remaining coefficients are obtained by finite rational operations:
\[
 \begin{aligned}
 B_n&=\sum_{k=0}^n(2k+1)(2n-2k+1)Y_kY_{n-k},\\
 h_0=h_1=0,\qquad h_n&=\frac{2}{n}B_{n-2}\quad(n\ge2),\qquad H(u)=\sum h_nu^n,\\
 E_0&=1,\qquad E_n=\frac1n\sum_{k=1}^n k h_kE_{n-k}\quad(n\ge1),\qquad e^{H(u)}=\sum E_nu^n,\\
 K_0&=1,\quad K_1=0,\quad K_n=-\frac{E_n}{n-1}\quad(n\ge2),\qquad K(u)=\sum K_nu^n,\\
 \kappa'(u)&=-\frac{K'(u)}{K(u)},\qquad
 v(u)=u\,e^{\kappa(u)},\\
 &u(v)=v+\sum_{n\ge2}u_nv^n\ \text{(series reversion)},\qquad
 y(v)=e^{-\kappa(u(v))/2}Y(u(v)).
 \end{aligned}
\tag{3.9}
\]
All denominators are positive integers. Consequently every \(y_n=[v^n]y(v)\) is a rational polynomial in \(m_1,m_2,d\) with rational coefficients, and \(\widehat M_n=n!\,y_n/(2n-1)!!\) is a polynomial of homogeneous degree \(n+1\). This proves the polynomiality and homogeneity assertions used below.

## 4. Explicit coordinate-origin moments and structural theorems

Let \(\widehat M_n\) denote the moments (3.6) with the expansion origin at the gap midpoint \(z=0\) (\(\kappa'(0)=0\)). Direct evaluation of (3.9) gives the following exact polynomials. Set \(s=d+2M=2M+d\).

\[
 \begin{aligned}
 \widehat M_0&=M,\\
 \widehat M_1&=\frac{D\,s}{2},\\
 \widehat M_2&=\frac{(2D^2+Md)\,s}{4},\\
 \widehat M_3&=\frac{D\,s\,(4D^2+4Md+d^2)}{8},\\
 \widehat M_4&=\frac{s\,(56D^4+88D^2Md+28D^2d^2-4M^3d+14M^2d^2+7Md^3)}{112},\\
 \widehat M_5&=\frac{D\,s\,(336D^4+736D^2Md+256D^2d^2-64M^3d+248M^2d^2+168Md^3+21d^4)}{672},\\
 \widehat M_6&=\frac{s}{14784}\Big(7392D^6+21024D^4Md+7656D^4d^2-2656D^2M^3d\\
 &\qquad\qquad +11424D^2M^2d^2+8616D^2Md^3+1386D^2d^4
 +112M^5d-600M^4d^2\\
 &\qquad\qquad +624M^3d^3+924M^2d^4+231Md^5\Big),\\
 \widehat M_7&=\frac{D\,s}{54912}\Big(27456D^6+96768D^4Md+36240D^4d^2-15872D^2M^3d\\
 &\qquad\qquad +74912D^2M^2d^2+59424D^2Md^3+10500D^2d^4
 +1472M^5d-8192M^4d^2\\
 &\qquad\qquad +9216M^3d^3+15240M^2d^4+5148Md^5+429d^6\Big),\\
 \widehat M_8&=\frac{s}{768768}\Big(384384D^8+1624448D^6Md+620032D^6d^2-325248D^4M^3d\\
 &\qquad\qquad +1664640D^4M^2d^2+1357824D^4Md^3+251664D^4d^4
 +47488D^2M^5d\\
 &\qquad\qquad -276608D^2M^4d^2+344192D^2M^3d^3+590464D^2M^2d^4
 +222544D^2Md^5\\
 &\qquad\qquad +24024D^2d^6-1344M^7d+9952M^6d^2-20336M^5d^3
 -1288M^4d^4\\
 &\qquad\qquad +29708M^3d^5+18018M^2d^6+3003Md^7\Big).
 \end{aligned}
\tag{4.1}
\]
All eight expressions are checked identically in `verify.py` §3 against the independent series construction (3.9).

**Theorem 4.1 (structure of the coordinate-origin moments).** For every \(n\ge0\), \(\widehat M_n(m_1,m_2,d)\) is a polynomial, homogeneous of degree \(n+1\), and:
1. **(rod-exchange parity)** \(\widehat M_n(m_2,m_1,d)=(-1)^n\widehat M_n(m_1,m_2,d)\); equivalently, in \(M,D,d\), it is even in \(D\) for even \(n\) and odd in \(D\) for odd \(n\);
2. **Schwarzschild factor** for \(n\ge1\): \(\widehat M_n\) is divisible by \(s=d+2M\);
3. **touching limit** \(\widehat M_n(m_1,m_2,0)=M D^n\) for all \(n\ge0\);
4. **analytic Schwarzschild point** \(\widehat M_n(m_1,m_2,-2M)=0\) for all \(n\ge1\);
5. in particular, for equal masses \(m_1=m_2=m\) (so \(D=0\)), all odd moments vanish: \(\widehat M_{2k+1}=0\), while \(\widehat M_{2k}(d=0)=0\) for \(k\ge1\).

*Proof.* Polynomiality and homogeneity degree \(n+1\) follow from the finite rational recursion (3.9) (or directly from \(Y(u)\): under simultaneous scaling \(m_i\mapsto\lambda m_i,\ d\mapsto\lambda d\), \(Y_\lambda(u)=\lambda Y(\lambda u)\), and the definitions of \(H,K,\kappa,v,y\) then give \(y_\lambda(v)=\lambda y(\lambda v)\), hence \(\widehat M_n\mapsto\lambda^{n+1}\widehat M_n\)).

Parity follows because \(z\mapsto -z\) maps \(I_1(m_1)\cup I_2(m_2)\) to \(I_1(m_2)\cup I_2(m_1)\); the axis vector changes sign, so the rank-\(n\) axisymmetric STF moment scalar acquires \((-1)^n\).

For item 2, first observe that at \(d=-2M\) the four endpoints become
\[
 a_1=D,\quad b_1=M,\quad a_2=-M,\quad b_2=D,
\]
so \(I_1\cup I_2=[-M,M]\) is one contiguous rod of half-length \(M\), centered at \(0\). Equivalently, taking the limit in \(\mathcal E(z)\) cancels \((z-D)\) and leaves \((z-M)/(z+M)\), the Schwarzschild potential of mass \(M\). Hence all higher Geroch–Hansen moments vanish there. Since \(\widehat M_n\) is a polynomial in \(d\) and \(d=-2M\) is a root for \(n\ge1\), the linear factor \(d+2M=s\) divides it.

For item 3, at \(d=0\) the two rods join to the single rod
\[
 I_1\cup I_2=[-2m_1,2m_2]=[D-M,D+M],
\]
which is Schwarzschild of mass \(M\) centered at \(D\). A centered Schwarzschild rod has axis potential \((z-M)/(z+M)\), and the static theorem gives \(y(v)\equiv M\), hence all moments beyond \(M_0\) vanish at the center. The Geroch–Hansen translation law by \(D\) gives \(\widehat M_n=M D^n\). Equivalently, inserting the single-rod \(Y\) into (3.2)–(3.5) gives \(y(v)=M(1-2Dv)^{-1/2}\), whose derivatives divided by \((2n-1)!!\) are \(MD^n\); this is also checked directly at a rational sample in `verify.py` §7.

Item 4 is just the evaluation of the polynomial at the root \(d=-2M\) established in item 2; item 5 follows from parity (\(D=0\Rightarrow\widehat M_n=0\) for odd \(n\)) and item 3. \(\square\)

## 5. Centre-of-mass moments and the near-merger law

The mass dipole about \(z=0\) is \(\widehat M_1=D s/2\), so the centre-of-mass coordinate is
\[
 z_{\rm cm}:=\frac{\widehat M_1}{M}
 =\frac{D(d+2M)}{2M}
 =\frac{m_1c_1+m_2c_2}{M},\qquad
 c_1=-\frac d2-m_1,\quad c_2=\frac d2+m_2,
\tag{5.1}
\]
where \(c_i\) are the rod centers. Thus \(z_{\rm cm}\) is exactly the mass-weighted rod-center position. Under a translation \(z'=z-a\) of the Weyl axis, the axisymmetric Geroch–Hansen scalar moments transform by the standard binomial law (Beig 1981, as cited in Bäckdahl–Herberthson (L); the formula is also verified directly by applying the generating construction to shifted rods in `verify.py` §7):
\[
 M^{(a)}_n=\sum_{k=0}^n\binom nk(-a)^{n-k}M_k.
\tag{5.2}
\]
We define the centre-of-mass moments
\[
 \boxed{\displaystyle
 M_n^{\rm cm}:=\sum_{k=0}^n\binom nk(-z_{\rm cm})^{n-k}\widehat M_k
 =\sum_{k=0}^n\binom nk\left(-\frac{D s}{2M}\right)^{n-k}\widehat M_k.}
\tag{5.3}
\]
Then \(M_0^{\rm cm}=M\) and \(M_1^{\rm cm}=0\). The first few exact centre-of-mass moments are
\[
 \begin{aligned}
 M_0^{\rm cm}&=M,\qquad M_1^{\rm cm}=0,\\
 M_2^{\rm cm}&=-\frac{d(D-M)(D+M)(2M+d)}{4M}
 =\frac{p\,d\,s}{M},\\
 M_3^{\rm cm}&=\frac{D\,d(D-M)(D+M)(M+d)(2M+d)}{4M^2},\\
 M_4^{\rm cm}&=-\frac{d(D-M)(D+M)(2M+d)}{112M^3}
 \Big(28D^2M^2+42D^2Md+21D^2d^2-4M^4+14M^3d+7M^2d^2\Big),\\
 M_5^{\rm cm}&=\frac{D\,d(D-M)(D+M)(M+d)(2M+d)}{24M^4}\\
 &\qquad\times\Big(6D^2M^2+6D^2Md+3D^2d^2-2M^4+6M^3d+3M^2d^2\Big).
 \end{aligned}
\tag{5.4}
\]
In particular the exact quadrupole is especially simple:
\[
 \boxed{\displaystyle M_2^{\rm cm}=\frac{m_1m_2}{M}\,d\,(d+2M)
 =2m_1m_2\,d+\frac{m_1m_2}{M}d^2>0\qquad(d>0).}
\tag{5.5}
\]

**Theorem 5.1 (structure of the centre-of-mass moments).** For every \(n\ge2\):
1. \(M_n^{\rm cm}\) is homogeneous of degree \(n+1\) in \((m_1,m_2,d)\), odd/even in \(D\) according to parity \((-1)^n\);
2. \(M_n^{\rm cm}=P_n(m_1,m_2,d)/M^{n-1}\), where \(P_n\) is a polynomial of homogeneous degree \(2n\);
3. \(P_n\) is divisible by
   \[
   m_1m_2\,d\,(d+2M).
   \tag{5.6}
   \]
   In particular all \(M_n^{\rm cm}\) vanish at \(d=0\) (Schwarzschild) and at \(d=-2M\) (analytic Schwarzschild fibre), and they vanish when either \(m_1=0\) or \(m_2=0\);
4. for equal masses \(D=0\), all odd centre-of-mass moments vanish identically.

*Proof.* Item 1 follows from (5.3), the homogeneity/parity of \(\widehat M_k\), and the fact that \(z_{\rm cm}\) is homogeneous of degree 1 and odd under \(D\mapsto -D\). The denominator \(M^{n-1}\) comes from the largest power of \(M\) in \(z_{\rm cm}^{n-k}\) after the \(k=0\) term \(\widehat M_0=M\) cancels one factor of \(M\); thus \(M^{n-1}M_n^{\rm cm}\) is polynomial.

For item 3, each factor can be checked on the polynomial numerator \(P_n=M^{n-1}M_n^{\rm cm}\):
* at \(d=0\), the physical spacetime is Schwarzschild centered at \(D\), so after translation to the centre of mass all higher moments vanish;
* at \(d=-2M\), \(\widehat M_k=0\) for \(k\ge1\) and \(z_{\rm cm}=D s/(2M)=0\), so \(M_n^{\rm cm}=0\);
* at \(m_1=0\) (\(D=M\)), the first rod has zero length and the second rod is a single Schwarzschild rod of mass \(M\) centered at \(c_2\); its coordinate moments are \(M c_2^n\), and translation by \(z_{\rm cm}=c_2\) sets them all to zero. The case \(m_2=0\) (\(D=-M\)) is symmetric.
Since \(m_1,m_2,d,s\) are pairwise non-associate linear forms in the polynomial ring \(\mathbb{Q}[m_1,m_2,d]\), their product divides \(P_n\). Item 4 is the parity statement at \(D=0\). \(\square\)

**Exact near-merger expansion (d→0).** From (5.6), every centre-of-mass moment is \(O(d)\) as \(d\to0^+\). The exact linear coefficients, obtained from the homogeneous expansions and checked through \(n=8\) in `verify.py` §5, are
\[
 \begin{aligned}
 M_2^{\rm cm}&=\Big[-\frac{D^2-M^2}{2}\Big]d+O(d^2)=2m_1m_2\,d+O(d^2),\\
 M_3^{\rm cm}&=\Big[\frac{D(D^2-M^2)}{2}\Big]d+O(d^2)=-2D\,m_1m_2\,d+O(d^2),\\
 M_4^{\rm cm}&=\Big[-\frac{(D^2-M^2)(7D^2-M^2)}{14}\Big]d+O(d^2),\\
 M_5^{\rm cm}&=\Big[\frac{D(D^2-M^2)(3D^2-M^2)}{6}\Big]d+O(d^2),\\
 M_6^{\rm cm}&=\Big[-\frac{(D^2-M^2)(33D^4-18D^2M^2+M^4)}{66}\Big]d+O(d^2),\\
 M_7^{\rm cm}&=\Big[\frac{D(D^2-M^2)(143D^4-110D^2M^2+15M^4)}{286}\Big]d+O(d^2),\\
 M_8^{\rm cm}&=\Big[-\frac{(D^2-M^2)(143D^6-143D^4M^2+33D^2M^4-M^6)}{286}\Big]d+O(d^2).
 \end{aligned}
\tag{5.7}
\]
Recall \(D^2-M^2=-4m_1m_2\); the quadrupole is known exactly to all orders in \(d\) by (5.5): \(M_2^{\rm cm}=2p\,d+(p/M)d^2\). For equal masses \(D=0\), the even linear coefficients reduce to
\[
 M_2^{\rm cm}=\frac{M^2}{2}d+O(d^2),\quad
 M_4^{\rm cm}=-\frac{M^4}{14}d+O(d^2),\quad
 M_6^{\rm cm}=\frac{M^6}{66}d+O(d^2),\quad
 M_8^{\rm cm}=-\frac{M^8}{286}d+O(d^2).
\tag{5.8}
\]

## 6. All-order large-gap asymptotics

**Theorem 6.1 (d→∞ for every fixed order).** For every fixed integer \(n\ge0\), as \(d\to\infty\),
\[
 \boxed{\displaystyle
 \widehat M_n(m_1,m_2,d)
 =\frac{d^n}{2^n}\,\big(m_2+(-1)^n m_1\big)+O(d^{n-1}),
 }
\tag{6.1}
\]
with the coefficient of \(d^n\) equal to \(M/2^n\) for even \(n\) and \(D/2^n\) for odd \(n\). For the centre-of-mass moments and \(n\ge2\),
\[
 \boxed{\displaystyle
 M_n^{\rm cm}(m_1,m_2,d)
 =\frac{d^n}{M^n}\big(m_2m_1^n+m_1(-m_2)^n\big)+O(d^{n-1}).
 }
\tag{6.2}
\]
(For \(n=0\), \(M_0^{\rm cm}=M\); for \(n=1\), \(M_1^{\rm cm}=0\).)

*Proof.* Set \(\varepsilon=1/d>0\), \(u=\varepsilon x\), and
\[
 Y_\varepsilon(x):=Y(\varepsilon x;d=1/\varepsilon).
\]
From (3.7),
\[
 Y_\varepsilon(x)=\frac{
 \sqrt{1+x+4m_1\varepsilon x}+\sqrt{1-x}
 -\sqrt{1+x}-\sqrt{1-x-4m_2\varepsilon x}}{2\varepsilon x}.
\]
Expanding the two square roots that depend on \(\varepsilon\) gives, uniformly for \(|x|\) in a small complex disk,
\[
 Y_\varepsilon(x)=Y_\infty(x)+O(\varepsilon),\qquad
 Y_\infty(x):=\frac{m_1}{\sqrt{1+x}}+\frac{m_2}{\sqrt{1-x}}.
\tag{6.3}
\]
Moreover \(B_\varepsilon(x):=(Y_\varepsilon+2xY_\varepsilon')^2=O(1)\). With \(u=\varepsilon x\),
\[
 H(\varepsilon x)=\int_0^{\varepsilon x}2vB(v)\,dv
 =2\varepsilon^2\int_0^x yB_\varepsilon(y)\,dy=O(\varepsilon^2),
\]
hence \(e^{H}-1=O(\varepsilon^2)\), and
\[
 1-K(\varepsilon x)=u\int_0^u\frac{e^{H(v)}-1}{v^2}\,dv
 =\varepsilon x\int_0^x\frac{O(\varepsilon^2)}{y^2}\varepsilon\,dy=O(\varepsilon^2).
\]
Thus \(\kappa=O(\varepsilon^2)\), \(v(u)=u(1+O(\varepsilon^2))\), and for \(v=\varepsilon X\) the inverse satisfies \(u=\varepsilon X+O(\varepsilon^3)\). Therefore the scaled generating function
\[
 \widehat y_\varepsilon(X):=y(\varepsilon X;1/\varepsilon)
 =e^{-\kappa/2}Y(u(v))
 =Y_\infty(X)+O(\varepsilon)
\tag{6.4}
\]
uniformly near \(X=0\). Differentiating at \(X=0\),
\[
 y^{(n)}(0;d)=d^n\,\widehat y_{1/d}^{(n)}(0)
 =d^n\left[Y_\infty^{(n)}(0)+O(d^{-1})\right].
\]
Now
\[
 Y_\infty^{(n)}(0)=\left(\frac12\right)_n\big[m_1(-1)^n+m_2\big],
\]
and \(((1/2)_n)/(2n-1)!!=2^{-n}\), yielding (6.1).

For (6.2), insert (6.1) and \(z_{\rm cm}=D d/(2M)+O(1)\) into (5.3). The coefficient of \(d^n\) is the binomial sum
\[
 \sum_{k=0}^n\binom nk\left(-\frac{D}{2M}\right)^{n-k}
 \frac{m_2+(-1)^km_1}{2^k}
 =\frac{m_2m_1^n+m_1(-m_2)^n}{M^n},
\tag{6.5}
\]
using \(m_1=(M-D)/2,\ m_2=(M+D)/2\); this polynomial identity is checked symbolically for \(n\le10\) in `verify.py` §6. Hence (6.2). \(\square\)

## 7. Checks, special solutions, and comparison with Schwarzschild/Kerr

**Schwarzschild.** For \(m_1=m_2=m,\ d=0\) (one centered rod of half-length \(M=2m\)), (4.1) gives \(\widehat M_0=2m\), \(\widehat M_n=0\) for \(n\ge1\); this is the usual Schwarzschild no-hair statement. For arbitrary \(m_1,m_2\) at \(d=0\) the coordinate moments are \(MD^n\) and the centre-of-mass moments vanish for all \(n\ge1\); the non-zero \(D^n\) terms are just the translated-expansion artefacts of the gap-midpoint origin, removed by (5.3).

**Overlap check against the literature.** For two rods with coincident centers, \(I_1=[-m_1,m_1],\ I_2=[-m_2,m_2]\) (the zero-separation Bach–Weyl configuration discussed by Mejía–Manko–Ruiz, L), our construction (with the same static theorem before specializing to the positive-gap family) gives
\[
 M_0=m_1+m_2,\quad M_1=0,\quad M_2=-m_1m_2(m_1+m_2),
\]
in exact agreement with their published \(Q=-m_1m_2(m_1+m_2)\). This fixes the sign and normalization of our \(M_2\) convention; see `verify.py` §7.

**Equal masses.** For \(m_1=m_2=m\), \(D=0\). Then \(\widehat M_{2k+1}=0\) and \(M_{2k+1}^{\rm cm}=0\) identically for all \(k\ge0\): the spacetime is reflection-symmetric about the gap plane \(z=0\) in the coordinate frame (and \(z_{\rm cm}=0\)), so all odd mass moments vanish. For unequal masses \(D\ne0\), odd moments are present already at the dipole in the gap-midpoint frame, and at the octupole \(M_3^{\rm cm}\ne0\) in the centre-of-mass frame. Thus equatorial parity vanishing is an equal-mass property, not a property of the unequal-mass two-rod family.

**Comparison with Kerr expectations.** A Kerr black hole has complex moments \(P_n=M(ia)^n\), hence non-zero current/spin moments \(J_1=Ma,\ J_3=Ma^3,\ldots\) and negative mass quadrupole \(M_2=-Ma^2\). Our two-rod spacetimes are static: the twist current potential vanishes identically, all \(J_n=0\), and the centre-of-mass quadrupole (5.5) is strictly positive for every \(d>0\). Therefore no member of this family has a Kerr-like multipole pattern (except the Schwarzschild point \(d=0,m_1=m_2\), where both spin and higher moments vanish). The positive quadrupole is the expected prolate character of two masses separated along the symmetry axis.

## 8. Verification, reproducibility, and limitations

**Verification.** `verify.py` is deterministic, uses only SymPy exact algebra and mpmath at 80 decimal digits, and has no network dependence. Its saved output `verify_output.txt` ends with `ALL CHECKS PASSED`. It checks:
1. the rational identity (2.1), the recurrence (2.4) through order 12, the Weyl coefficient formula (2.9), and the pole locations (2.2);
2. the square-root coefficient identity (3.7) through order 12;
3. the independent series construction (3.9) against all displayed coordinate moments (4.1) through order 8, the centre-of-mass formulas (5.4), homogeneity, parity, divisibility by \(d+2M\), and the \(d=0,\ d=-2M,\ m_i=0\) reductions;
4. agreement of \(M_0,\ldots,M_3\) with the FHP coefficients \(a_n\), and the published FHP corrections for \(M_4,M_5\);
5. all near-merger linear coefficients (5.7);
6. the scaled limit (6.3), the large-\(d\) coefficients (6.1) through order 8, the CM leading coefficients (6.2), and the binomial identity (6.5) through \(n=10\);
7. Schwarzschild zeros, shifted-Schwarzschild moments \(MD^n\), the overlapping-rod quadrupole \(-m_1m_2M\), and the direct translation check (5.2) against shifted rods;
8. high-precision mpmath independence checks at 80 digits for three rational samples.

**Scope and limitations / not claimed.**
* This is a static, axisymmetric, vacuum Weyl-family calculation. It does not describe a radiative binary merger or any dynamical spacetime, and no numerical relativity is used or claimed.
* All current/spin moments vanish; statements about “spin” are only the statement \(J_n=0\).
* Geroch–Hansen moments depend on the chosen translation/conformal origin in general; we have given both the gap-midpoint moments and the centre-of-mass moments explicitly. The translation law (5.2) is classical; we verified it directly against a shifted-rod construction at rational samples and used it to define \(M_n^{\rm cm}\) explicitly.
* The coordinate moments are displayed explicitly for \(n\le8\), and the centre-of-mass moments for \(n\le5\); arbitrary orders are determined by the exact recursion (3.9) and structural theorem 4.1/5.1. We do not assert a simple closed-form expression for the coefficient of every monomial of \(M_n\) at arbitrary \(n\), beyond the generating-function/recursion description and the all-order leading asymptotics (6.1)–(6.2).
* The exact pole/singularity structure is established for the rational FHP function \(\xi\) and the Weyl \(Y\)-series radius (3.8); the global complex singularity structure of the nonlinear \(y(v)\) function is not classified here.
* The value \(d=-2M\) is an unphysical analytic-continuation point used only as a polynomial identity; it is not a second physical two-black-hole regime (at that point the rods merely join into one Schwarzschild rod).
* Literature statements are limited to the sources in `sources.md`; no priority claim is made for any formula.
