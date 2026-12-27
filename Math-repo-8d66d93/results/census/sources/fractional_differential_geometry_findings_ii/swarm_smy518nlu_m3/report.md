# Second-order nonabelian Picard defect for Caputo fractional parallel transport

**Member:** `m3` — **swarm:** `smy518nlu` — **direction:** `d6` (target D2, Part II).  
**Status:** complete, self-contained theorem with proof, exact constants, explicit matrix counterexample, and deterministic numerical corroboration in `verify.py` / `verify_output.txt`. No literature priority is claimed. This is a follow-up to the archived Part II (swarm `smy3n6sgg`, member `m7`), whose first-order result is Proposition 3.6 there.

---

## 0. Scope and result in one paragraph

The archived volume computes the first-order noncommuting term in the Caputo fractional transport along a two-step path. It leaves open the higher-order nonabelian (Magnus/Picard) terms. Here we compute exactly the second-order term in the same two-step model and obtain a closed formula for the second-order defect between the direct transport and the re-anchored concatenated transport. The coefficient of the defect is a strictly negative explicit function \(A(\alpha)\) of the order \(\alpha\in(0,1)\), and the defect is the ordered matrix word \((X+Y)X\). At \(\alpha=\tfrac12\) all constants are elementary (\(A(\tfrac12)=-1/\pi\)). For \(X=E_{12}\), \(Y=E_{21}\), the first- and second-order defects lie in the linearly independent matrix entries \(E_{12}\) and \(E_{22}\), so the discrepancy has a genuinely non-vanishing second-order part for every \(0<\alpha<1\) and every \(\kappa>0\).

---

## 1. Setup and archived inputs

Let \(\alpha\in(0,1)\), \(\kappa>0\), \(d\ge 1\), \(\mathbb K=\mathbb R\) or \(\mathbb C\), and \(X,Y\in\mathrm{Mat}_d(\mathbb K)\). For \(\lambda\in\mathbb R\), define the piecewise-constant connection coefficient on \([0,1]\) by
\[
A_\lambda(t)=
\begin{cases}
\lambda X, & 0\le t\le \tfrac12,\\[2pt]
\lambda Y, & \tfrac12<t\le 1.
\end{cases}
\tag{1.1}
\]
Let \(U_\lambda(t)\) be the solution of the Caputo transport problem (archived Definition 1.1; equivalently the Volterra equation)
\[
U_\lambda(t)=I-\frac{\kappa}{\Gamma(\alpha)}\int_0^t (t-s)^{\alpha-1}A_\lambda(s)U_\lambda(s)\,ds,
\qquad U_\lambda(0)=I.
\tag{1.2}
\]
By archived Proposition 1.2 (Volterra well-posedness and Picard series), this solution exists uniquely, is entire in the scalar parameter \(\lambda\), and has the convergent Picard expansion
\[
U_\lambda(t)=I+\sum_{n=1}^{\infty}(-\kappa)^n
 \int_{0\le s_n\le\cdots\le s_1\le t}
 \prod_{j=1}^{n}\frac{(s_{j-1}-s_j)^{\alpha-1}}{\Gamma(\alpha)}
 A_\lambda(s_1)\cdots A_\lambda(s_n)\,ds_n\cdots ds_1,
\tag{1.3}
\]
where \(s_0=t\). For constant coefficient \(A_0\), archived formula (1.9) gives
\[
E_\alpha(-\kappa t^\alpha A_0),\qquad
E_\alpha(z)=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+1)}.
\tag{1.4}
\]
The re-anchored concatenation of the two half-interval transports is (archived Proposition 3.6)
\[
U_{\lambda,\mathrm{concat}}
 =E_\alpha\!\left(-\kappa\lambda\,2^{-\alpha}Y\right)
  E_\alpha\!\left(-\kappa\lambda\,2^{-\alpha}X\right).
\tag{1.5}
\]
We use the notation \(\|M\|\) for any fixed matrix norm on \(\mathrm{Mat}_d(\mathbb K)\); all statements below are independent of the choice of norm.

---

## 2. Main theorem

**Theorem 2.1 (second-order nonabelian Picard defect).** Let \(0<\alpha<1\), \(\kappa>0\), and \(X,Y\in\mathrm{Mat}_d(\mathbb K)\). With \(U_\lambda(1)\) the direct Caputo transport for (1.1) and \(U_{\lambda,\mathrm{concat}}\) the re-anchored concatenation (1.5), as \(\lambda\to0\),
\[
\boxed{\;
U_\lambda(1)-U_{\lambda,\mathrm{concat}}
 =-\frac{\kappa\lambda}{\Gamma(\alpha+1)}
   \bigl(1-2^{\,1-\alpha}\bigr)X
  +\kappa^{2}\lambda^{2}A(\alpha)\,(X+Y)X
  +O(\lambda^{3}),
\;}
\tag{2.1}
\]
where
\[
\boxed{\;
A(\alpha)
 =\frac{1-2^{\,1-2\alpha}}{4\alpha\,\Gamma(2\alpha)}
  -\frac{2^{-2\alpha}}{2\alpha^{2}\,\Gamma(\alpha)^{2}}
 =\frac{1}{4\alpha\,\Gamma(2\alpha)}
  -\frac{2^{-2\alpha}}{2\alpha^{2}\Gamma(\alpha)^{2}}
  -\frac{2^{-2\alpha}}{2\alpha\,\Gamma(2\alpha)} .
\;}
\tag{2.2}
\]
Moreover, \(A(\alpha)<0\) for every \(0<\alpha<1\), and \(A(1)=0\) in the limiting classical case.  
At \(\alpha=\tfrac12\),
\[
A\!\left(\tfrac12\right)=-\frac{1}{\pi}.
\tag{2.3}
\]

**Corollary 2.2 (exact half-order defect).** For \(\alpha=\tfrac12\), every \(X,Y\in\mathrm{Mat}_d(\mathbb K)\), and every \(\kappa>0\),
\[
U_\lambda(1)-U_{\lambda,\mathrm{concat}}
 =\frac{2\kappa(\sqrt2-1)}{\sqrt\pi}\,\lambda\,X
  -\frac{\kappa^{2}}{\pi}\,\lambda^{2}\,(X+Y)X
  +O(\lambda^{3}).
\tag{2.4}
\]
In particular, for \(d=2\),
\[
X=E_{12}=\begin{pmatrix}0&1\\0&0\end{pmatrix},
\qquad
Y=E_{21}=\begin{pmatrix}0&0\\1&0\end{pmatrix},
\tag{2.5}
\]
one has \(X^2=0\) and \(YX=E_{22}\), hence
\[
U_\lambda(1)-U_{\lambda,\mathrm{concat}}
 =\frac{2\kappa(\sqrt2-1)}{\sqrt\pi}\,\lambda\,E_{12}
  -\frac{\kappa^{2}}{\pi}\,\lambda^{2}\,E_{22}
  +O(\lambda^{3}),
\tag{2.6}
\]
whose two leading coefficients are both nonzero and occupy linearly independent matrix entries.

Since \(1-2^{1-\alpha}\neq0\) and \(A(\alpha)\neq0\) for every \(0<\alpha<1\), (2.1) shows that the direct and concatenated fractional transports differ at second order for every order in the fractional range and every positive scale. This extends the first-order statement of archived Proposition 3.6 to the next nonabelian Picard level.

---

## 3. Proof

### 3.1. Two integral lemmas

Throughout, \(\alpha\in(0,1)\). Define
\[
c_{XX}:=\frac{1}{\Gamma(\alpha)^{2}}
 \int_{0}^{1/2}(1-s_{1})^{\alpha-1}
 \int_{0}^{s_{1}}(s_{1}-s_{2})^{\alpha-1}\,ds_{2}\,ds_{1},
\tag{3.1}
\]
\[
c_{YY}:=\frac{1}{\Gamma(\alpha)^{2}}
 \int_{1/2}^{1}(1-s_{1})^{\alpha-1}
 \int_{1/2}^{s_{1}}(s_{1}-s_{2})^{\alpha-1}\,ds_{2}\,ds_{1},
\tag{3.2}
\]
\[
c_{YX}:=\frac{1}{\Gamma(\alpha)^{2}}
 \int_{1/2}^{1}(1-s_{1})^{\alpha-1}
 \int_{0}^{1/2}(s_{1}-s_{2})^{\alpha-1}\,ds_{2}\,ds_{1}.
\tag{3.3}
\]
Set
\[
b:=\frac{2^{-2\alpha}}{\Gamma(2\alpha+1)},
\qquad
b_c:=\frac{2^{-2\alpha}}{\Gamma(\alpha+1)^{2}}.
\tag{3.4}
\]

**Lemma 3.1 (elementary evaluations).** For every \(0<\alpha<1\),
\[
c_{YY}=b,
\tag{3.5}
\]
\[
c_{YX}=c_{XX}+b_c-b,
\tag{3.6}
\]
and
\[
A(\alpha):=c_{XX}-b
 =\frac{1}{4\alpha\,\Gamma(2\alpha)}
  -\frac{2^{-2\alpha}}{2\alpha^{2}\Gamma(\alpha)^{2}}
  -\frac{2^{-2\alpha}}{2\alpha\,\Gamma(2\alpha)}
 <0.
\tag{3.7}
\]

*Proof.*

**Evaluation of \(c_{YY}\).** Since \(\alpha>0\),
\[
\int_{1/2}^{s_1}(s_1-s_2)^{\alpha-1}\,ds_2=\frac{(s_1-\tfrac12)^\alpha}{\alpha}.
\]
Thus, with \(u=s_1-\tfrac12\) and then \(v=2u\),
\[
c_{YY}
 =\frac{1}{\alpha\Gamma(\alpha)^{2}}
  \int_{0}^{1/2}(\tfrac12-u)^{\alpha-1}u^\alpha\,du
 =\frac{2^{-2\alpha}}{\alpha\Gamma(\alpha)^{2}}
  \int_{0}^{1}(1-v)^{\alpha-1}v^\alpha\,dv.
\]
The beta integral equals
\[
B(\alpha+1,\alpha)
 =\frac{\Gamma(\alpha+1)\Gamma(\alpha)}{\Gamma(2\alpha+1)}
 =\frac{\alpha\Gamma(\alpha)^{2}}{\Gamma(2\alpha+1)},
\]
using \(\Gamma(\alpha+1)=\alpha\Gamma(\alpha)\). Hence \(c_{YY}=2^{-2\alpha}/\Gamma(2\alpha+1)=b\), proving (3.5).

**The identity (3.6).** Put
\[
J:=\int_{1/2}^{1}(1-s)^{\alpha-1}s^\alpha\,ds,
\quad
K:=\int_{0}^{1/2}s^\alpha(1-s)^{\alpha-1}\,ds,
\quad
L:=\int_{1/2}^{1}(1-s)^{\alpha-1}(s-\tfrac12)^\alpha\,ds.
\]
Then
\[
c_{XX}=\frac{K}{\alpha\Gamma(\alpha)^{2}},\qquad
c_{YX}=\frac{J-L}{\alpha\Gamma(\alpha)^{2}},\qquad
L=\alpha\Gamma(\alpha)^{2}\,b,
\tag{3.8}
\]
where the last equality is the calculation of \(c_{YY}\) above. In \(J\) substitute \(t=1-s\):
\[
J=\int_{0}^{1/2}t^{\alpha-1}(1-t)^\alpha\,dt.
\]
Consequently
\[
J+K=\int_{0}^{1/2}t^{\alpha-1}(1-t)^{\alpha-1}\bigl((1-t)+t\bigr)\,dt
 =\int_{0}^{1/2}t^{\alpha-1}(1-t)^{\alpha-1}\,dt
 =\frac12 B(\alpha,\alpha)
 =\frac{\Gamma(\alpha)^{2}}{2\Gamma(2\alpha)}.
\tag{3.9}
\]
Also,
\[
J-K=\int_{0}^{1/2}(1-2t)t^{\alpha-1}(1-t)^{\alpha-1}\,dt
 =\frac{1}{\alpha}\Bigl[t^\alpha(1-t)^\alpha\Bigr]_{0}^{1/2}
 =\frac{2^{-2\alpha}}{\alpha},
\tag{3.10}
\]
because \(\frac{d}{dt}\bigl(t^\alpha(1-t)^\alpha\bigr)=\alpha(1-2t)t^{\alpha-1}(1-t)^{\alpha-1}\) and \(\alpha>0\) makes the lower endpoint vanish. From (3.9)–(3.10),
\[
K=\frac{\Gamma(\alpha)^{2}}{4\Gamma(2\alpha)}-\frac{2^{-2\alpha}}{2\alpha}.
\]
Using \(\Gamma(2\alpha+1)=2\alpha\Gamma(2\alpha)\), we also get
\[
L=\alpha\Gamma(\alpha)^{2}b
 =2^{-2\alpha}\frac{\alpha\Gamma(\alpha)^{2}}{2\alpha\Gamma(2\alpha)}
 =\frac{2^{-2\alpha}\Gamma(\alpha)^{2}}{2\Gamma(2\alpha)}.
\]
Therefore
\[
c_{YX}-c_{XX}
 =\frac{J-K-L}{\alpha\Gamma(\alpha)^{2}}
 =\frac{2^{-2\alpha}}{\alpha^{2}\Gamma(\alpha)^{2}}
  -\frac{2^{-2\alpha}}{2\alpha\Gamma(2\alpha)}.
\]
Since \(b_c=2^{-2\alpha}/(\alpha^{2}\Gamma(\alpha)^{2})\) and \(b=2^{-2\alpha}/(2\alpha\Gamma(2\alpha))=2^{-2\alpha}/\Gamma(2\alpha+1)\), this is exactly \(b_c-b\), proving (3.6).

**Formula and sign of \(A(\alpha)\).** From \(c_{XX}=K/(\alpha\Gamma(\alpha)^{2})\),
\[
c_{XX}-b
 =\frac{1}{4\alpha\Gamma(2\alpha)}
  -\frac{2^{-2\alpha}}{2\alpha^{2}\Gamma(\alpha)^{2}}
  -\frac{2^{-2\alpha}}{2\alpha\Gamma(2\alpha)},
\]
which is the second expression in (2.2). Combining the first and third terms gives the first expression. For the sign, observe that for \(0<s<\tfrac12\),
\[
1-s>\tfrac12-s>0
\quad\Longrightarrow\quad
(1-s)^{\alpha-1}<(\tfrac12-s)^{\alpha-1}
\]
because \(\alpha-1<0\). Multiplying by \(s^\alpha>0\) and integrating over \((0,\tfrac12)\) yields, after the substitution \(v=2s\),
\[
c_{XX}
 <\frac{1}{\alpha\Gamma(\alpha)^{2}}
   \int_{0}^{1/2}(\tfrac12-s)^{\alpha-1}s^\alpha\,ds
 =\frac{2^{-2\alpha}}{\alpha\Gamma(\alpha)^{2}}
   \int_{0}^{1}(1-v)^{\alpha-1}v^\alpha\,dv
 =b.
\]
The inequality is strict on a set of positive measure, so \(A(\alpha)=c_{XX}-b<0\). \(\square\)

### 3.2. Second-order expansion of the direct transport

By (1.3),
\[
U_\lambda(1)=I+\lambda\,U^{(1)}+\lambda^{2}U^{(2)}+O(\lambda^{3}),
\tag{3.11}
\]
where the first and second Picard coefficients are
\[
U^{(1)}=-\frac{\kappa}{\Gamma(\alpha)}
 \int_{0}^{1}(1-s)^{\alpha-1}A_1(s)\,ds,
\qquad
U^{(2)}=\frac{\kappa^{2}}{\Gamma(\alpha)^{2}}
 \int_{0\leq s_2\leq s_1\leq 1}
 (1-s_1)^{\alpha-1}(s_1-s_2)^{\alpha-1}
 A_1(s_1)A_1(s_2)\,ds_2\,ds_1,
\tag{3.12}
\]
with \(A_\lambda=\lambda A_1\). The bound of archived Proposition 1.2 gives the remainder uniformly in \(\|O(\lambda^{3})\|\le C|\lambda|^{3}\) for \(|\lambda|\) small, with \(C\) depending on \(\alpha,\kappa,d,\|X\|,\|Y\|\).

For \(U^{(1)}\), splitting at \(\tfrac12\) gives
\[
U^{(1)}
 =-\frac{\kappa}{\Gamma(\alpha+1)}
 \left[\bigl(1-2^{-\alpha}\bigr)X+2^{-\alpha}Y\right].
\tag{3.13}
\]
Indeed \(\int_0^{1/2}(1-s)^{\alpha-1}ds=(1-2^{-\alpha})/\alpha\) and \(\int_{1/2}^{1}(1-s)^{\alpha-1}ds=2^{-\alpha}/\alpha\), and \(\Gamma(\alpha+1)=\alpha\Gamma(\alpha)\).

For \(U^{(2)}\), the region \(0\le s_2\le s_1\le 1\) splits into the three regions \(0\le s_2\le s_1\le\tfrac12\) (product \(X^2\)), \(\tfrac12\le s_2\le s_1\le 1\) (product \(Y^2\)), and \(0\le s_2\le\tfrac12\le s_1\le 1\) (product \(YX\)). Therefore, using (3.1)–(3.3),
\[
U^{(2)}=\kappa^{2}\bigl(c_{XX}X^2+c_{YY}Y^2+c_{YX}YX\bigr)
 =\kappa^{2}\bigl(c_{XX}X^2+bY^2+c_{YX}YX\bigr)
\tag{3.14}
\]
by (3.5). (The value of \(A_1\) at the single point \(s=\tfrac12\) does not affect the integral.)

### 3.3. Second-order expansion of the concatenation

Let \(z:=-\kappa\lambda\,2^{-\alpha}\). From (1.4),
\[
E_\alpha(zY)=I+\frac{z}{\Gamma(\alpha+1)}Y+\frac{z^{2}}{\Gamma(2\alpha+1)}Y^{2}+O(|z|^{3}),
\]
and similarly for \(X\). Multiplying,
\[
U_{\lambda,\mathrm{concat}}
 =I+\frac{z}{\Gamma(\alpha+1)}(X+Y)
  +z^{2}\left[
   \frac{X^{2}+Y^{2}}{\Gamma(2\alpha+1)}
   +\frac{YX}{\Gamma(\alpha+1)^{2}}
  \right]+O(|z|^{3}).
\tag{3.15}
\]
Because \(z=-\kappa\lambda2^{-\alpha}\) and \(z^{2}=\kappa^{2}\lambda^{2}2^{-2\alpha}\),
\[
U_{\lambda,\mathrm{concat}}
 =I-\frac{\kappa\lambda\,2^{-\alpha}}{\Gamma(\alpha+1)}(X+Y)
  +\kappa^{2}\lambda^{2}\bigl[b(X^{2}+Y^{2})+b_c\,YX\bigr]
  +O(\lambda^{3}),
\tag{3.16}
\]
where \(b,b_c\) are defined in (3.4).

### 3.4. Subtraction

Subtracting (3.16) from (3.11), using (3.13)–(3.14), gives
\[
U_\lambda(1)-U_{\lambda,\mathrm{concat}}
 =-\frac{\kappa\lambda}{\Gamma(\alpha+1)}
   \bigl(1-2^{\,1-\alpha}\bigr)X
 +\kappa^{2}\lambda^{2}
 \bigl[(c_{XX}-b)X^{2}+(c_{YX}-b_c)YX\bigr]
 +O(\lambda^{3}).
\]
By Lemma 3.1, \(c_{XX}-b=c_{YX}-b_c=A(\alpha)\). Since \(X^2+YX=(X+Y)X\), formula (2.1) follows. Lemma 3.1 also gives \(A(\alpha)<0\). The half-order value \(A(\tfrac12)=-1/\pi\) is immediate from (2.2) and \(\Gamma(1)=1,\Gamma(\tfrac12)=\sqrt{\pi}\), and Corollary 2.2 follows by using \(\Gamma(\tfrac32)=\sqrt{\pi}/2\) in the first-order coefficient. This completes the proof. \(\square\)

---

## 4. Interpretation and sharpness

1. **Order of the defect.** In the two-step model the direct and concatenated transports have the same \(Y\)-coefficient at first order, so the first-order defect points along \(X\); at second order the \(Y^2\) terms cancel identically (because \(c_{YY}=b\)), while the defect along \(X^2\) and \(YX\) is governed by the single scalar \(A(\alpha)\). For \(X=E_{12}\), \(Y=E_{21}\) one has \(X^2=0\) and \((X+Y)X=E_{22}\), so the second-order defect is a nonzero multiple of the diagonal matrix unit \(E_{22}\), independent of the first-order off-diagonal \(E_{12}\) term. In particular it cannot be removed by any rescaling of the first-order term, and the direct and concatenated transports differ at both first and second order for every \(0<\alpha<1\).
2. **Classical limit.** Formula (2.2) gives \(A(\alpha)\to0\) as \(\alpha\uparrow1\) (indeed \(A(1)=0\)), and \(1-2^{1-\alpha}\to0\); at \(\alpha=1\) both direct and concatenated transports equal the ordinary fundamental matrix \(e^{-\lambda Y/2}e^{-\lambda X/2}\) and the defect vanishes identically, as it must.
3. **Scope.** This result computes the complete second-order nonabelian Picard term in the two-step model and its exact contribution to the cocycle defect. It does not assert a classification of all higher-order (degree \(\ge3\)) terms or of general time-dependent \(A(t)\); those remain beyond this note.

---

## 5. Verification

`verify.py` performs deterministic checks of:

1. the exact half-order integrals \(K=\pi/4-1/2\), \(J=\pi/4+1/2\), \(L=\pi/4\) via symbolic antiderivatives;
2. high-precision quadrature checks of \(c_{YY}=b\), \(c_{YX}=c_{XX}+b_c-b\), and the closed form (2.2) of \(A(\alpha)\), together with \(A(\alpha)<0\), on a grid of \(\alpha\in(0,1)\);
3. the exact values \(c_{XX}=\tfrac12-\tfrac1\pi\), \(c_{YY}=\tfrac12\), \(c_{YX}=\tfrac1\pi\), \(A(\tfrac12)=-\tfrac1\pi\);
4. an independent graded-mesh product-integration (Volterra) solver for the direct transport at \(\alpha=\tfrac12\), \(X=E_{12}\), \(Y=E_{21}\), whose \(\lambda\)-coefficients converge to the predicted values \(-\kappa(1-2^{-1/2})/\Gamma(3/2)\) in entry \(E_{12}\) and \(\kappa^{2}/\pi\) in entry \(E_{22}\) (the latter equals the concatenated coefficient \(2\kappa^{2}/\pi\) plus the defect \(-\kappa^{2}/\pi\));
5. the explicit matrix difference formula (2.6) for several small \(\lambda\) and \(\kappa=1,2\).

The saved output is `verify_output.txt`; it ends with `ALL CHECKS PASSED`. Numerical checks corroborate, and do not replace, the proof above.
