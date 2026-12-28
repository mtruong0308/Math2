# Vector-valued quasimodular and almost holomorphic completions of even fractional theta moments

**Swarm:** `smy57ytle`, member `m3` (direction `d10`).
**Topic:** the positive even integer case `s = 2j` of the open "vector-valued/mock completion of the fractional theta moments `\mathcal F_s`" left in volume I (member m7, `smy4v4gqj`).

---

## 0. Results and scope

Let
\[
  \vartheta(\tau):=\sum_{m\in\mathbb Z}e^{\pi i\tau m^2},
  \qquad
  \mathcal F_s(\tau):=\sum_{m\in\mathbb Z\setminus\{0\}}|m|^s e^{\pi i\tau m^2}
    =2\sum_{m\ge1}m^s e^{\pi i\tau m^2}
  \qquad(\tau\in\mathbb H,\ s>0),
\]
be the Jacobi theta series and the fractional theta moments of volume I (`m7`, equations (7.1), (2.4)). In volume I, Theorem 7.1 rules out a one-dimensional scalar modular law for every `s>0`, and the following remark observes that for `s=2` the classical theta transformation acts on the derivative vector `(\vartheta,\vartheta',\vartheta'')`, leaving vector-valued or mock completions open.

We settle the completion question explicitly for every **positive even integer** `s=2j`:

1. **Theorem 1 (holomorphic vector-valued quasimodular completion).**
   Let
   \[
     F_r(\tau):=(\pi i)^{-r}\vartheta^{(r)}(\tau)\qquad(r\ge0),
   \]
   so `F_0=\vartheta` and `F_r=\mathcal F_{2r}` for `r\ge1`. Let
   `\Gamma_\vartheta=\langle S,T^2\rangle` be the theta subgroup of `SL_2(\mathbb Z)`. For every `j\ge0`, every `\gamma=(a\,b;c\,d)\in\Gamma_\vartheta`, and every `\tau\in\mathbb H`,
   \[
     \boxed{\;
     F_j(\gamma\tau)
     =\chi_\vartheta(\gamma)
       \sum_{r=0}^{j}
       \binom{j}{r}\frac{\Gamma(j+\frac12)}{\Gamma(r+\frac12)}
       \,c^{\,j-r}\,(\pi i)^{r-j}\,
       (c\tau+d)^{\,j+r+\frac12}\,F_r(\tau),
     \;}
     \tag{1.1}
   \]
   where `\chi_\vartheta` is the theta multiplier specified by
   \[
     \vartheta(\gamma\tau)=\chi_\vartheta(\gamma)(c\tau+d)^{1/2}\vartheta(\tau)
     \tag{1.2}
   \]
   (principal square root; for `c=0` the term `c^{j-r}` is interpreted as `0^0=1`).
   In particular, the `(j+1)`-dimensional holomorphic vector
   `\mathbf F^{(j)}=(F_0,\dots,F_j)^T` transforms by an explicit upper-triangular
   matrix with entries polynomial in `\tau`, and `\mathcal F_{2j}=F_j` is its
   top component.

2. **Proposition 1 (minimality).** The functions `F_0,\dots,F_j` are linearly
   independent over `\mathbb C`. For `j\ge1` and any `\gamma\in\Gamma_\vartheta`
   with `c\ne0`, the coefficient of `F_0` in (1.1) is nonzero:
   \[
     \frac{\Gamma(j+\frac12)}{\Gamma(\frac12)}\,c^j(\pi i)^{-j}(c\tau+d)^{j+\frac12}\ne0.
     \tag{1.3}
   \]
   Thus the vector-valued description (1.1) genuinely needs all `j+1` components;
   in particular `F_j` is not a scalar multiple of itself under such a `\gamma}.

3. **Theorem 2 (almost holomorphic scalar modular completion).**
   Put `y=\operatorname{Im}\tau` and, for `k\in\mathbb C`, define the Maass raising operator
   \[
     R_k:=2i\frac{\partial}{\partial\tau}+\frac{k}{y}.
   \]
   For `j\ge1` set
   \[
     P_j(\tau):=R_{\frac12+2j-2}\cdots R_{\frac32}R_{\frac12}\vartheta(\tau),
     \qquad P_0:=\vartheta .
     \tag{1.4}
   \]
   Then `P_j` is a finite sum
   \[
     P_j(\tau)=\sum_{r=0}^{j} d_{j,r}\,
       y^{-(j-r)}\,\vartheta^{(r)}(\tau),
     \tag{1.5}
   \]
   where the coefficients are determined by the explicit recurrence
   \[
     d_{0,0}=1,\qquad
     d_{j+1,r}=2i\,d_{j,r-1}+\Bigl(\frac12+j+r\Bigr)d_{j,r},
     \tag{1.6}
   \]
   with `d_{j,r}=0` for `r<0` or `r>j`; the first values are
   \[
     \begin{aligned}
       P_1(\tau)&=2i\,\vartheta'(\tau)+\frac{1}{2y}\vartheta(\tau),\\
       P_2(\tau)&=-4\,\vartheta''(\tau)+\frac{6i}{y}\vartheta'(\tau)+\frac{3}{4y^2}\vartheta(\tau),\\
       P_3(\tau)&=-8i\,\vartheta'''(\tau)-\frac{30}{y}\vartheta''(\tau)
                  +\frac{45i}{2y^2}\vartheta'(\tau)+\frac{15}{8y^3}\vartheta(\tau).
     \end{aligned}
     \tag{1.7}
   \]
   For every `\gamma=(a\,b;c\,d)\in\Gamma_\vartheta`,
   \[
     \boxed{\;
     P_j(\gamma\tau)
       =\chi_\vartheta(\gamma)(c\tau+d)^{\frac12+2j}P_j(\tau).
     \;}
     \tag{1.8}
   \]
   Its holomorphic part is `(2i)^j\vartheta^{(j)}=(-2\pi)^j\mathcal F_{2j}`; hence
   \[
     \boxed{\;
     \mathcal F_{2j}(\tau)=(-2\pi)^{-j}
       \left(P_j(\tau)-\sum_{r=0}^{j-1}d_{j,r}y^{-(j-r)}\vartheta^{(r)}(\tau)\right).
     \;}
     \tag{1.9}
   \]
   Thus `\mathcal F_{2j}` is the holomorphic part of an explicit almost holomorphic
   modular form of weight `\frac12+2j` with multiplier `\chi_\vartheta`.

**Scope and limitations (honest status).**
These results cover exactly the positive even integer moments `s=2j`. They give
(A) an explicit finite-dimensional holomorphic quasimodular transformation for
`(\mathcal F_{2j},F_{j-1},\dots,F_0)` and (B) an explicit scalar almost holomorphic
modular completion. They do **not** treat non-even real or complex `s>0`, do not
assert that `P_j` is a harmonic Maass/mock modular form with a shadow, and make no
claim about boundary values at rational points or quantum modularity. The scalar
holomorphic no-go of volume I Theorem 7.1 is not re-proved; (1.3) only explains
its mechanism inside the completion. No literature-priority claim is made.

---

## 1. Theta input

We use the classical transformation of the third Jacobi theta function (DLMF
§20.2 and §20.7(viii); see `sources.md`):
\[
  \vartheta(\tau)=1+2\sum_{m\ge1}e^{\pi i\tau m^2},
  \qquad
  \vartheta(\tau+2)=\vartheta(\tau),\qquad
  \vartheta(-1/\tau)=(-i\tau)^{1/2}\vartheta(\tau).
  \tag{2.1}
\]
These two generators give the theta subgroup `\Gamma_\vartheta=\langle S,T^2\rangle`
of index `3` in `SL_2(\mathbb Z)`, and there is a multiplier
`\chi_\vartheta:\Gamma_\vartheta\to\{\text{8th roots of unity}\}` such that
(1.2) holds for all `\gamma\in\Gamma_\vartheta`, with the principal branch of
`(c\tau+d)^{1/2}` (for `c\ne0`, `c\tau+d` lies in a half-plane not meeting
`(-\infty,0]` along `\tau\in\mathbb H`). For `S=(0,-1;1,0)` one has
`\chi_\vartheta(S)=e^{-\pi i/4}`, and `\chi_\vartheta(T^2)=1`.

Differentiating the absolutely convergent Fourier series gives, for `r\ge1`,
\[
  \vartheta^{(r)}(\tau)=(\pi i)^r\sum_{m\in\mathbb Z}m^{2r}e^{\pi i\tau m^2}
    =(\pi i)^r F_r(\tau),
  \qquad
  F_r(\tau)=2\sum_{m\ge1}m^{2r}e^{\pi i\tau m^2}=\mathcal F_{2r}(\tau).
  \tag{2.2}
\]
For `r=0`, `F_0=\vartheta`.

---

## 2. Proof of Theorem 1 and Proposition 1

Let `\gamma=(a\,b;c\,d)\in\Gamma_\vartheta`, `w=\gamma\tau=(a\tau+b)/(c\tau+d)`,
and `J(\tau)=c\tau+d`. Then `w'(\tau)=J^{-2}`. Differentiating functions of `w`
with respect to `w` is therefore the same as applying the differential operator
\[
  \frac{d}{dw}=J^2\frac{d}{d\tau}=:J^2D_\tau .
  \tag{3.1}
\]
By (1.2), `\vartheta(w)=\chi_\vartheta(\gamma)J^{1/2}\vartheta(\tau)`.
Consequently, for `j\ge0`,
\[
  \vartheta^{(j)}(w)
  =\chi_\vartheta(\gamma)\,(J^2D_\tau)^j\bigl(J^{1/2}\vartheta(\tau)\bigr).
  \tag{3.2}
\]
We claim the operator identity
\[
  (J^2D_\tau)^j(J^k f)
  =\sum_{r=0}^{j}\binom{j}{r}(k+r)_{j-r}\,
     c^{j-r}J^{k+j+r}f^{(r)},
  \tag{3.3}
\]
where `(x)_m=x(x+1)\cdots(x+m-1)` is the rising factorial. For `j=0` this is
tautological. If (3.3) holds, then applying `J^2D_\tau` to the term with index
`r` gives
\[
  J^2D_\tau\bigl(c^{j-r}J^{k+j+r}f^{(r)}\bigr)
  =c^{j-r}J^{k+j+r}\bigl((k+j+r)c\,J\,f^{(r)}+J^2 f^{(r+1)}\bigr),
\]
and collecting the coefficient of `f^{(r)}` in the `(j+1)`-st identity yields
\[
  \binom{j}{r}(k+r)_{j-r}(k+j+r)+\binom{j}{r-1}(k+r-1)_{j+1-r}
  =\binom{j+1}{r}(k+r)_{j+1-r},
\]
which is the elementary identity behind the Pascal triangle. This proves (3.3)
by induction.

Now apply (3.3) with `k=\frac12`, `f=\vartheta`, and use
`\vartheta^{(r)}=(\pi i)^rF_r`. Since `J` is `c\tau+d`, equation (3.2) becomes
\[
  (\pi i)^jF_j(\gamma\tau)
  =\chi_\vartheta(\gamma)\sum_{r=0}^{j}
     \binom{j}{r}\Bigl(\frac12+r\Bigr)_{j-r}
     c^{j-r}J^{\frac12+j+r}(\pi i)^rF_r(\tau).
\]
Dividing by `(\pi i)^j` and using
`(\frac12+r)_{j-r}=\Gamma(j+\frac12)/\Gamma(r+\frac12)` gives (1.1). `\square`

**Proof of Proposition 1.** From (2.2), a linear combination
`\sum_{r=0}^{j}\lambda_rF_r` has `q^{-}` expansion (`q=e^{\pi i\tau}`)
\[
  \lambda_0+2\sum_{m\ge1}\Bigl(\sum_{r=0}^{j}\lambda_r m^{2r}\Bigr)q^{m^2}.
\]
If it vanishes identically, then `\sum_{r=0}^{j}\lambda_r m^{2r}=0` for every
integer `m\ge1`; a polynomial of degree `j` in `m^2` with infinitely many zeros
is identically zero, so all `\lambda_r=0`. The coefficient of `F_0` in (1.1)
comes from `r=0` and equals
`\binom j0\Gamma(j+\frac12)/\Gamma(\frac12)c^j(\pi i)^{-j}J^{j+1/2}`,
which is nonzero when `c\ne0`. `\square`

---

## 3. Proof of Theorem 2

### 3.1 The raising-operator identity

**Lemma.** If `f` transforms by `f(\gamma\tau)=\chi(\gamma)(c\tau+d)^k f(\tau)`
for `\gamma=(a\,b;c\,d)\in SL_2(\mathbb Z)`, then
\[
  (R_kf)(\gamma\tau)
  =\chi(\gamma)(c\tau+d)^{k+2}(R_kf)(\tau),
  \qquad R_k=2i\partial_\tau+\frac{k}{y}.
  \tag{4.1}
\]

*Proof.* Put `w=\gamma\tau`, `J=c\tau+d`, `y=\operatorname{Im}\tau`, so
`\operatorname{Im}w=y/|J|^2`. Differentiating `f(w)=\chi J^kf(\tau)` with
respect to `\tau` gives, using `w'=J^{-2}`,
\[
  J^{-2}f'(w)=\chi\bigl(kcJ^{k-1}f(\tau)+J^kf'(\tau)\bigr),
\]
hence
\[
  f'(w)=\chi\bigl(kcJ^{k+1}f(\tau)+J^{k+2}f'(\tau)\bigr).
\]
Therefore
\[
  R_kf(w)
  =2if'(w)+\frac{k}{y/|J|^2}f(w)
  =\chi\Bigl[2ikcJ^{k+1}f+2iJ^{k+2}f'+k\frac{|J|^2}{y}J^kf\Bigr].
\]
Factor `\chi J^{k+2}`. The bracket divided by `\chi J^{k+2}` equals
\[
  2if'+k\left(\frac{2ic}{J}+\frac{\overline J}{Jy}\right)f
  =2if'+k\left(\frac{J}{Jy}\right)f
  =2if'+\frac{k}{y}f=R_kf(\tau),
\]
where we used `J-\overline J=2ic\,y`, i.e. `2ic+\overline J/y=J/y`. This proves
(4.1). `\square`

### 3.2 Iteration and explicit coefficients

By (2.1), `\vartheta` transforms with weight `k=\frac12` and multiplier
`\chi_\vartheta` on `\Gamma_\vartheta`. Repeated application of the lemma gives
(1.8).

For the explicit expansion (1.5)–(1.7), write
\[
  P_j=\sum_{r=0}^{j}d_{j,r}\,y^{-(j-r)}\vartheta^{(r)}.
\]
Using `\partial_\tau y=1/(2i)` and `R_{1/2+2j}=2i\partial_\tau+(\frac12+2j)/y`,
one computes for `m=j-r`
\[
  R_{1/2+2j}\bigl(d_{j,r}y^{-m}\vartheta^{(r)}\bigr)
  =d_{j,r}\Bigl(2i\,y^{-m}\vartheta^{(r+1)}
    +\bigl(\frac12+2j-m\bigr)y^{-m-1}\vartheta^{(r)}\Bigr).
\]
Since `\frac12+2j-(j-r)=\frac12+j+r`, comparing coefficients in `P_{j+1}`
gives exactly (1.6). Substitution of (1.6) gives the displayed values in
(1.7). Finally, the terms in (1.5) with `r<j` contain negative powers of `y`,
while the top coefficient is `d_{j,j}=(2i)^j` (from (1.6) with `r=j`:
`d_{j,j}=2i\,d_{j-1,j-1}`, `d_{0,0}=1`). Hence
\[
  P_j(\tau)=(2i)^j\vartheta^{(j)}(\tau)+
    \sum_{r=0}^{j-1}d_{j,r}y^{-(j-r)}\vartheta^{(r)}(\tau).
\]
For `j\ge1`, `\vartheta^{(j)}=(\pi i)^j\mathcal F_{2j}`, so
\[
  (2i)^j\vartheta^{(j)}=(2i)^j(\pi i)^j\mathcal F_{2j}
    =(2\pi i^2)^j\mathcal F_{2j}=(-2\pi)^j\mathcal F_{2j}.
\]
This proves (1.9). `\square`

---

## 4. Numerical verification and deterministic checks

`verify.py` is deterministic (mpmath at 60 decimal digits, fixed truncation
`N_{\max}=600`, fixed test points, no randomness). It verifies:

1. the theta transformation (2.1) in the form
   `\vartheta(-1/\tau)=(-i\tau)^{1/2}\vartheta(\tau)` and
   `\vartheta(\tau+2)=\vartheta(\tau)` to `<1e-50`;
2. the vector formula (1.1) for `j=1,\dots,5` at two interior points
   `\tau=0.3+1.1i`, `-0.4+0.8i`, and for the theta-group elements
   `S, T^2, ST^2, T^2S, (ST^2)^2, (ST^2)^3`, with `\chi_\vartheta(\gamma)`
   evaluated from (1.2) (all relative errors `<1e-50`);
3. linear independence via the exact polynomial coefficient argument (and a
   numerical rank check of the Fourier coefficient matrix `m^{2r}`), and
   non-vanishing of the off-diagonal coefficient (1.3);
4. the expansion (1.5)–(1.7) and the holomorphic-part identity (1.9):
   `P_j-(2i)^j\vartheta^{(j)}` is exactly the nonholomorphic sum, verified for
   `j=1,2,3`;
5. the almost holomorphic transformation (1.8) for `j=1,2,3` and the same
   theta-group elements at both test points (relative errors `<1e-48`);
6. the direct Fourier-series identity `F_j=\mathcal F_{2j}=2\sum m^{2j}q^{m^2}`
   for `j=1,2,3`.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.
