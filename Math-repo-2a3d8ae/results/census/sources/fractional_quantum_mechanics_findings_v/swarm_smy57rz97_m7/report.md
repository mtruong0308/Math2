# Nonzero initial-derivative obstruction for Caputo–Lindblad dynamics with pure dephasing and Hamiltonian detuning

**Member:** m7, swarm `smy57rz97` (direction `d3`)  
**Status:** complete analytic theorem with explicit generator and constants, plus deterministic numerical verification (`verify.py`, saved output in `verify_output.txt`, ending in `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Main result

For a matrix-valued function $f$ on $[0,\infty)$ and $1<\alpha<2$, the Caputo derivative is
$$
{}^{C}D_{0+}^{\alpha}f(t)
=\frac{1}{\Gamma(2-\alpha)}\int_0^t (t-s)^{1-\alpha}f''(s)\,ds .
\tag{0.1}
$$
For $\alpha,\beta>0$ define the two-parameter Mittag-Leffler function
$$
E_{\alpha,\beta}(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(\alpha n+\beta)},
\qquad E_\alpha:=E_{\alpha,1}.
\tag{0.2}
$$

A bounded Lindblad generator on $M_2(\mathbb C)$ has the form
$$
L(X)=-i[H,X]+\sum_k\Bigl(V_kXV_k^*-\frac12\{V_k^*V_k,X\}\Bigr),
\tag{0.3}
$$
with $H=H^*$ and $V_k\in M_2(\mathbb C)$.

### Theorem 0.1 (nonzero initial-derivative obstruction)

Let $1<\alpha<3/2$. Let $a,b>0$ and put
$$
\lambda:=-a+ib,\qquad R:=|\lambda|>0,\qquad \phi:=\arg\lambda\in\left(\frac{\pi}{2},\pi\right).
\tag{0.4}
$$
Assume
$$
\frac{\pi}{2}<\phi<\min\left\{\frac{\pi\alpha}{2},\ (2-\alpha)\pi\right\}.
\tag{0.5}
$$
Set
$$
Z:=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
H:=\begin{pmatrix}0&0\\0&b\end{pmatrix},\qquad
\Gamma:=\frac a2,
\tag{0.6}
$$
and define
$$
L(X):=-i[H,X]+\Gamma\bigl(ZXZ-X\bigr).
\tag{0.7}
$$
Then $L$ is a bounded Lindblad generator (take $V_1=\sqrt\Gamma\,Z$).

Consider the Caputo–Lindblad initial-value problem
$$
{}^{C}D_{0+}^{\alpha}\rho(t)=L\rho(t),\qquad
\rho(0)=\frac{I_2}{2},\qquad
\rho'(0)=\rho_1\in M_2(\mathbb C),\quad \rho_1=\rho_1^*.
\tag{0.8}
$$
If the unique solution $\rho(t)$ is a density matrix for every $t\ge0$, then necessarily
$$
\rho_1=0.
\tag{0.9}
$$
Conversely, $\rho_1=0$ gives the constant solution $\rho(t)\equiv I_2/2$.

In particular, no nonzero Hermitian ordinary initial derivative can produce a globally positive density-matrix trajectory for this dissipative generator in the stated order range.

### Corollary 0.2 (explicit generator for every order)

For every $1<\alpha<3/2$, an admissible generator of the form (0.7) is obtained explicitly by putting
$$
\delta_\alpha:=\frac{\pi}{4}\min\left\{\alpha-1,\ \frac32-\alpha\right\}\in\left(0,\frac{\pi}{16}\right],
\tag{0.10}
$$
and choosing
$$
b:=1,\qquad a:=\tan\delta_\alpha,\qquad
\Gamma:=\frac12\tan\delta_\alpha,\qquad
H=\begin{pmatrix}0&0\\0&1\end{pmatrix}.
\tag{0.11}
$$
Then $\lambda=-a+ib$ has principal argument $\phi=\pi/2+\delta_\alpha$, and (0.5) holds. Consequently Theorem 0.1 applies for every $\alpha\in(1,3/2)$.

Theorem 0.1 is proved in Sections 1--3. Section 4 records the deterministic numerical verification, and Section 5 states scope and limitations.

---

## 1. Scalar Caputo solution and a complex-argument growth estimate

### Proposition 1.1 (scalar Caputo initial-value problem)

Let $1<\alpha\le2$, $\lambda,z_0,z_1\in\mathbb C$. The unique solution of
$$
{}^{C}D_{0+}^{\alpha}f(t)=\lambda f(t),\qquad
f(0)=z_0,\qquad f'(0)=z_1,
\tag{1.1}
$$
is
$$
f(t)=z_0\,E_\alpha(\lambda t^\alpha)
+z_1\,t\,E_{\alpha,2}(\lambda t^\alpha).
\tag{1.2}
$$

**Proof.** The termwise Laplace transforms, valid for $\operatorname{Re}s>|\lambda|^{1/\alpha}$ and $t>0$, are
$$
\int_0^\infty e^{-st}E_\alpha(\lambda t^\alpha)\,dt
=\frac{s^{\alpha-1}}{s^\alpha-\lambda},
\qquad
\int_0^\infty e^{-st}tE_{\alpha,2}(\lambda t^\alpha)\,dt
=\frac{s^{\alpha-2}}{s^\alpha-\lambda}.
\tag{1.3}
$$
Taking the Laplace transform of (1.1) gives
$$
s^\alpha F(s)-s^{\alpha-1}z_0-s^{\alpha-2}z_1=\lambda F(s),
\tag{1.4}
$$
so $F(s)=z_0s^{\alpha-1}/(s^\alpha-\lambda)+z_1s^{\alpha-2}/(s^\alpha-\lambda)$, which inverts to (1.2). Uniqueness follows from the equivalent Volterra equation
$$
f(t)=z_0+z_1t+\frac{\lambda}{\Gamma(\alpha)}\int_0^t(t-s)^{\alpha-1}f(s)\,ds
\tag{1.5}
$$
by iterating its norm inequality. $\square$

### Lemma 1.2 (complex residue estimate for $E_{\alpha,\beta}$)

Let $1<\alpha<3/2$, let $\lambda=Re^{i\phi}$ with $R>0$ and
$$
\frac{\pi}{2}<\phi<\min\left\{\frac{\pi\alpha}{2},\ (2-\alpha)\pi\right\}.
\tag{1.6}
$$
Put
$$
s_t:=tR^{1/\alpha}e^{i\phi/\alpha},\qquad
\Delta_\phi:=\min\{\pi\alpha-\phi,\ (2-\alpha)\pi-\phi\}.
\tag{1.7}
$$
Then $0<\Delta_\phi<\pi$, and for every $\beta\in\{1,2\}$ and every $t>0$,
$$
E_{\alpha,\beta}(\lambda t^\alpha)
=\frac1\alpha\,s_t^{1-\beta}e^{s_t}+R_{\alpha,\beta}(t),
\tag{1.8}
$$
where
$$
|R_{\alpha,\beta}(t)|
\le \frac{\Gamma(\alpha-\beta+1)}
{\pi\,R\,t^\alpha\,\sin\Delta_\phi}.
\tag{1.9}
$$
In particular, with
$$
\kappa:=\ R^{1/\alpha}\cos\left(\frac{\phi}{\alpha}\right)>0,
\tag{1.10}
$$
one has, for all $t>0$,
$$
\left|t\,E_{\alpha,2}(\lambda t^\alpha)\right|
\ge
\frac{1}{\alpha R^{1/\alpha}}\,e^{\kappa t}
-\frac{\Gamma(\alpha-1)}
{\pi R\sin\Delta_\phi}\,t^{1-\alpha}.
\tag{1.11}
$$
Hence
$$
\lim_{t\to+\infty}\left|t\,E_{\alpha,2}(\lambda t^\alpha)\right|=+\infty.
\tag{1.12}
$$

**Proof.** Set $z_t:=\lambda t^\alpha=Re^{i\phi}t^\alpha$. From the power series (0.2) and termwise integration (equivalently the Laplace identity leading to (1.3) evaluated at $t=1$),
$$
E_{\alpha,\beta}(z_t)
=\frac{1}{2\pi i}\int_{c-i\infty}^{c+i\infty}
e^s\frac{s^{\alpha-\beta}}{s^\alpha-z_t}\,ds,
\qquad c>\operatorname{Re}s_t,
\tag{1.13}
$$
on the principal sheet $-\pi<\arg s<\pi$.

We first count the zeros of $s^\alpha-z_t$ on the principal sheet. Writing $s=|s|e^{i\theta}$ with $-\pi<\theta<\pi$, the equation $s^\alpha=z_t$ is
$\theta=(\phi+2\pi k)/\alpha$. Because $0<\phi<\pi\alpha/2$,
$$
\theta_0:=\frac{\phi}{\alpha}\in(0,\pi/2),
\tag{1.14}
$$
so this root is admissible and lies in the right half-plane. It is $s_t$. For $k\le-1$,
$\theta\le(\phi-2\pi)/\alpha$; the condition $\phi<(2-\alpha)\pi$ gives
$$
\frac{\phi-2\pi}{\alpha}<-\pi,
\tag{1.15}
$$
so no $k\le-1$ root is on the principal sheet. For $k\ge1$, $\theta\ge(\phi+2\pi)/\alpha>2\pi/\alpha>\pi$ since $\alpha<3/2<2$. Thus $s_t$ is the unique principal-sheet zero.

Deform the Bromwich contour to the left. The large left semicircle contributes zero because $e^{\operatorname{Re}s}$ decays exponentially while
$\left|s^{\alpha-\beta}/(s^\alpha-z_t)\right|=O(|s|^{-\beta})$. What remains is the residue at $s_t$ and the two lips of the branch cut $(-\infty,0]$. The residue equals
$$
\operatorname{Res}_{s=s_t}e^s\frac{s^{\alpha-\beta}}{s^\alpha-z_t}
=e^{s_t}\frac{s_t^{\alpha-\beta}}{\alpha s_t^{\alpha-1}}
=\frac1\alpha s_t^{1-\beta}e^{s_t}.
\tag{1.16}
$$
On the upper and lower lips $s=-r\pm i0$ ($r>0$), we set
$$
I_\pm(-r):=e^{-r}\frac{r^{\alpha-\beta}e^{\pm i\pi(\alpha-\beta)}}{r^\alpha e^{\pm i\pi\alpha}-z_t}.
\tag{1.17}
$$
Let $\theta_+:=\pi\alpha$ and, modulo $2\pi$, $\theta_-:=-\pi\alpha\equiv(2-\alpha)\pi$. For any $\theta$,
$$
\left|r^\alpha e^{i\theta}-|z_t|e^{i\phi}\right|
\ge |z_t|\,|\sin(\phi-\theta)|.
\tag{1.18}
$$
Here $0<\pi\alpha-\phi<\pi$ and $0<(2-\alpha)\pi-\phi<\pi$ by (1.6) and $\alpha<3/2$. Therefore
$$
\left|r^\alpha e^{\pm i\pi\alpha}-z_t\right|
\ge |z_t|\sin\Delta_\phi
=R\,t^\alpha\sin\Delta_\phi
\tag{1.19}
$$
for every $r>0$. The absolute value of the combined cut contribution is consequently at most
$$
\frac1{2\pi}\int_0^\infty\left(|I_+(-r)|+|I_-(-r)|\right)\,dr
\le
\frac{1}{\pi R\,t^\alpha\sin\Delta_\phi}
\int_0^\infty e^{-r}r^{\alpha-\beta}\,dr
=
\frac{\Gamma(\alpha-\beta+1)}
{\pi R\,t^\alpha\sin\Delta_\phi}.
\tag{1.20}
$$
The integral converges because $\alpha-\beta>-1$ for $\alpha>1$ and $\beta\in\{1,2\}$. This gives (1.8)--(1.9).

For $\beta=2$, formula (1.8) yields
$$
|E_{\alpha,2}(\lambda t^\alpha)|
\ge \frac{|s_t|^{-1}e^{\operatorname{Re}s_t}}{\alpha}
-\frac{\Gamma(\alpha-1)}{\pi Rt^\alpha\sin\Delta_\phi},
\tag{1.21}
$$
where $|s_t|=tR^{1/\alpha}$ and
$\operatorname{Re}s_t=tR^{1/\alpha}\cos(\phi/\alpha)=\kappa t$. Multiplying by $t$ and using $\alpha>1$ gives (1.11), and hence (1.12). The positivity of $\cos(\phi/\alpha)$ follows from $0<\phi/\alpha<\pi/2$. $\square$

---

## 2. Eigenaction of the generator and proof of Theorem 0.1

Let
$$
E_{00}=\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
E_{11}=\begin{pmatrix}0&0\\0&1\end{pmatrix},\quad
E_{01}=\begin{pmatrix}0&1\\0&0\end{pmatrix},\quad
E_{10}=\begin{pmatrix}0&0\\1&0\end{pmatrix}.
\tag{2.1}
$$
With $Z=\operatorname{diag}(1,-1)$ and $H=\operatorname{diag}(0,b)$ we have
$H E_{01}=0$, $E_{01}H=bE_{01}$, $ZE_{01}Z=-E_{01}$, and similarly for $E_{10}$. Direct substitution in (0.7) gives
$$
L(E_{00})=0,\qquad L(E_{11})=0,
\tag{2.2}
$$
and
$$
L(E_{01})=(-a+ib)E_{01}=\lambda E_{01},\qquad
L(E_{10})=(-a-ib)E_{10}=\bar\lambda E_{10}.
\tag{2.3}
$$
Thus
$L(X)=-i[H,X]+\Gamma(ZXZ-X)$ is a Lindblad generator of the form (0.3) with the single operator $V_1=\sqrt\Gamma\,Z$, because $V_1^*V_1=\Gamma I_2$ and $V_1XV_1^*=\Gamma ZXZ$. It is bounded and trace preserving: $\operatorname{Tr}L(X)=0$.

Let
$$
\rho_1=\begin{pmatrix}u&z\\ \bar z&v\end{pmatrix},
\qquad u,v\in\mathbb R,\quad z\in\mathbb C.
\tag{2.4}
$$
Because the four matrix units are eigenvalues of $L$, Proposition 1.1 applied entrywise (or in this eigenbasis) to (0.8) gives
$$
\rho(t)=
\begin{pmatrix}
\dfrac12+ut & z\,t\,E_{\alpha,2}(\lambda t^\alpha)\\[2mm]
\bar z\,t\,E_{\alpha,2}(\bar\lambda t^\alpha) & \dfrac12+vt
\end{pmatrix}.
\tag{2.5}
$$
Indeed $E_\alpha(0)=1$ and $E_{\alpha,2}(0)=1/\Gamma(2)=1$; also $E_{\alpha,2}(\bar\lambda t^\alpha)=\overline{E_{\alpha,2}(\lambda t^\alpha)}$ since the power series has real coefficients. Therefore $\rho(t)$ is Hermitian, and
$$
\operatorname{Tr}\rho(t)=1+(u+v)t.
\tag{2.6}
$$
If $\rho(t)$ is a density matrix for every $t\ge0$, its trace must equal $1$, so $u+v=0$.

Suppose $u\ne0$. Then $v=-u$, and one of the two diagonal entries
$$
\rho_{00}(t)=\frac12+ut,\qquad \rho_{11}(t)=\frac12-ut
\tag{2.7}
$$
is strictly negative for $t>1/(2|u|)$. This contradicts positive semidefiniteness. Hence $u=v=0$.

Now (2.5) has both diagonal entries equal to $1/2$, so its determinant is
$$
\det\rho(t)=\frac14-|z|^2\left|t\,E_{\alpha,2}(\lambda t^\alpha)\right|^2.
\tag{2.8}
$$
By Lemma 1.2 (condition (0.5) is exactly (1.6)), the quantity $|tE_{\alpha,2}(\lambda t^\alpha)|$ tends to $+\infty$ as $t\to\infty$. Thus if $z\ne0$, the determinant is negative for all sufficiently large $t$, again contradicting positive semidefiniteness. Therefore $z=0$. We have shown $u=v=0$ and $z=0$, i.e. $\rho_1=0$.

Conversely, if $\rho_1=0$, then (2.5) gives $\rho(t)=I_2/2$ for all $t\ge0$, which satisfies (0.8) and is a density matrix. This proves Theorem 0.1. $\square$

---

## 3. Proof of Corollary 0.2

Let $1<\alpha<3/2$ and set
$$
\delta_\alpha:=\frac{\pi}{4}\min\left\{\alpha-1,\ \frac32-\alpha\right\}.
\tag{3.1}
$$
Then $0<\delta_\alpha\le\pi/16$. Define
$$
a:=\tan\delta_\alpha>0,\qquad b:=1,\qquad \lambda:=-a+ib.
\tag{3.2}
$$
Since $a>0$ and $b>0$, the principal argument of $\lambda$ lies in $(\pi/2,\pi)$. Moreover,
$$
\arg(-a+ib)
=\pi-\arctan\frac ba
=\pi-\arctan(\cot\delta_\alpha)
=\frac{\pi}{2}+\delta_\alpha=:\phi,
\tag{3.3}
$$
using $0<\delta_\alpha<\pi/2$. We check the two inequalities in (0.5):

1. Since $\delta_\alpha\le\frac{\pi}{4}(\alpha-1)$,
   $$
   \phi=\frac{\pi}{2}+\delta_\alpha
   <\frac{\pi}{2}+\frac{\pi}{2}(\alpha-1)
   =\frac{\pi\alpha}{2}.
   \tag{3.4}
   $$
2. Since $\delta_\alpha\le\frac{\pi}{4}(\frac32-\alpha)$,
   $$
   \phi=\frac{\pi}{2}+\delta_\alpha
   <\frac{\pi}{2}+\pi\left(\frac32-\alpha\right)
   =(2-\alpha)\pi.
   \tag{3.5}
   $$

Thus (0.5) holds, and Theorem 0.1 applies with $\Gamma=a/2=\frac12\tan\delta_\alpha$ and $H=\operatorname{diag}(0,1)$. $\square$

---

## 4. Deterministic numerical verification

The script `verify.py` is deterministic (no random numbers) and uses high-precision `mpmath`. Its saved output in `verify_output.txt` ends with `ALL CHECKS PASSED`. It verifies:

1. **Angle inequalities and explicit constants.** For a grid of $\alpha\in(1,3/2)$ (including points near both endpoints), with $\delta_\alpha$ from (0.10), it checks
   $\phi=\pi/2+\delta_\alpha$, $\phi<\pi\alpha/2$, $\phi<(2-\alpha)\pi$, $\Delta_\phi>0$, and $\kappa>0$.
2. **Complex residue estimate.** For several $\alpha$ and $t>0$, the power series (0.2) for $E_{\alpha,\beta}(\lambda t^\alpha)$, $\beta=1,2$, is evaluated at high precision and compared with the residue term in (1.8); the remainder is checked against the explicit bound (1.9). The lower bound (1.11) is also checked.
3. **Growth and loss of positivity.** For the explicit generator (0.11), the superoperator action (2.2)--(2.3) is verified numerically. With $\rho_0=I_2/2$ and off-diagonal $\rho_1$, the evolved matrix (2.5) is checked to have negative determinant once $|tE_{\alpha,2}(\lambda t^\alpha)|>1/2$; with nonzero diagonal $\rho_1$, a diagonal entry is checked to become negative.
4. **Trace and Hermiticity.** Trace preservation and Hermiticity of the explicit trajectory are checked on the tested grid.

The numerical checks corroborate but do not replace the proofs of Sections 1--3.

---

## 5. Scope, limitations, and relation to archived work

- The theorem concerns finite-dimensional bounded Lindblad generators, specifically the unital pure-dephasing plus Hamiltonian family (0.7), and the Caputo equation of order $1<\alpha<3/2$ with nonzero ordinary initial derivative $\rho'(0)=\rho_1$. It does not classify arbitrary bounded generators, unbounded generators, time-dependent generators, or orders $\alpha\ge3/2$.
- The conclusion is an obstruction: with $\rho(0)=I_2/2$, **no nonzero** Hermitian initial derivative can keep $\rho(t)$ a density matrix for all $t\ge0$. It does not determine maximal finite-time intervals for arbitrary initial data.
- The archived report `smy56e487/m8` proves CPTP of the zero-derivative time-fractional Lindblad flow for $0<\alpha\le1$ and gives a zero-derivative amplitude-damping counterexample for $1<\alpha\le2$. The present report imposes no equal-spacing restriction, uses a different (unital, purely dephasing plus Hamiltonian) generator, and addresses the nonzero initial-derivative datum. For the chosen initial state $\rho_0=I_2/2$, the zero-derivative trajectory is constant, so the obstruction isolated here is genuinely due to $\rho_1$.
- The archived report `smy54xc8w/m4` treats the nonzero-initial-derivative obstruction for the pure Hamiltonian commutator generator $L=-i[H,\cdot]$. The present report treats a genuinely dissipative Lindblad generator and requires a new complex-argument growth estimate for $E_{\alpha,2}$; the imaginary-axis estimate of `smy54xc8w/m4` is not sufficient when the generator eigenvalue has nonzero real part.
- No literature-priority claim is made.
