# Fractional Jeans instability: sharp threshold and exact Mittag–Leffler density modes in a space-time fractional Euler–Poisson model

**Member:** `m3` (swarm `smy57uud3`, direction `d2`)  
**Status:** one self-contained theorem package with complete proofs, explicit constants, and deterministic symbolic/numerical verification (`verify.py`, saved output `verify_output.txt`, 76 checks, `ALL CHECKS PASSED`). No literature-priority claim is made.

---

## 0. Result in one paragraph

We study linear Jeans perturbations of a homogeneous static medium on the flat three-torus in a space-time fractional model: the material time derivatives in the linearized continuity and Euler equations are left Caputo derivatives of order \(0<\alpha\le 1\), and the Newtonian Poisson equation is replaced by the spectral fractional Poisson equation of order \(0<s\le 2\). For every Fourier mode \(\mathbf k\ne0\) with \(k=|\mathbf k|\), we prove that the density mode is governed by a single Mittag–Leffler function,
\[
\delta_{\mathbf k}(t)=\delta_{\mathbf k}(0)\,E_{2\alpha}\!\big(\lambda_{\mathbf k}t^{2\alpha}\big),
\qquad
\lambda_{\mathbf k}:=4\pi G\rho_0 k^{2-s}-c_s^2 k^2 ,
\]
with the companion velocity mode given explicitly below. This yields:

1. **Sharp Jeans threshold.** The unstable modes are exactly \(0<k<k_*(s)\), where
   \[
   \boxed{\;k_*(s):=\left(\frac{4\pi G\rho_0}{c_s^2}\right)^{1/s}.\;}
   \]
   The threshold is **independent of the time-fractional order \(\alpha\)** and depends on the spatial fractional order \(s\); \(s=2\) recovers the classical Newtonian Jeans wavenumber.
2. **Exact growth rate.** For \(0<k<k_*(s)\),
   \[
   \frac{1}{t}\log\frac{\delta_{\mathbf k}(t)}{\delta_{\mathbf k}(0)}
   \longrightarrow \lambda_{\mathbf k}^{1/(2\alpha)}>0,
   \qquad
   E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})
   \sim \frac{1}{2\alpha}\exp\!\big(\lambda_{\mathbf k}^{1/(2\alpha)}t\big).
   \]
   No Caputo order \(0<\alpha\le1\) removes the instability or moves its threshold.
3. **Sharp stable-branch order barrier at \(\alpha=\tfrac12\).** For \(k>k_*(s)\) and \(\tau:=\mu_{\mathbf k}^{1/\alpha}t\), \(\mu_{\mathbf k}:=\sqrt{-\lambda_{\mathbf k}}>0\):
   - \(0<\alpha<\tfrac12\): the mode is positive, strictly decreasing and decays as \(t^{-2\alpha}\);
   - \(\alpha=\tfrac12\): it decays exactly exponentially, \(e^{-\mu_{\mathbf k}^2t}\);
   - \(\tfrac12<\alpha<1\): it changes sign at least once and is strictly negative for all sufficiently large \(t\), with the same algebraic leading coefficient \(1/\Gamma(1-2\alpha)<0\);
   - \(\alpha=1\): it is \(\cos(\mu_{\mathbf k}t)\), with infinitely many zeros and no decay.

All mode formulas are exact, global in \(t\ge0\), and their Fourier synthesis gives a smooth-in-space solution for smooth mean-zero initial density. The proofs rest on a Fourier–Laplace reduction and a complete sign/asymptotic analysis of the Mittag–Leffler function on the negative real axis via its Hankel contour representation.

---

## 1. Model and conventions

### 1.1 Geometry and Fourier modes

We work on the flat three-torus
\[
\mathbb T^3:=\mathbb R^3/(2\pi\mathbb Z)^3
\]
with periodic coordinates \(x\sim x+2\pi n\), \(n\in\mathbb Z^3\). This is the standard compact flat background used for linear cosmological perturbation modes; no expansion is included in this controlled model. For \(f\in C^\infty(\mathbb T^3)\), write
\[
f(x)=\sum_{\mathbf k\in\mathbb Z^3} f_{\mathbf k}\,e^{i\mathbf k\cdot x},
\qquad
f_{\mathbf k}:=\frac{1}{(2\pi)^3}\int_{\mathbb T^3}f(x)e^{-i\mathbf k\cdot x}\,dx,
\qquad k:=|\mathbf k| .
\]
We use mean-zero perturbations, so the \(\mathbf k=0\) mode of the density is absent; the separately conserved homogeneous mode is discussed in Section 3.4.

### 1.2 Fractional operators

Let \(0<\alpha\le1\). For \(f\in AC_{\mathrm{loc}}[0,\infty)\), the left Caputo derivative anchored at \(t=0\) is
\[
{}^C D_{0+}^{\alpha}f(t)
:=\frac{1}{\Gamma(1-\alpha)}\int_0^t (t-u)^{-\alpha} f'(u)\,du
\quad(0<\alpha<1),
\qquad
{}^C D_{0+}^{1}f(t):=f'(t).
\tag{1.1}
\]
For \(0<s\le2\), let \((-\Delta)^{s/2}\) be the spectral fractional Laplacian on the torus, defined by the Fourier multiplier
\[
\widehat{(-\Delta)^{s/2}f}_{\mathbf k}=|\mathbf k|^s f_{\mathbf k}.
\tag{1.2}
\]
At \(s=2\), this is the ordinary Laplacian: \((-\Delta)^{1}=-\Delta\).

### 1.3 Linearized space-time fractional Euler–Poisson system

The homogeneous background has constant density \(\rho_0>0\), constant pressure \(p_0\), zero velocity and constant (chosen zero) potential. Let \(\delta\rho\), \(\mathbf v=(v^1,v^2,v^3)\) and \(\delta\Phi\) denote the density, velocity and potential perturbations. The pressure perturbation is barotropic, \(\delta p=c_s^2\,\delta\rho\) with constant sound speed \(c_s>0\). Generalising the linearized Euler–Poisson equations, we impose
\[
{}^C D_{0+}^{\alpha}\delta\rho+\rho_0\,\nabla\!\cdot\!\mathbf v=0,
\tag{1.3}
\]
\[
{}^C D_{0+}^{\alpha}\mathbf v
=-\frac{c_s^2}{\rho_0}\,\nabla\delta\rho-\nabla\delta\Phi,
\tag{1.4}
\]
\[
(-\Delta)^{s/2}\delta\Phi=-4\pi G\,\delta\rho .
\tag{1.5}
\]
For \(s=2\), (1.5) is \(\nabla^2\delta\Phi=4\pi G\delta\rho\), the usual Poisson equation; signs in (1.4)–(1.5) then reproduce the classical Jeans equations. The initial data are
\[
\delta\rho(x,0)=\delta\rho_0(x)\in C^\infty(\mathbb T^3),
\qquad \int_{\mathbb T^3}\delta\rho_0\,dx=0,
\qquad \mathbf v(x,0)=0 .
\tag{1.6}
\]
All equations are componentwise in the Caputo derivative and are understood in the natural absolutely-continuous / continuous class for which (1.1) exists.

---

## 2. Main theorem

**Theorem 1 (exact fractional Jeans modes).**  
Fix \(0<\alpha\le1\), \(0<s\le2\), \(\rho_0>0\), \(c_s>0\), \(G>0\). For \(\mathbf k\in\mathbb Z^3\setminus\{0\}\), put \(k=|\mathbf k|\), \(\delta_{\mathbf k}^0:=\delta_{\mathbf k}(0)\), and define
\[
k_*(s):=\left(\frac{4\pi G\rho_0}{c_s^2}\right)^{1/s}>0,
\qquad
\lambda_{\mathbf k}:=4\pi G\rho_0\,k^{2-s}-c_s^2k^2
=c_s^2k^{2-s}\big(k_*(s)^s-k^s\big).
\tag{2.1}
\]
Let
\[
E_{a,b}(z):=\sum_{n=0}^{\infty}\frac{z^n}{\Gamma(an+b)},
\qquad E_a(z):=E_{a,1}(z)
\tag{2.2}
\]
denote the two-parameter and one-parameter Mittag–Leffler functions. Then the Fourier mode system obtained from (1.3)–(1.5) with initial values \(\delta_{\mathbf k}(0)=\delta_{\mathbf k}^0\), \(\mathbf v_{\mathbf k}(0)=0\), has the unique solution (in the class of functions of at most exponential growth for which the Laplace transform converges)
\[
\boxed{\;
\delta_{\mathbf k}(t)=\delta_{\mathbf k}^0\,E_{2\alpha}\!\big(\lambda_{\mathbf k}t^{2\alpha}\big),
\;}
\tag{2.3}
\]
\[
\boxed{\;
\mathbf v_{\mathbf k}(t)
=-i\,\mathbf k\left(\frac{c_s^2}{\rho_0}-\frac{4\pi G}{k^s}\right)\delta_{\mathbf k}^0\;
t^{\alpha}E_{2\alpha,\alpha+1}\!\big(\lambda_{\mathbf k}t^{2\alpha}\big).
\;}
\tag{2.4}
\]
Moreover:

**(a) Sharp threshold.** \(\lambda_{\mathbf k}>0\) if and only if \(0<k<k_*(s)\); \(\lambda_{\mathbf k}=0\) if and only if \(k=k_*(s)\); \(\lambda_{\mathbf k}<0\) if and only if \(k>k_*(s)\). In particular, the unstable set is independent of \(\alpha\).

**(b) Unstable modes.** If \(0<k<k_*(s)\), then for \(\delta_{\mathbf k}^0\ne0\),
\[
\frac{\delta_{\mathbf k}(t)}{\delta_{\mathbf k}^0}
=E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})>0
\quad(t>0),
\qquad
\frac{d}{dt}\frac{\delta_{\mathbf k}(t)}{\delta_{\mathbf k}^0}>0,
\]
and
\[
E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})
\sim \frac{1}{2\alpha}\exp\!\big(\lambda_{\mathbf k}^{1/(2\alpha)}t\big),
\qquad
\lim_{t\to\infty}\frac1t\log\frac{\delta_{\mathbf k}(t)}{\delta_{\mathbf k}^0}
=\lambda_{\mathbf k}^{1/(2\alpha)}>0.
\tag{2.5}
\]

**(c) Marginal mode.** If \(k=k_*(s)\), then \(\delta_{\mathbf k}(t)=\delta_{\mathbf k}^0\) and \(\mathbf v_{\mathbf k}(t)=0\) for all \(t\ge0\).

**(d) Stable modes.** If \(k>k_*(s)\), put
\[
\mu_{\mathbf k}:=\sqrt{-\lambda_{\mathbf k}}>0,
\qquad
\tau:=\mu_{\mathbf k}^{1/\alpha}t .
\tag{2.6}
\]
Then \(\delta_{\mathbf k}(t)/\delta_{\mathbf k}^0=E_{2\alpha}(-\tau^{2\alpha})\), and:
\[
\begin{array}{ll}
0<\alpha<\tfrac12: &
E_{2\alpha}(-\tau^{2\alpha})>0,\ \text{strictly decreasing},\quad
E_{2\alpha}(-\tau^{2\alpha})
\sim \dfrac{\tau^{-2\alpha}}{\Gamma(1-2\alpha)}\quad(\tau\to\infty);\\[1.2ex]
\alpha=\tfrac12: &
E_{1}(-\tau)=e^{-\tau}=e^{-\mu_{\mathbf k}^2t};\\[0.8ex]
\tfrac12<\alpha<1: &
E_{2\alpha}(-\tau^{2\alpha})\ \text{has at least one zero in }(0,\infty)
\text{ and is }<0\text{ for all sufficiently large }\tau,\\
& E_{2\alpha}(-\tau^{2\alpha})\sim \dfrac{\tau^{-2\alpha}}{\Gamma(1-2\alpha)}
\quad(\tau\to\infty;\ \Gamma(1-2\alpha)<0);\\[1.2ex]
\alpha=1: &
E_{2}(-\tau^{2})=\cos\tau=\cos(\mu_{\mathbf k}t),
\quad\text{infinitely many zeros, no decay.}
\end{array}
\]

**(e) Classical recovery.** For \(\alpha=1\) and \(s=2\), \(k_*(2)=\sqrt{4\pi G\rho_0}/c_s\) is the classical Jeans wavenumber, and
\[
\delta_{\mathbf k}(t)=\delta_{\mathbf k}^0
\begin{cases}
\cosh\!\big(\sqrt{\lambda_{\mathbf k}}\,t\big), & 0<k<k_*(2),\\
1, & k=k_*(2),\\
\cos\!\big(\sqrt{-\lambda_{\mathbf k}}\,t\big), & k>k_*(2).
\end{cases}
\tag{2.7}
\]

**Corollary 2 (no time-fractional removal of the Jeans instability).**  
For fixed \(s\in(0,2]\), every Caputo order \(0<\alpha\le1\) has exactly the same unstable modes \(\{0<k<k_*(s)\}\). The fractional time order changes the growth rate \(\lambda_{\mathbf k}^{1/(2\alpha)}\) and the qualitative stable-branch response described in Theorem 1(d), but cannot eliminate the instability nor shift its threshold. The fractional Poisson order \(s\) does shift the threshold, from the classical \(s=2\) value to \(k_*(s)=(4\pi G\rho_0/c_s^2)^{1/s}\).

---

## 3. Proof

### 3.1 Fourier–Laplace elimination

Take the Fourier transform of (1.3)–(1.5). For each mode \(\mathbf k\ne0\), with \(\delta_{\mathbf k}(t)\), \(\mathbf v_{\mathbf k}(t)\), \(\Phi_{\mathbf k}(t)\):
\[
{}^C D_{0+}^{\alpha}\delta_{\mathbf k}=-i\rho_0\,\mathbf k\cdot\mathbf v_{\mathbf k},
\qquad
{}^C D_{0+}^{\alpha}\mathbf v_{\mathbf k}
=-i\mathbf k\left(\frac{c_s^2}{\rho_0}-\frac{4\pi G}{k^s}\right)\delta_{\mathbf k},
\tag{3.1}
\]
where (1.5) was used in the form \(k^s\Phi_{\mathbf k}=-4\pi G\delta_{\mathbf k}\), so
\(-i\mathbf k\Phi_{\mathbf k}=+4\pi G i\mathbf k\,\delta_{\mathbf k}/k^s\).
Because \(\mathbf v_{\mathbf k}(0)=0\) and every force in (3.1) is parallel to \(\mathbf k\), one has
\(\mathbf v_{\mathbf k}(t)=w_{\mathbf k}(t)\,\mathbf k/k\) with scalar \(w_{\mathbf k}\). Equivalently, dotting the first equation with \(\mathbf k\) and writing \(w_{\mathbf k}=\mathbf k\cdot\mathbf v_{\mathbf k}/k\), we may work with the scalar pair
\[
{}^C D_{0+}^{\alpha}\delta_{\mathbf k}=-i\rho_0 k\,w_{\mathbf k},
\qquad
{}^C D_{0+}^{\alpha}w_{\mathbf k}=-ik\,C_k\,\delta_{\mathbf k},
\qquad
C_k:=\frac{c_s^2}{\rho_0}-\frac{4\pi G}{k^s}.
\tag{3.2}
\]
The classical Laplace transform rule for the Caputo derivative (for \(0<\alpha\le1\), \(f\) of at most exponential growth) is
\[
\mathcal L\big[{}^C D_{0+}^{\alpha}f\big](q)
=q^\alpha F(q)-q^{\alpha-1}f(0).
\tag{3.3}
\]
Taking Laplace transforms in (3.2), with \(w_{\mathbf k}(0)=0\), and denoting Laplace transforms by tildes:
\[
q^\alpha\widetilde\delta_{\mathbf k}-q^{\alpha-1}\delta_{\mathbf k}^0=-i\rho_0k\,\widetilde w_{\mathbf k},
\qquad
q^\alpha\widetilde w_{\mathbf k}=-ikC_k\,\widetilde\delta_{\mathbf k}.
\tag{3.4}
\]
Eliminating \(\widetilde w_{\mathbf k}\) gives
\[
q^\alpha\widetilde\delta_{\mathbf k}-q^{\alpha-1}\delta_{\mathbf k}^0
=-\rho_0k^2 C_k\,\frac{\widetilde\delta_{\mathbf k}}{q^\alpha}
=\frac{\lambda_{\mathbf k}}{q^\alpha}\widetilde\delta_{\mathbf k},
\tag{3.5}
\]
because \(-\rho_0k^2C_k=4\pi G\rho_0 k^{2-s}-c_s^2k^2=\lambda_{\mathbf k}\). Hence
\[
\widetilde\delta_{\mathbf k}(q)
=\delta_{\mathbf k}^0\,\frac{q^{2\alpha-1}}{q^{2\alpha}-\lambda_{\mathbf k}},
\qquad
\widetilde w_{\mathbf k}(q)
=-ikC_k\,\delta_{\mathbf k}^0\,\frac{q^{\alpha-1}}{q^{2\alpha}-\lambda_{\mathbf k}}.
\tag{3.6}
\]
For the general Mittag–Leffler pair (proved in Lemma 1(v) below)
\[
\mathcal L\!\left[t^{\gamma-1}E_{\beta,\gamma}(\lambda t^\beta)\right](q)
=\frac{q^{\beta-\gamma}}{q^\beta-\lambda},
\qquad \beta>0,\ \gamma>0,
\tag{3.7}
\]
valid for \(\operatorname{Re}q\) large and extended by analytic continuation. Choosing \((\beta,\gamma)=(2\alpha,1)\) gives \(\delta_{\mathbf k}\) in (2.3); choosing \((\beta,\gamma)=(2\alpha,\alpha+1)\) gives \(q^{2\alpha-(\alpha+1)}=q^{\alpha-1}\) and thus (2.4). Uniqueness follows because any two solutions of at most exponential growth have Laplace transforms satisfying the same linear equations (3.4), so their Laplace transforms coincide, and Laplace inversion is injective.

The threshold factorisation in (2.1) is algebraic:
\[
4\pi G\rho_0 k^{2-s}-c_s^2k^2
=c_s^2k^{2-s}\left(\frac{4\pi G\rho_0}{c_s^2}-k^s\right)
=c_s^2k^{2-s}\big(k_*(s)^s-k^s\big),
\]
and \(c_s^2k^{2-s}>0\), so the sign of \(\lambda_{\mathbf k}\) is the sign of \(k_*(s)-k\). This proves (a).

### 3.2 Mittag–Leffler lemma

**Lemma 1 (Mittag–Leffler facts).** Let \(E_{\beta,\gamma}\) be as in (2.2), and use \(t>0\), \(z>0\) as indicated.

1. For \(0<\beta<2\), \(E_\beta(x)>0\) is strictly increasing for \(x>0\), and
   \[
   E_\beta(x)\sim \frac1\beta\exp\!\big(x^{1/\beta}\big)
   \qquad(x\to+\infty).
   \tag{3.8}
   \]
   More generally, for \(0<\beta<2\) and \(\gamma>0\),
   \[
   E_{\beta,\gamma}(x)\sim
   \frac1\beta\,x^{(1-\gamma)/\beta}\exp\!\big(x^{1/\beta}\big)
   \qquad(x\to+\infty).
   \tag{3.8'}
   \]
2. For \(0<\beta<1\),
   \[
   E_\beta(-t^\beta)
   =\frac{\sin(\pi\beta)}{\pi}\int_0^\infty
   \frac{e^{-rt}\,r^{\beta-1}}
        {r^{2\beta}+2r^\beta\cos(\pi\beta)+1}\,dr>0.
   \tag{3.9}
   \]
   The function \(t\mapsto E_\beta(-t^\beta)\) is strictly decreasing, and as \(t\to\infty\)
   \[
   E_\beta(-t^\beta)
   =\frac{1}{\Gamma(1-\beta)\,t^\beta}
   +O\!\big(t^{-2\beta}\big).
   \tag{3.10}
   \]
3. \(E_1(-t)=e^{-t}\) and \(E_2(-t^2)=\cos t\).
4. For \(1<\beta<2\),
   \[
   E_\beta(-t^\beta)
   =\frac{2}{\beta}\,e^{t\cos(\pi/\beta)}
      \cos\!\big(t\sin(\pi/\beta)\big)
   +\frac{\sin(\pi\beta)}{\pi}\int_0^\infty
   \frac{e^{-rt}\,r^{\beta-1}}
        {r^{2\beta}+2r^\beta\cos(\pi\beta)+1}\,dr.
   \tag{3.11}
   \]
   Consequently, as \(t\to\infty\),
   \[
   E_\beta(-t^\beta)
   =\frac{1}{\Gamma(1-\beta)\,t^\beta}
   +O\!\big(t^{-2\beta}\big)\longrightarrow 0^{-},
   \tag{3.12}
   \]
   and \(E_\beta(-t^\beta)\) has at least one zero in \((0,\infty)\).
5. For \(\beta>0\), \(\gamma>0\), \(\lambda\in\mathbb C\),
   \[
   \mathcal L\!\left[t^{\gamma-1}E_{\beta,\gamma}(\lambda t^\beta)\right](q)
   =\frac{q^{\beta-\gamma}}{q^\beta-\lambda}
   \tag{3.13}
   \]
   for \(\operatorname{Re}q>|\lambda|^{1/\beta}\) (extended meromorphically/analytically).

**Proof of Lemma 1.**

*(5) and series.* Since \(E_{\beta,\gamma}\) is entire in \(\lambda t^\beta\), termwise Laplace transform gives, for sufficiently large \(\operatorname{Re}q\),
\[
\int_0^\infty e^{-qt}\sum_{n\ge0}\frac{\lambda^n t^{\beta n+\gamma-1}}{\Gamma(\beta n+\gamma)}\,dt
=\sum_{n\ge0}\frac{\lambda^n}{q^{\beta n+\gamma}}
=\frac{q^{\beta-\gamma}}{q^\beta-\lambda}.
\]
This proves (3.13) and, by specialisation, the series representations used below.

*(3).* \(E_1(z)=\sum z^n/\Gamma(n+1)=e^z\), so \(E_1(-t)=e^{-t}\). Also \(E_2(z)=\sum z^n/\Gamma(2n+1)=\sum z^n/(2n)!=\cosh\sqrt z\), so \(E_2(-t^2)=\cos t\).

*(1).* For \(x>0\), every coefficient of the series \(E_\beta(x)=\sum_{n\ge0}x^n/\Gamma(\beta n+1)\) is positive, so \(E_\beta(x)>0\) and \(E_\beta\) is strictly increasing. The classical Hankel-contour asymptotic of the Mittag–Leffler function on the positive axis,
\[
E_\beta(z)=\frac1\beta e^{z^{1/\beta}}
-\sum_{m=1}^{N}\frac{z^{-m}}{\Gamma(1-\beta m)}
+O(|z|^{-N-1}),
\qquad |\arg z|<\frac{\pi\beta}{2},
\tag{3.14}
\]
valid for \(0<\beta<2\) (with integer \(\beta\) understood in the usual merged sense), yields (3.8) at \(z=x>0\); the same contour with parameter \(\gamma\) gives (3.8') (the residue at \(z=x^{1/\beta}\) produces the stated power prefactor). (For \(\beta=1\), \(E_1(x)=e^x\) exactly; for \(\beta=2\), \(E_2(x)=\cosh\sqrt x\sim \tfrac12e^{\sqrt x}\).)

*(2) and (4): Hankel representation.* Set \(g(t):=E_\beta(-t^\beta)\). By (3.13), its Laplace transform is \(G(q)=q^{\beta-1}/(q^\beta+1)\). Invert on the vertical line \(\operatorname{Re}q=c>1\) and close the contour to the left, with the principal branch of \(q^\beta\) cut on \((-\infty,0]\). The large arc and small circle contributions vanish for \(t>0\). Along the upper and lower lips \(q=re^{\pm i\pi}\),
\[
\frac{e^{i\pi(\beta-1)}}{1+r^\beta e^{i\pi\beta}}
-\frac{e^{-i\pi(\beta-1)}}{1+r^\beta e^{-i\pi\beta}}
=-\frac{2i\sin(\pi\beta)}
 {r^{2\beta}+2r^\beta\cos(\pi\beta)+1},
\tag{3.15}
\]
hence the branch-cut contribution equals
\(\frac{\sin(\pi\beta)}{\pi}\int_0^\infty \frac{e^{-rt}r^{\beta-1}}{r^{2\beta}+2r^\beta\cos(\pi\beta)+1}\,dr\).
For \(0<\beta<1\), there are no poles of \(G\) in the principal cut plane because \(| \arg q|<\pi\) and \(q^\beta=-1\) would require \(|\arg q|=\pi/\beta>\pi\). This yields (3.9) with a strictly positive integrand for \(0<\beta<1\) (since \(\sin\pi\beta>0\) and the denominator is \(|1+r^\beta e^{i\pi\beta}|^2>0\)). Differentiating (3.9) under the integral gives
\[
\frac{d}{dt}E_\beta(-t^\beta)
=-\frac{\sin(\pi\beta)}{\pi}\int_0^\infty
\frac{e^{-rt}r^\beta}{r^{2\beta}+2r^\beta\cos(\pi\beta)+1}\,dr<0 .
\tag{3.16}
\]
For \(1<\beta<2\), the equation \(q^\beta=-1\) has in the principal cut plane exactly two roots \(q=e^{\pm i\pi/\beta}\). Their residues are \(e^{q t}/\beta\) because the denominator derivative is \(\beta q^{\beta-1}\); summing the two gives
\[
\frac1\beta\left(e^{t e^{i\pi/\beta}}+e^{t e^{-i\pi/\beta}}\right)
=\frac{2}{\beta}e^{t\cos(\pi/\beta)}\cos\!\big(t\sin(\pi/\beta)\big),
\]
which yields (3.11). At \(\beta=2\), the integral coefficient \(\sin(2\pi)=0\) and the residues at \(q=\pm i\) give \(\cos t\), consistent with (3). (At \(\beta=1\), (3.9)–(3.11) degenerate to the pole \(q=-1\); this is the separate identity \(E_1(-t)=e^{-t}\).)

*(Asymptotics in (2),(4)).* Write \(D(r):=r^{2\beta}+2r^\beta\cos(\pi\beta)+1\). Since \(D(r)=1+2\cos(\pi\beta)r^\beta+O(r^{2\beta})\) as \(r\downarrow0\) and \(r^{\beta-1}\) is locally integrable at \(0\), Watson's lemma gives, for \(I(t):=\int_0^\infty e^{-rt}r^{\beta-1}/D(r)\,dr\),
\[
I(t)=\Gamma(\beta)t^{-\beta}
-2\cos(\pi\beta)\,\Gamma(2\beta)t^{-2\beta}+O(t^{-3\beta}),
\qquad t\to\infty.
\tag{3.17}
\]
Using the reflection formula \(\Gamma(\beta)\Gamma(1-\beta)=\pi/\sin(\pi\beta)\), the leading coefficient is
\[
\frac{\sin(\pi\beta)}{\pi}\Gamma(\beta)=\frac{1}{\Gamma(1-\beta)}.
\]
For \(0<\beta<1\), this gives (3.10) with positive coefficient. For \(1<\beta<2\), \(\sin(\pi\beta)<0\), so the integral term has negative leading coefficient \(1/\Gamma(1-\beta)<0\), while the residue term is exponentially small because \(\cos(\pi/\beta)<0\) for \(1<\beta<2\). Hence (3.12) holds; continuity on \((0,\infty)\) and \(E_\beta(0)=1>0\) imply at least one positive zero. This proves Lemma 1. \(\square\)

### 3.3 Applying Lemma 1 to the modes

Parts (a) and (c) were proved in Section 3.1 (for (c), at \(\lambda_{\mathbf k}=0\) the Mittag–Leffler function equals \(1\) and \(C_k=0\), hence \(\mathbf v_{\mathbf k}=0\)).

For (b), when \(\lambda_{\mathbf k}>0\), put \(\beta=2\alpha\in(0,2]\), \(x=\lambda_{\mathbf k}t^{2\alpha}>0\). Lemma 1(1) with (3.8) gives positivity, strict increase in \(x\), and
\[
E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})
\sim \frac{1}{2\alpha}
\exp\!\Big((\lambda_{\mathbf k}t^{2\alpha})^{1/(2\alpha)}\Big)
=\frac{1}{2\alpha}\exp\!\big(\lambda_{\mathbf k}^{1/(2\alpha)}t\big),
\]
which is (2.5).

For (d), \(\lambda_{\mathbf k}<0\); with \(\mu_{\mathbf k}=\sqrt{-\lambda_{\mathbf k}}\) and \(\tau=\mu_{\mathbf k}^{1/\alpha}t\), one has
\[
E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})
=E_{2\alpha}(-\mu_{\mathbf k}^2t^{2\alpha})
=E_{2\alpha}(-\tau^{2\alpha}).
\]
Now apply Lemma 1 with \(\beta=2\alpha\in(0,2)\):
- for \(0<\alpha<\tfrac12\), \(0<\beta<1\): (3.9)–(3.10) give positivity, strict decrease in \(\tau\) and the tail \(1/(\Gamma(1-2\alpha)\tau^{2\alpha})\);
- for \(\alpha=\tfrac12\), \(\beta=1\): Lemma 1(3) gives \(E_1(-\tau)=e^{-\tau}=e^{-\mu_{\mathbf k}^2t}\);
- for \(\tfrac12<\alpha<1\), \(1<\beta<2\): (3.11)–(3.12) give a positive zero and eventual negativity, with tail coefficient \(1/\Gamma(1-2\alpha)<0\);
- for \(\alpha=1\), \(\beta=2\): Lemma 1(3) gives \(\cos\tau=\cos(\mu_{\mathbf k}t)\).

This proves (d). Finally, (e) follows by setting \(\alpha=1\), \(s=2\), and using \(E_2(\lambda t^2)=\cosh(\sqrt{\lambda}\,t)\) for \(\lambda>0\), \(E_2(0)=1\), and \(E_2(-\mu^2t^2)=\cos(\mu t)\) for \(\lambda=-\mu^2<0\). \(\square\)

### 3.4 Fourier synthesis, the homogeneous mode, and general initial velocity

For smooth mean-zero \(\delta\rho_0\), the mode formula (2.3) defines
\[
\delta\rho(x,t)=\sum_{\mathbf k\ne0}\delta_{\mathbf k}^0
E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})e^{i\mathbf k\cdot x},
\tag{3.18}
\]
and (2.4) defines \(\mathbf v(x,t)\) and \(\Phi(x,t)\) similarly. Since \(\delta\rho_0\in C^\infty\), its Fourier coefficients decay faster than any power of \(k\). For \(0<s\le2\) and large \(k\), \(\lambda_{\mathbf k}<0\) and \(E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})=E_{2\alpha}(-\mu_{\mathbf k}^2t^{2\alpha})\) is uniformly bounded for \(t\) in compact subsets of \((0,\infty)\) (for \(0<\beta\le1\), (3.9) gives this directly; for \(1<\beta<2\), (3.11) and the boundedness of the integral and the exponential pole term give it; at \(\beta=2\), \(|\cos t|\le1\)). Only finitely many modes have \(\lambda_{\mathbf k}>0\) (they lie in the finite set \(|\mathbf k|<k_*(s)\)), and each has exponential growth. Consequently (3.18) converges absolutely together with all spatial derivatives for every \(t\ge0\), and the companion velocity series converges for the same reason. For each finite \(t\), the sums satisfy (1.3)–(1.5) term by term; for \(t=0\) the initial data are (1.6). This gives the global smooth-in-space solution whose modes are Theorem 1. The uniqueness statement for modes upgrades to the Fourier-synthesised solution in the corresponding smooth class.

If the initial velocity is not zero, the same Laplace calculation gives, with \(\delta_{\mathbf k}^1:=-i\rho_0\,\mathbf k\cdot\mathbf v_{\mathbf k}(0)\),
\[
\delta_{\mathbf k}(t)
=\delta_{\mathbf k}^0 E_{2\alpha}(\lambda_{\mathbf k}t^{2\alpha})
+\delta_{\mathbf k}^1\,t^\alpha E_{2\alpha,\alpha+1}(\lambda_{\mathbf k}t^{2\alpha}),
\tag{3.19}
\]
while the threshold \(\lambda_{\mathbf k}=0\) is unchanged (and for \(\lambda_{\mathbf k}>0\) both terms have the same exponential rate \(\lambda_{\mathbf k}^{1/(2\alpha)}\) by (3.8')). We do not classify the stable-branch sign pattern for nonzero \(\delta_{\mathbf k}^1\); the theorem is stated for the cold initial condition \(\mathbf v(0)=0\).

The homogeneous \(\mathbf k=0\) density mode is conserved: its continuity equation is \({}^C D^\alpha\delta_0=0\), whose Caputo solution with \(\delta_0(0)=\delta_{0}^0\) is the constant \(\delta_0(t)=\delta_0^0\) (the unique solution in the standard Caputo class). There is no gravitational force from a homogeneous density perturbation because its potential gradient vanishes; this is the standard Jeans swindle. We have restricted to mean-zero perturbations in (1.6) so that \(\Phi\) is uniquely determined on the torus.

---

## 4. Verification

The script `verify.py` (saved output `verify_output.txt`) performs deterministic symbolic and high-precision checks. It runs 76 checks, all passing:

- **Symbolic.** SymPy solves the Laplace-transformed mode system and verifies exactly the formula \(\widetilde\delta_{\mathbf k}=\delta_{\mathbf k}^0 q^{2\alpha-1}/(q^{2\alpha}-\lambda_{\mathbf k})\) and the velocity transform (residuals identically zero); it verifies the threshold factorisation \(\lambda_{\mathbf k}=c_s^2k^{2-s}(K-k^s)\), the sign agreement with \(K-k^s\) for sample \((s,k)\), and the finite geometric-series identity behind the inverse Laplace pair.
- **Mittag–Leffler.** Using 70-digit mpmath arithmetic it checks the series against the Hankel contour representation at sample \((\beta,t)\) across all regimes, the identities \(E_1(-t)=e^{-t}\), \(E_2(-t^2)=\cos t\), the closed form \(E_{1/2}(x)=e^{x^2}\operatorname{erfc}(-x)\), the positive-axis asymptotic (ratio to \((1/\beta)e^{x^{1/\beta}}\) between \(1-10^{-6}\) and \(1+10^{-6}\) at \(x=50\) for tested \(\beta\)), positivity and strict decrease for \(0<\beta<1\), the sign change and negative tail for \(1<\beta<2\) (including the pole term being exponentially small against the negative integral at \(t=80\)), and the oscillatory non-decay at \(\beta=2\).
- **Jeans modes.** With \(G=1/\pi\), \(\rho_0=c_s=1\), it checks \(k_*(s)=4^{1/s}\) for \(s=\tfrac12,1,\tfrac32,2\) (values \(16,4,4^{2/3}\approx2.5198421,2\)), the zero of \(\lambda\) at \(k_*(s)\), the sign pattern on both sides, the sharp \(s\)-dependence at \(k=3\) (\(\lambda=3>0\) for \(s=1\) versus \(\lambda=-2.0717968<0\) for \(s=\tfrac32\)), the growth law \(\log E_{2\alpha}(\lambda t^{2\alpha})/t\to\lambda^{1/(2\alpha)}\) for \(\alpha=0.3,0.5,0.7,1\) at \(t=200\) (relative errors \(8.1\times10^{-3},4\times10^{-58},2.8\times10^{-3},4.9\times10^{-3}\)), and all stable-branch cases for the concrete mode \(s=\tfrac32,k=3,\lambda=-2.0717968\).
- **Termwise Caputo identities.** Direct numerical quadrature checks the Caputo power rule for sample powers; truncated termwise sums check the continuity and Euler Mittag–Leffler identities. The classical \(\alpha=1,s=2\) limit is checked against \(\cosh\) and \(\cos\).

The verification script is corroborating evidence, not a substitute for the analytic proof above.

---

## 5. Scope, limitations, and open points

- **Controlled linear static-background model.** This is the standard Newtonian Jeans problem (the subhorizon, nonrelativistic limit of cosmological perturbation theory) with a Caputo time derivative and a spectral fractional Poisson operator. We do **not** claim that the background is an expanding FLRW solution, nor that the fractional Poisson equation follows from a covariant action.
- **Fractional operator choices.** The time operator is specifically the left Caputo derivative anchored at \(t=0\), matching the archived fractional-GR convention; the spatial operator is the spectral fractional Laplacian \((-\Delta)^{s/2}\) on the flat three-torus with Fourier multiplier \(k^s\). Other definitions (Riesz restricted, variable order, right-sided, etc.) are not analysed.
- **Parameter range.** \(0<\alpha\le1\), \(0<s\le2\). Orders \(\alpha>1\), \(s>2\), nonlinear perturbations, mode coupling, and expanding backgrounds are outside this proof. The sign classification of the stable branch is stated for zero initial velocity; general initial velocity is captured by (3.19) only at the level of the exact solution and the instability threshold.
- **No literature-priority claim.** No priority audit is made. A web/arXiv search on “fractional Jeans instability” finds fractional-gravity (spatial) Jeans analyses; the present time-Caputo plus fractional-Poisson threshold theorem is derived and verified here independently and does not rely on those works.
- **Open points.** (i) Replace the static background with a fractional FLRW background and derive the corresponding growth equation and growth index; (ii) treat nonlinear fractional Euler–Poisson and the full relativistic fractional Boltzmann/Einstein hierarchy; (iii) extend the classification to $\alpha>1$ and to general initial velocity in the stable branch; (iv) determine sharp estimates for the first zero in the \(1/2<\alpha<1\) stable branch.

---

## 6. Relation to archived work

The archive contains no linear Jeans/growth-of-perturbations theorem; its cosmological results concern background FLRW dust models (`results/fractional_general_relativity_findings.tex`, Part IV, Theorem 6), tensor modes, lensing, GW memory, minisuperspace and focusing thresholds. From the archive we use only the standard left-Caputo convention \({}^C D_{0+}^{\alpha}\) (Part IV, §1.2) and the general Mittag–Leffler/Laplace methodology already employed there (e.g. Part II Jacobi and Part VII tensor modes). No archived statement is re-proved. The present theorem is a new narrow result in cosmological perturbations: an exact two-parameter fractional Jeans threshold and exact density-mode classification. Details of archived inputs versus new material are separated in `sources.md`.
