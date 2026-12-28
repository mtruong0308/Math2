# A generally covariant nonlocal quadratic tensor action with fractional TT reduction, an off-shell Bianchi identity, and a positive quadratic form

**Member:** m2 (swarm `smy567602`)  
**Direction:** d11 — P9 covariant nonlocal tensor action construction  
**Status:** one narrow complete construction with exact linearized spectrum and deterministic algebraic verification.

## 0. Scope and relation to prior material

Part VII and the open points of the fractional general-relativity volume ask whether a generally covariant nonlocal tensor action can have (a) a prescribed transverse–traceless (TT) reduction and (b) the off-shell Bianchi identity implied by diffeomorphism invariance. The archived Part IV proved a natural nonlocal second-Noether theorem but did not construct a nonlocal tensor action whose TT dispersion is fractional.

This note gives an explicit construction in **Riemannian signature on a compact four-manifold**. For every real fractional order $0<s<2$, the action built below from the Einstein tensor and a negative spectral power of the rough connection Laplacian is:

1. diffeomorphism invariant and nonlocal;
2. identically divergence-free off-shell by the second Noether identity, with an explicit linearized divergence-free field operator;
3. positive semidefinite in the quadratic expansion about flat space;
4. exact on TT Fourier modes, where the linearized field operator is $\frac c8(-\Delta)^s$;

so it supplies a covariant fractional TT operator of order $2s$, with no negative scalar-sector quadratic mode in the Euclidean quadratic action.

No Lorentzian causal propagation, full nonlinear solution theory, or physical replacement of general relativity is claimed. The scope is stated precisely in Section 6.

## 1. Geometrical setup and the action

Let $(\mathcal M,g)$ be a closed oriented smooth four-manifold with a Riemannian metric $g$. Denote by
\[
E_{\mu\nu}(g):=R_{\mu\nu}(g)-\frac12 R(g)\,g_{\mu\nu}
\tag{1}
\]
its Einstein tensor. Let
\[
P_g:=\nabla_g^*\nabla_g
\tag{2}
\]
be the rough connection Laplacian on the bundle $\operatorname{Sym}^2T^*\mathcal M$, acting on symmetric covariant two-tensors and defined nonnegatively on $L^2(\operatorname{Sym}^2T^*\mathcal M,dV_g)$. Let
\[
\Pi_g:L^2(\operatorname{Sym}^2T^*\mathcal M)\longrightarrow \ker P_g
\tag{3}
\]
be the orthogonal projection onto parallel symmetric tensors, and let $I-\Pi_g$ be the projection onto the orthogonal complement.

For $0<s<2$, define the bounded self-adjoint positively preserving operator
\[
K_{g,s}:=(I-\Pi_g)\,P_g^{\,s-2}\,(I-\Pi_g).
\tag{4}
\]
This is defined by the spectral theorem. Indeed, on the complement of $\ker P_g$ the compact resolvent gives a positive spectral gap, while $s-2\in(-2,0)$.

For a fixed constant $c>0$, define the nonlocal action
\[
\boxed{\displaystyle
\mathcal S_s[g]
   :=\frac{c}{4}\left\langle E(g),\,K_{g,s}E(g)\right\rangle_{L^2(g)}
   =\frac{c}{4}\int_{\mathcal M}
      \sqrt{g}\,E_{\mu\nu}(g)\,
      \bigl(K_{g,s}E(g)\bigr)^{\mu\nu}\,d^4x .
}
\tag{5}
\]
Here all contractions are with $g$, and $K_{g,s}$ acts on the symmetric covariant two-tensor $E(g)$. The constant $c>0$ is an overall normalization.

## 2. Main theorem

Take the background $(M,g_0)$ to be the flat four-torus $(\mathbb R/L\mathbb Z)^4$ with $g_0=\delta$ and periodic perturbations. For a Fourier mode of nonzero wave vector $k\in(2\pi/L)\mathbb Z^4\setminus\{0\}$, put
\[
p:=|k|^2>0,\qquad P_0:=-\partial_i\partial^i
\tag{6}
\]
with $P_0$ acting componentwise on tensors; its eigenvalue on the mode is $p$.

Let $\mathcal G$ denote the linearized Einstein tensor operator at $g_0$:
\[
\begin{aligned}
(\mathcal G h)_{\mu\nu}
={}&\frac12\left(
 \partial^\rho\partial_\mu h_{\rho\nu}
 +\partial^\rho\partial_\nu h_{\rho\mu}
 -\partial^2 h_{\mu\nu}
 -\partial_\mu\partial_\nu h^\rho{}_\rho
 \right)\\
&-\frac12\delta_{\mu\nu}\left(
 \partial^\rho\partial^\sigma h_{\rho\sigma}
 -\partial^2 h^\rho{}_\rho
 \right).
\end{aligned}
\tag{7}
\]

### Theorem 2.1 (covariant nonlocal action, TT reduction, and linearized Bianchi identity)

Let $0<s<2$ and $c>0$.

1. **Naturality and nonlocality.** The action (5) is invariant under every diffeomorphism $\varphi$:
   \[
   \mathcal S_s[\varphi^*g]=\mathcal S_s[g].
   \tag{8}
   \]
   Its multiplier $K_{g,s}$ is a pseudodifferential operator of order $2s-4$ on the tensor bundle and is nonlocal for every $s\in(0,2)$ (pseudodifferential order below $0$ for $s<2$; even at $s=1$ it is the inverse rough Laplacian, not a differential operator).

2. **Off-shell Bianchi identity.** Define the Euler tensor
   \[
   \mathcal T_{\mu\nu}(g):=-\frac{2}{\sqrt g}\frac{\delta\mathcal S_s}{\delta g^{\mu\nu}} .
   \tag{9}
   \]
   For every smooth Riemannian $g$ one has identically, without using any field equation,
   \[
   \boxed{\displaystyle \nabla_g^\mu\,\mathcal T_{\mu\nu}(g)=0 .}
   \tag{10}
   \]
   At quadratic order about $g_0$, the field operator is explicitly
   \[
   L^{(2)}_{\mu\nu}(h):=\frac{c}{2}\,
      \mathcal G_{\mu\nu}\!\left(K_{0,s}\,\mathcal G h\right),
   \qquad K_{0,s}=P_0^{s-2}\ \text{(on nonzero Fourier modes)},
   \tag{11}
   \]
   and it satisfies the off-shell identity
   \[
   \partial^\mu L^{(2)}_{\mu\nu}(h)=0
   \qquad\text{for every symmetric smooth }h .
   \tag{12}
   \]

3. **Exact TT reduction.** Decompose a Fourier mode along the unit direction $\hat k$. In the transverse-traceless subspace $\mathcal H_{\rm TT}$ (symmetric, transverse to $k$, trace-free; real dimension $5$),
   \[
   \mathcal G h=\frac{p}{2}\,h ,
   \qquad
   K_{0,s}\mathcal G h=\frac{p^{s-1}}{2}h .
   \tag{13}
   \]
   Consequently
   \[
   \boxed{\displaystyle
   L^{(2)}_{\rm TT}(h)=\frac{c}{8}\,p^s h=\frac{c}{8}\,(-\Delta)^s h ,
   \qquad
   \mathcal S^{(2)}[h]_{\rm TT}=\frac{c}{16}\,p^s\|h\|^2 .
   }
   \tag{14}
   \]
   Thus the linearized TT equation with a conserved TT source $J_{ij}$ is
   \[
   \frac{c}{8}\,P_0^s h_{ij}=J_{ij}\qquad (\text{TT sector}),
   \tag{15}
   \]
   a covariant fractional operator of order $2s$. At $s=1$ this is the ordinary massless second-order TT operator $ \frac c8(-\Delta)h_{ij}$.

4. **Scalar sector and positivity.** In the one-dimensional transverse scalar mode $h_{ij}=a\,\delta_{ij}$ ($i,j=1,2,3$ transverse to $k$, with $h_{4\mu}=0$),
   \[
   \mathcal G h=-p\,h ,
   \qquad
   L^{(2)}_{\rm S}(h)=\frac{c}{2}\,p^s h ,
   \qquad
   \mathcal S^{(2)}[h]_{\rm S}=\frac{c}{4}\,p^s\|h\|^2 .
   \tag{16}
   \]
   On the remaining four momentum-space directions $\mathcal G h=0$ (linearized gauge and zero modes). Hence, on the torus,
   \[
   \mathcal S^{(2)}[h]
     =\frac{c}{16}\sum_{k\ne0}\left[
          p^s\|h_{\rm TT}(k)\|^2
         +4p^s\|h_{\rm S}(k)\|^2
       \right]\ge0 ,
   \tag{17}
   \]
   with equality precisely on the kernel (gauge plus constant modes). In particular the Euclidean scalar conformal sector is **positive**, not negative. This is a direct consequence of the square structure $\mathcal G K\mathcal G$ with $K\ge0$.

## 3. Proofs

### 3.1 Naturality of the rough Laplacian and the action

For a diffeomorphism $\varphi:\mathcal M\to\mathcal M$, the Levi-Civita connection of $\varphi^*g$ is the pullback of the Levi-Civita connection of $g$, and the rough Laplacian satisfies
\[
P_{\varphi^*g}=(\varphi^{-1})^*P_g\,\varphi^*,
\qquad
\Pi_{\varphi^*g}=(\varphi^{-1})^*\Pi_g\,\varphi^* .
\tag{18}
\]
Indeed both are natural differential operators on the symmetric cotensor bundle, and functional calculus preserves intertwining. Therefore
\[
K_{\varphi^*g,s}=(\varphi^{-1})^*K_{g,s}\,\varphi^*,
\qquad
E(\varphi^*g)=\varphi^*E(g).
\tag{19}
\]
The $L^2$ pairing in (5) is invariant under pullback, which proves (8).

The rough Laplacian is an elliptic second-order operator. On the complement of its kernel, the spectral multiplier $\lambda\mapsto\lambda^{s-2}$ gives a classical pseudodifferential operator of order $2(s-2)=2s-4$. For $0<s<2$, this order is strictly negative (including $s=1$, where it is the negative-order inverse Laplacian), so $K_{g,s}$ is nonlocal.

### 3.2 The off-shell Bianchi identity

Because (5) is a scalar functional invariant under all diffeomorphisms of $\mathcal M$, the standard second Noether identity applies to its metric Euler tensor (9), giving
\[
\nabla^\mu\mathcal T_{\mu\nu}=0
\]
on every smooth metric, with no field equation imposed. This is the same Noether mechanism as in classical gravity; here the functional is nonlocal because $K_{g,s}$ is nonlocal, but diffeomorphism invariance only requires the scalar action to be natural, which was proved in Section 3.1. This proves (10).

For the linearized identity (12), note first that the linearized contracted Bianchi identity holds for every symmetric $h$, independently of the equations of motion:
\[
\partial^\mu\mathcal G_{\mu\nu}(h)=0 .
\tag{20}
\]
It follows immediately by contracting the Fourier-space expression (7), or by differentiating the linearization of $\nabla^\mu E_{\mu\nu}=0$. Since $K_{0,s}$ acts as a scalar Fourier multiplier on the flat torus, it commutes with the spatial derivative $\partial^\mu$. Applying the divergence to (11) gives
\[
\partial^\mu L^{(2)}_{\mu\nu}(h)
 =\frac c2\,\partial^\mu\mathcal G_{\mu\nu}(K_{0,s}\mathcal G h)
 =0 .
\tag{21}
\]
This proves (12).

### 3.3 Linearized Einstein tensor and mode eigenvalues

In Fourier space, replace every derivative by $ik_\mu$. Let the wave vector point in the fourth coordinate direction,
\[
k=(0,0,0,\kappa),\qquad p=\kappa^2.
\tag{22}
\]
The linearized tensor (7) depends only on the spatial $3\times3$ block of $h$ in the transverse subspace $k^\mu h_{\mu\nu}=0$: the divergence-free condition $k^\mu\mathcal G_{\mu\nu}=0$ forces the output components $\mathcal G_{4\nu}$ to vanish whenever $\kappa\ne0$.

There are two irreducible sectors under the little group $O(3)$ of rotations of the three spatial directions orthogonal to $k$:

#### (a) Transverse-traceless sector

Take $k^\mu h_{\mu\nu}=0$ and $h^\rho{}_\rho=0$. Then the divergence terms in the Ricci part of (7) vanish, and
\[
R^{(1)}_{\mu\nu}(h)=\frac12 p\,h_{\mu\nu},
\qquad
R^{(1)}=0,
\]
so
\[
\mathcal G h=\frac p2 h .
\tag{23}
\]
There are $5$ real components (symmetric traceless $3\times3$ matrices).

#### (b) Transverse scalar sector

Take the representative
\[
h_{ij}=a\,\delta_{ij}\quad(i,j=1,2,3),\qquad
h_{4\mu}=0,\qquad a\in\mathbb R.
\tag{24}
\]
Then $h^\rho{}_\rho=3a$ and $k^\mu h_{\mu\nu}=0$. Substitution into (7) gives
\[
(\mathcal G h)_{ij}=-p a\,\delta_{ij}=-p\,h_{ij},
\qquad
(\mathcal G h)_{4\mu}=0,
\qquad
(\mathcal G h)^\rho{}_\rho=-3pa.
\tag{25}
\]
Thus the scalar eigenvalue is $-p$. This sign is the usual Euclidean conformal-sector sign of the linearized Einstein tensor.

#### (c) Kernel

A pure linearized diffeomorphism
\[
h_{\mu\nu}=\partial_\mu\xi_\nu+\partial_\nu\xi_\mu
\]
gives $\mathcal G h=0$ by linearized diffeomorphism invariance, accounting for the remaining four real momentum-space components. Constant zero modes also satisfy $\mathcal G h=0$.

Now on every nonzero Fourier mode, $P_0$ has eigenvalue $p>0$ and $K_{0,s}$ has eigenvalue $p^{s-2}$. Substituting (23) into (11) yields
\[
L^{(2)}_{\rm TT}h
 =\frac c2\mathcal G\!\left(p^{s-2}\mathcal G h\right)
 =\frac c2\cdot \frac p2\cdot p^{s-2}\cdot \frac p2\,h
 =\frac c8\,p^s h ,
\]
which is (14). On the scalar mode (25),
\[
L^{(2)}_{\rm S}h
 =\frac c2(-p)\,p^{s-2}(-p)h
 =\frac c2\,p^s h ,
\]
which is (16).

Finally, because the quadratic form is
\[
\mathcal S^{(2)}[h]
 =\frac c4\langle h,\mathcal G K_{0,s}\mathcal G h\rangle,
\tag{26}
\]
the two eigenvalues of the symmetric operator $\mathcal G K_{0,s}\mathcal G$ are $p^s/4$ and $p^s$, both positive. Summing over modes gives (17). This proves all statements of Theorem 2.1.

### 3.4 Consistency at $s=1$

At $s=1$, $K_{g,1}$ is the inverse rough Laplacian on the complement of its kernel. On TT modes, (23) gives $\mathcal G h=(p/2)h$, and $K_0=p^{-1}$, so
\[
L^{(2)}_{\rm TT}=\frac c8 p\,h=\frac c8(-\Delta)h.
\]
This has exactly the massless second-order TT dispersion relation $p=0$ of linearized vacuum general relativity, with no extra pole. The construction therefore deforms the TT order continuously from $2s$ and reproduces the Einstein TT operator at $s=1$, while retaining the off-shell Bianchi identity for every $s$.

## 4. Explicit constants

The only numerical constants in the quadratic action and field equations are fixed by the definition (5):
\[
\begin{array}{c|c|c}
\text{sector} & \text{eigenvalue of }\mathcal G K_{0,s}\mathcal G & \text{Euler operator coefficient}\\ \hline
\text{TT (dim 5)} & p^s/4 & c/8\\
\text{scalar (dim 1)} & p^s & c/2\\
\text{gauge/zero (dim 4)} & 0 & 0 .
\end{array}
\]
The quadratic action coefficients for mode norm $\|h\|^2$ are $c/16$ in the TT sector and $c/4$ in the scalar sector. All signs are positive for $c>0$ and $p>0$.

## 5. Deterministic verification

`verify.py` uses SymPy and exact rational/symbolic algebra (with a few high-precision numerical checks) to verify:

1. the Fourier-space linearized Einstein tensor formula (7);
2. the off-shell divergence identity $\partial^\mu\mathcal G_{\mu\nu}(h)=0$ for arbitrary symmetric Fourier $h$;
3. the TT eigenvalue $\mathcal G h=(p/2)h$ and scalar eigenvalue $\mathcal G h=-p h$;
4. the exponent algebra $p\cdot p^{s-2}\cdot p=p^s$ and the exact coefficients $1/4,1,1/8,1/2$;
5. positivity of all nonzero eigenvalues for $c>0,p>0,0<s<2$;
6. the $s=1$ reduction to second-order TT dispersion and the gauge kernel $\mathcal G(\partial\xi+\partial\xi)=0$;
7. naturality identities at the symbolic level (commutation of functional calculus with pullback) and nonlocality order $2s-4<0$.

The saved output `verify_output.txt` ends with `ALL CHECKS PASSED`.

## 6. Scope, limitations, and what is not claimed

- **Riemannian compact setting.** The construction is given on closed Riemannian four-manifolds, with explicit Fourier calculations on the flat four-torus. No Lorentzian-signature causal kernel or initial-value well-posedness is claimed.
- **Quadratic TT reduction only.** The full nonlinear action (5) is defined and generally covariant, and its off-shell Noether identity is exact. Its full nonlinear Euler equations are not solved, and no nonlinear stability or uniqueness theorem is claimed.
- **Nonlocal operator definition.** On compact manifolds, $P_g^{s-2}$ is defined by the spectral theorem after removing the kernel of the rough Laplacian. On noncompact or Lorentzian backgrounds a different pseudodifferential/retarded definition would be required.
- **No claim of a new Noether theorem.** The off-shell identity uses the classical second Noether theorem for diffeomorphism-invariant scalar actions. The new content is the explicit nonlocal tensor action, its exact TT reduction and its positive quadratic scalar sector.
- **No physical or priority claim.** This is a mathematically controlled construction; it does not assert that the action describes nature or that the result is new in the physics literature.
- **Gauge/zero modes.** Constant and pure-gauge modes are annihilated by $\mathcal G$ and therefore lie in the kernel of the quadratic operator; their nonlinear treatment is outside this narrow result.
