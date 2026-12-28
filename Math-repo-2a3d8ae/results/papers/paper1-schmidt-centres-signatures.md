# Braid Schmidt spectra, centre signatures and anomaly invariants of modular tensor categories

M. Truong

## Abstract

We collect results on the interface between modular tensor categories (UMTCs), their braid-group representations, and $\mathbb Z_2^T$ structures on their centres. On the braid side: the braid action of $\mathcal C$ and of $\mathcal C^{\mathrm{rev}}$ on fusion spaces is related by the generator-inversion automorphism $\iota$, in a gauge-free groupoid form, so all Schmidt-spectral statistics of braid orbits are reversal-invariant; the metaplectic families are exactly solvable (Weil normal form, projective image $PSL(2,\mathbb Z/N)$, vacuum orbit $\mathbb P^1(\mathbb Z/N)$, quantised Schmidt spectra (values $1/Q$ and $2/Q$) with a gap $1/N$; the generating pair is universal in $\mathrm{SL}(2,\mathbb Z/N)$, the shells of $\mathrm{PSL}(2,\mathbb Z)$ grow as $3\cdot2^d$, and the six-anyon sector has flat $3|3$ spectra with computed multiplicities); the opposite extremes are density (Fibonacci $B_4$) and Clifford quantisation (Ising). On the categorical side: a $\mathbb Z_2^T$ structure gives fixed-tuple Hermitian signatures $(p,q)$ with $p-q=\operatorname{Tr}U$; centre factor swaps give $(M(M+1)/2,M(M-1)/2)$; Kramers and weighted anomaly signatures are described, including the theorem that the weight $d_a^2$ is not the anomaly and a non-quantisation theorem for $\mathrm{SO}(p)_2$; all $\mathbb Z_2^T$ structures on pointed centres are classified (the signature multiset depends only on $|K_\sigma|$), odd order is blind to chirality, and non-pointed centres admit exotic structures. An addendum records later results: centre blindness to chirality between $\mathcal D\boxtimes\mathcal D$ and $\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$, $\operatorname{BrPic}(\mathrm{Ising}_\nu)=\operatorname{BrPic}(\mathrm{Fib})=1$, and $|\operatorname{Aut}^\otimes(\mathrm{Ising}^{\boxtimes2})|=16$.

## 1. Introduction

A unitary modular tensor category $\mathcal C$ carries braid-group representations on its fusion spaces $V_{\mathbf a}=\operatorname{Hom}_{\mathcal C}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$, and every state $\rho(\beta)|0\rangle$ produced by a braid word $\beta\in B_n$ has a Schmidt spectrum across any cut of the strands. Two kinds of questions arise. On the quantum-information side: what can Schmidt spectra of braid-generated states reveal about categorical reality (the passage from $\mathcal C$ to its reverse $\mathcal C^{\mathrm{rev}}$) and chirality, and what can quantum singular-value algorithms (QSVD/QSVT) extract from them? On the categorical side: a $\mathbb Z_2^T$ structure $(\sigma,\alpha)$ on a UMTC — an anti-braided autoequivalence $\sigma$ with $\sigma^2\cong\mathrm{id}$ and coherence $\alpha$ — induces on every fixed-tuple fusion space $V=\operatorname{Hom}(\mathbf 1,X_1\otimes\cdots\otimes X_n)$ a unitary involution $U$; averaging the positive form to $[v,w]_\sigma=\langle v,Uw\rangle$ produces a Hermitian signature $(p,q)$ with $p+q=\dim V$ and $p-q=\operatorname{Tr}U$. These signatures are computable invariants of the categorical data (fusion rules, twists, Frobenius–Schur indicators), and we ask which of them are complete, which are blind to chirality, and which are realised by the various $\mathbb Z_2^T$ structures on a centre.

The paper has two halves. Sections 2–2.6 concern the braid side: reversal invariance and its limits, the exactly solvable metaplectic family, the density and Clifford extremes, the power and limits of QSVD/QSVT, and the word-length geometry of the metaplectic braid group. Sections 3–5 concern the categorical side: fixed-tuple signatures from centre factor swaps, Kramers and anomaly signatures with their weights, and the classification of all $\mathbb Z_2^T$ structures on centres of pointed categories. An addendum (§6) records follow-up results on chirality blindness and rigidity in the non-pointed sector; §7 lists open problems and §8 concludes.

**Main results.**

* **Reversal invariance (§2.2).** Passing to the reverse category $\mathcal C^{\mathrm{rev}}$ replaces each braid word $\beta$ by $\iota(\beta)$ (all generators inverted). In the gauge-free groupoid form the orbits of a state and every length-filtered Schmidt-spectrum multiset agree (Theorem 2.1); the earlier fixed-gauge failure is a gauge artefact. A mixed-tuple fixed-word example in $D(S_3)$ shows that individual fixed states (for instance the superposition $v_6+v_7$) can still have spectra that differ between $\mathcal C$ and $\mathcal C^{\mathrm{rev}}$ (Proposition 2.2), and doubling is invisible to all Schmidt-spectral statistics (Theorem 2.3).

* **Metaplectic family (§2.3).** For $\mathcal M(p;r,\kappa,\lambda)$ with $N=2p+1$ odd, the braid generators have a Weil normal form (Theorem 2.4), the projective image is $PSL(2,\mathbb Z/N)$ (Theorem 2.5), the vacuum orbit is in bijection with $\mathbb P^1(\mathbb Z/N)$, and the Schmidt spectra take the values $1/Q$ and $2/Q$ on their support with a quantised gap $1/N$ (Theorem 2.6).

* **Extremes and algorithms (§2.4–2.5).** Fibonacci $B_4$ is dense in $PU(2)$ with gap infimum $0$ (Theorem 2.7), while Ising $B_4,B_6$ are finite Clifford groups (Theorem 2.8). Additive-error QSVD separates only coarsely separated spectra; a higher Gauss-sum gap lemma gives an $\Omega(2^{n/2})$ amplitude-estimation lower bound; and the Wang–Levin indicator of $\mathrm{SO}(p)_2$ is never $\pm1$ on this family (non-quantisation).

* **Word-length balls and six-anyon states (§2.6).** The projective braid generators are universal in $\mathrm{SL}(2,\mathbb Z/N)$ (Theorem 2.9), the shells of $\mathrm{PSL}(2,\mathbb Z)$ grow as $3\cdot2^d$ (Theorem 2.10), finite quotients are censused for $N\le120$ (Proposition 2.11), and the six-anyon sector $\psi_+^{\otimes6}$ has flat $3|3$ spectra with multiplicities computed for $N\le9$ (Theorem 2.12); the fidelity of type-$Q=N$ orbit states to the vacuum is $1/N$ (Proposition 2.13).

* **Fixed-tuple signatures (§3).** For every product-form factor swap $\sigma_g$ on $Z(\mathcal C)$ the signature is $(M(M+1)/2,M(M-1)/2)$ with $M=\dim\operatorname{Hom}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$ (Theorem 3.1). It is determined by $M$ alone and detects neither chirality nor Frobenius–Schur indicators; the coherence $\alpha$ does not change $U$.

* **Anomaly signatures (§4).** The Kramers signature has $p-q=\sum_{a\in K}\theta_a\eta_a$ (Theorem 4.1); weights $1$, $d_a$ and $d_a^2$ give different signatures, and $d_a^2$ is not the anomaly (Theorems 4.2–4.3, certified on 16 doubles); the metaplectic Wang–Levin indicator is never $\pm1$ (Theorem 4.4).

* **All structures on centres (§5).** Anti-braided autoequivalences form the coset $\operatorname{BrPic}(\mathcal C)\cdot\tau_0$ (Proposition 5.1); on pointed centres the fixed-tuple signature multiset depends only on $|K_\sigma|$ (Theorem 5.2), odd order is blind to chirality (Theorem 5.3), and the $2$-primary census is exact (Theorem 5.4). The centre $Z(D(A_4))$ produces a signature whose dimension is a genuine fusion multiplicity.

* **Addendum (§6).** The centres of $\mathcal D\boxtimes\mathcal D$ and $\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$ are isomorphic, so centre signatures do not detect chirality in the non-pointed sector (Theorem A); $\operatorname{BrPic}(\mathrm{Ising}_\nu)=\operatorname{BrPic}(\mathrm{Fib})=1$ (Theorem B); exotic non-pointed structures exist (Theorem C); $|\operatorname{Aut}^\otimes(\mathrm{Ising}^{\boxtimes2})|=16$ (Theorem D).

*Conventions.* $\mathcal C$ is a UMTC; $Z(\mathcal C)\cong\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ with factor swap $\tau_0(a,b)=(b,a)$; $d_a$ are quantum dimensions, $\theta_a$ twists, $\nu_a$ Frobenius–Schur indicators; $\mathbf a$ is a tuple of simples and $V_{\mathbf a}=\operatorname{Hom}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$. References of the form "§k" point to the source document `results/​reality-quantum-connections.md`.

## 2. Braid-generated states and Schmidt spectra

### 2.1 Setup

Let $\mathcal C$ be a unitary modular tensor category (UMTC), $\mathbf a=(a_1,\dots,a_n)$ a tuple of simple objects and
$$V_{\mathbf a}=\operatorname{Hom}_{\mathcal C}(\mathbf 1,a_1\otimes\cdots\otimes a_n).$$
We use the standard braid representation $\rho_{\mathcal C,\mathbf a}\colon B_n\to U(V_{\mathbf a})$, $s_i\mapsto$ braiding of the $i$-th and $(i+1)$-st factors. The reverse category $\mathcal C^{\mathrm{rev}}$ has the same fusion rules and $R$-matrices $c^{\mathrm{rev}}_{a,b}=c^{-1}_{b,a}$. For a bipartition of the $n$ strands (in the metaplectic analysis, the $2|2$ cut of $n=4$) a state $\psi\in V_{\mathbf a}$ has a Schmidt spectrum (squared coefficients $\lambda\in[0,1]$, $\sum\lambda=1$).

Two global questions motivated the analysis:

* **Q1.** Is there a categorical invariant (reality/chirality, Frobenius–Schur indicator, twist) that is determined by, or determines, a Schmidt-spectral property of braid-generated states?

* **Q2.** Can QSVD/QSVT-type algorithms extract such an invariant faster than exact classical algebra?

![A four-strand braid word $\beta\in B_4$ acting on the fusion space $V_{\mathbf a}=\operatorname{Hom}(\mathbf 1,a_1\otimes a_2\otimes a_3\otimes a_4)$. The dashed line is the $2|2$ cut defining the Schmidt spectrum; the automorphism $\iota$ inverts every generator and leaves the length filtering invariant (Theorem 2.1).](figs/p1_fig1_braid_cut.pdf){width=78%}

### 2.2 Reversal invariance and no-go statements

**Theorem 2.1 (gauge-free reversal invariance; §17 Theorem 1).** *For a braided fusion category $\mathcal C$, a tuple $\mathbf a$ and $\psi\in V_{\mathbf a}$, in the canonical braid action groupoid on $\bigsqcup_{\pi\in S_n}V_{\pi\cdot\mathbf a}$ one has*
$$\rho_{\mathcal C^{\mathrm{rev}},\mathbf a}(\beta)=\rho_{\mathcal C,\mathbf a}(\iota(\beta)),\qquad \iota(s_i)=s_i^{-1},$$
*for every braid word $\beta$.* Since $\iota$ is a length- and permutation-preserving automorphism of $B_n$, the orbits of $|\psi\rangle$ in $\mathcal C$ and in $\mathcal C^{\mathrm{rev}}$ are identical subsets, and every length-filtered Schmidt-spectrum multiset over the orbit agrees.

**Proof.** Let $\mathbf b=(b_1,\dots,b_n)$ be an ordering $\mathbf b=\pi\cdot\mathbf a$ of the
  tuple. The braid action groupoid $\mathcal S_n\ltimes B_n$ has objects the orderings
  $\pi\cdot\mathbf a$; for each braid word $\beta$ and object $\mathbf b$ it has a morphism
  $(\beta,\mathbf b)\colon \mathbf b\to\beta\cdot\mathbf b$ given by a morphism in $\mathcal C$
  from $b_1\otimes\cdots\otimes b_n$ to $(\beta\cdot\mathbf b)_1\otimes\cdots\otimes(\beta\cdot\mathbf b)_n$.
  Composition is $(\beta',\beta\cdot\mathbf b)\circ(\beta,\mathbf b)=(\beta'\beta,\mathbf b)$,
  and the generator morphism is $(\mathbf s_i,\mathbf b)\mapsto c_{b_i,b_{i+1}}$ (coherence of
  the braiding, i.e. the hexagon equations, makes this a well-defined groupoid action of $B_n$).
  Let $\rho_{\mathcal C,\mathbf b}(\beta)\colon V_{\mathbf b}\to V_{\beta\cdot\mathbf b}$ be
  the image of $(\beta,\mathbf b)$ under the functor to vector spaces,
  $V_{\mathbf b}=\operatorname{Hom}_{\mathcal C}(\mathbf 1,b_1\otimes\cdots\otimes b_n)$.

  In $\mathcal C^{\mathrm{rev}}$ the braiding is $c^{\mathrm{rev}}_{X,Y}=c_{Y,X}^{-1}$, so for a
  single generator
  $$\rho_{\mathcal C^{\mathrm{rev}},\mathbf b}(s_i)=c^{\mathrm{rev}}_{b_i,b_{i+1}}=c_{b_{i+1},b_i}^{-1}.$$
  On the other hand, the groupoid morphism $(s_i^{-1},\mathbf b)\colon\mathbf b\to s_i\cdot\mathbf b$
  is by definition the inverse of $(s_i,s_i\cdot\mathbf b)\colon s_i\cdot\mathbf b\to\mathbf b$;
  since $(s_i,s_i\cdot\mathbf b)=c_{(s_i\cdot\mathbf b)_i,(s_i\cdot\mathbf b)_{i+1}}=c_{b_{i+1},b_i}$,
  we obtain
  $$\rho_{\mathcal C,\mathbf b}(s_i^{-1})=c_{b_{i+1},b_i}^{-1}=\rho_{\mathcal C^{\mathrm{rev}},\mathbf b}(s_i).$$
  Both $\beta\mapsto\rho_{\mathcal C^{\mathrm{rev}},\mathbf b}(\beta)$ and
  $\beta\mapsto\rho_{\mathcal C,\mathbf b}(\iota(\beta))$ are functorial under concatenation of
  words (with the changing base point), and $\iota\colon B_n\to B_n$, $s_i\mapsto s_i^{-1}$, is a
  group automorphism: inverting both sides of $s_is_{i+1}s_i=s_{i+1}s_is_{i+1}$ gives
  $s_i^{-1}s_{i+1}^{-1}s_i^{-1}=s_{i+1}^{-1}s_i^{-1}s_{i+1}^{-1}$, the braid relation for the
  inverted generators, and $\iota^2=\mathrm{id}$. Induction on the word length therefore gives
  $$\rho_{\mathcal C^{\mathrm{rev}},\mathbf a}(\beta)=\rho_{\mathcal C,\mathbf a}(\iota(\beta))\qquad\text{for all }\beta\in B_n.$$
  Because $s_i$ and $s_i^{-1}$ induce the same transposition of the $i$-th and $(i+1)$-st tensor
  factors, $\iota(\beta)\cdot\mathbf a=\beta\cdot\mathbf a$; thus both sides are morphisms into
  the same space $V_{\beta\cdot\mathbf a}$, and the identity holds on every vector
  $\psi\in V_{\mathbf a}$. Consequently the two orbits coincide as subsets of
  $\bigsqcup_{\pi\in S_n}V_{\pi\cdot\mathbf a}$:
  $$\bigl\{\rho_{\mathcal C^{\mathrm{rev}},\mathbf a}(\beta)\psi:\beta\in B_n\bigr\}
    =\bigl\{\rho_{\mathcal C,\mathbf a}(\beta')\psi:\beta'\in B_n\bigr\},$$
  since $\mathcal C$ and $\mathcal C^{\mathrm{rev}}$ have the same underlying monoidal category,
  associators and Hom spaces. Finally $\iota$ preserves the generating set and hence the word
  length, and $\iota^{-1}=\iota$, so $\iota$ maps the ball $\{|\beta|\le L\}$ bijectively onto
  itself; therefore every length-filtered multiset of Schmidt spectra over the orbit (for any
  fixed bipartition of the strands) agrees between $\mathcal C$ and $\mathcal C^{\mathrm{rev}}$.
  $\square$

The hypothesis $R^{a_i a_{i+1}}_c=R^{a_{i+1}a_i}_c$ of the earlier fixed-gauge version (§9.1 Theorem A) is not needed; the Proposition A2 failure recorded in §9.1 is an artefact of conflating $V_{XYZ}$ and $V_{YXZ}$.

**Proposition 2.2 (fixed-word mixed-tuple detection in $D(S_3)$; §17 Prop. 2).** *With $A=(e,\mathrm{std})$, $B=((12),\mathrm{triv})$, $C=((123),\mathrm{triv})$, the tuple $\mathbf a=(A,B,B,C)$ has $\dim V_{\mathbf a}=2$ and Gram matrix $\mathrm{diag}(6,8)$. For $|\psi_0\rangle=v_6+v_7$ the middle generator $s_2$ acts by*
$$M_{\mathcal C}=\begin{pmatrix}-\tfrac12&1\\[2pt]-\tfrac34&-\tfrac12\end{pmatrix},\qquad M_{\mathcal C^{\mathrm{rev}}}=M_{\mathcal C}^{-1},$$
*and the $2|2$ Schmidt spectra are*
$$\operatorname{Spec}_{\mathcal C}(s_2|\psi_0\rangle)=\Bigl(\bigl(\tfrac{25}{84}\bigr)^{\times3},\bigl(\tfrac1{28}\bigr)^{\times3}\Bigr),\qquad
\operatorname{Spec}_{\mathcal C^{\mathrm{rev}}}(s_2|\psi_0\rangle)=\Bigl(\bigl(\tfrac9{28}\bigr)^{\times3},\bigl(\tfrac1{84}\bigr)^{\times3}\Bigr),$$
*of ratios $25/3$ versus $27$; individual basis vectors give equal spectra in both categories.* By Theorem 2.1 this is not an orbit invariant ($s_2^{-1}$ lies in the $\mathcal C$-orbit).

**Proof.** (a) *Exact model and certified data.* Use the Drinfeld double $D(S_3)=\mathbb C^{S_3}\rtimes\mathbb C[S_3]$
  with the standard braiding $c(v_x\otimes w)=\sum_{x\in G}(x\cdot w)\otimes v_x$ for homogeneous
  $v_x$ of degree $x$. Simple objects are pairs $(C,\pi)$ (a conjugacy class $C$ and an irreducible
  representation $\pi$ of its centralizer); the eight simples are labelled $0,\dots,7$ with
  $0=(e,\mathrm{triv})$, $1=(e,\mathrm{sign})$, $2=(e,\mathrm{std})$,
  $3=((123),\mathrm{triv})$, $4=((123),\omega)$, $5=((123),\omega^2)$,
  $6=((12),\mathrm{triv})$, $7=((12),\mathrm{sign})$, of dimensions $1,1,2,2,2,2,3,3$ and twists
  $1,1,1,1,\omega,\omega^2,1,-1$ ($\omega=e^{2\pi i/3}$). The certificate
  `ds3_certificate.py` (exact arithmetic in $\mathbb Q(\zeta_{12})$, rerun in `checks/ds3/`)
  constructs the fusion, $R$- and $F$-data and verifies exactly:

  - for $\mathbf a=(A,B,B,C)=(2,6,6,3)$ with $A=(e,\mathrm{std})$, $B=((12),\mathrm{triv})$,
    $C=((123),\mathrm{triv})$: $\dim V_{\mathbf a}=2$; the left-comb fusion-tree basis is
    $\{v_6,v_7\}$, indexed by the intermediate channels $B$ and $\widetilde B=((12),\mathrm{sign})$
    in $A\otimes B$; its Gram matrix in the standard orthonormal tensor basis of
    $(A\otimes B)\otimes(B\otimes C)$ is $G=\operatorname{diag}(6,8)$ (i.e. $\|v_6\|^2=6$,
    $\|v_7\|^2=8$, $\langle v_6,v_7\rangle=0$);

  - the middle generator $s_2$ ($0$-indexed $i=1$; it swaps the two equal $B$-labels and is
    therefore an endomorphism of $V_{\mathbf a}$) acts in the basis $(v_6,v_7)$ by
    $$M_{\mathcal C}=\begin{pmatrix}-\tfrac12&1\\[2pt]-\tfrac34&-\tfrac12\end{pmatrix},\qquad
      M_{\mathcal C^{\mathrm{rev}}}=\begin{pmatrix}-\tfrac12&-1\\[2pt]\tfrac34&-\tfrac12\end{pmatrix}
      =M_{\mathcal C}^{-1}=M_{\mathcal C}^{\,2},$$
    with $M_{\mathcal C}^3=I_2$ (characteristic polynomial $x^2+x+1$);

  - across the $2|2$ cut, the reduced density matrices of the two basis vectors satisfy
    $\operatorname{Tr}_{B}|v_6\rangle\langle v_6|=2P_6$ and
    $\operatorname{Tr}_{B}|v_7\rangle\langle v_7|=\tfrac83P_7$, where $P_6,P_7$ are orthogonal
    rank-$3$ projectors ($P_6^2=P_6$, $P_7^2=P_7$, $P_6P_7=0$, $\operatorname{tr}P_6=\operatorname{tr}P_7=3$).
    Equivalently, the two $6\times 6$ coefficient matrices $A_6,A_7$ of $v_6,v_7$ in the ambient
    tensor product have ranks $3,3$ and $A_6A_6^\dagger=2P_6$, $A_7A_7^\dagger=\tfrac83P_7$
    (direct check in `checks/​ds3/​schmidt_​struct.py`).

  (b) *Schmidt spectrum of a general vector.* For $\psi=a v_6+b v_7\in V_{\mathbf a}$ the
  reduced density matrix across $2|2$ is
  $$\rho_\psi=\frac{2|a|^2P_6+\tfrac83|b|^2P_7}{6|a|^2+8|b|^2},$$
  because the two fusion-channel blocks are orthogonal ($P_6P_7=0$). Hence the Schmidt spectrum
  of $\psi$ consists of three copies of $2|a|^2/N_\psi$ and three copies of
  $\tfrac83|b|^2/N_\psi$, where $N_\psi=6|a|^2+8|b|^2$.

  (c) *The two stated spectra.* For $\psi_0=v_6+v_7$ ($a=b=1$):
  $$M_{\mathcal C}\binom11=\binom{\tfrac12}{-\tfrac54},$$
  so $s_2\psi_0=\tfrac12v_6-\tfrac54v_7$ with $N=6\cdot\tfrac14+8\cdot\tfrac{25}{16}=14$. The
  spectrum is three copies of $2\cdot\tfrac14/14=\tfrac1{28}$ and three copies of
  $\tfrac83\cdot\tfrac{25}{16}/14=\tfrac{25}{84}$; the ratio is $\tfrac{25}{84}/\tfrac1{28}=\tfrac{25}{3}$.
  Similarly
  $$M_{\mathcal C^{\mathrm{rev}}}\binom11=\binom{-\tfrac32}{\tfrac14},$$
  so $s_2\psi_0=-\tfrac32v_6+\tfrac14v_7$ with $N=6\cdot\tfrac94+8\cdot\tfrac1{16}=14$; the
  spectrum is three copies of $2\cdot\tfrac94/14=\tfrac9{28}$ and three copies of
  $\tfrac83\cdot\tfrac1{16}/14=\tfrac1{84}$; the ratio is $\tfrac9{28}/\tfrac1{84}=27$.
  This proves the displayed spectra exactly. For comparison, on each individual basis vector
  $M_{\mathcal C}v_6=-\tfrac12v_6-\tfrac34v_7$ (norm squared $6$) and
  $M_{\mathcal C}v_7=v_6-\tfrac12v_7$ (norm squared $8$) both give the spectrum
  $(\tfrac14^{\times3},\tfrac1{12}^{\times3})$, and the certificate verifies that
  $M_{\mathcal C^{\mathrm{rev}}}$ gives the same for both vectors.

  (d) *Orbit interpretation.* By Theorem 2.1, $s_2$ in $\mathcal C^{\mathrm{rev}}$ evaluates to
  the inverse groupoid morphism, which is the word $s_2^{-1}$ in $\mathcal C$ (also of length
  $1$); hence the $\mathcal C$-orbit contains both spectra and the fixed-word separation is not
  an orbit invariant. The category $D(S_3)$ is real (as stated in the source report), so this
  is reversal asymmetry of the mixed tuple, not chirality of the category. $\square$

**Theorem 2.3 (doubling no-go; §9.1 Theorem B).** *For every UMTC and tuple, $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ with $(\mathbf a,1,\dots,1)$ has the same braid matrices as $\mathcal C$ with $\mathbf a$.* Reality is therefore invisible to all Schmidt-spectral statistics of the doubled tuple.

**Proof.** Let $\mathcal C$ be a UMTC and $\mathbf a=(a_1,\dots,a_n)$. In
  $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ the braiding is
  $c_{(X,Y),(X',Y')}=c_{X,X'}\otimes c^{\mathrm{rev}}_{Y,Y'}$ and the associators are
  $F^{(c,d)}_{(a,b),(a',b'),(a'',b'')}=F^c_{aa'a''}\otimes F^d_{bb'b''}$. For the tuple
  $\widetilde{\mathbf a}=((a_1,1),\dots,(a_n,1))$ all second components are the unit $1$. Since
  $c^{\mathrm{rev}}_{1,1}=c_{1,1}^{-1}=\mathrm{id}_1$ and $F^1_{111}=1$ (the space
  $\operatorname{Hom}(\mathbf 1,\mathbf 1\otimes\mathbf 1\otimes\mathbf 1)$ is
  one-dimensional), every braid generator acts by
  $$\rho_{\mathcal C\boxtimes\mathcal C^{\mathrm{rev}},\widetilde{\mathbf a}}(s_i)
    =c_{a_i,a_{i+1}}\otimes\mathrm{id}_{\operatorname{Hom}(\mathbf 1,\mathbf 1)}
    =\rho_{\mathcal C,\mathbf a}(s_i)\otimes 1$$
  under the canonical identification
  $V_{\widetilde{\mathbf a}}
    =\operatorname{Hom}_{\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}}(\mathbf 1,\textstyle\bigotimes_j(a_j,1))
    \cong\operatorname{Hom}_{\mathcal C}(\mathbf 1,a_1\otimes\cdots\otimes a_n)\otimes
      \operatorname{Hom}_{\mathcal C^{\mathrm{rev}}}(\mathbf 1,\mathbf 1^{\otimes n})
    \cong V_{\mathbf a}\otimes\mathbb C=V_{\mathbf a}$.
  Equivalently, the $R$-symbols and $F$-symbols of the pair reduce to those of $\mathcal C$:
  $R^{(c,1)}_{(a,1),(a',1)}=R^c_{aa'}\cdot R^1_{11}=R^c_{aa'}$ and
  $F^{(c,1)}_{(a,1),(a',1),(a'',1)}=F^c_{aa'a''}\otimes F^1_{111}=F^c_{aa'a''}$ in a standard
  gauge. By induction on word length,
  $\rho_{\mathcal C\boxtimes\mathcal C^{\mathrm{rev}},\widetilde{\mathbf a}}(\beta)
    =\rho_{\mathcal C,\mathbf a}(\beta)\otimes 1$
  for every $\beta\in B_n$. Since the extra tensor factor is one-dimensional, every Schmidt
  spectrum (for every word, every cut, every length bound) is identical for $(\mathcal C,\mathbf a)$
  and $(\mathcal C\boxtimes\mathcal C^{\mathrm{rev}},\widetilde{\mathbf a})$.

  *Reality of the double.* Let $S\colon\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}\to
  (\mathcal C\boxtimes\mathcal C^{\mathrm{rev}})^{\mathrm{rev}}$ be the factor swap
  $S(X,Y)=(Y,X)$. The braiding of $(\mathcal C\boxtimes\mathcal C^{\mathrm{rev}})^{\mathrm{rev}}$
  is
  $$c^{\mathrm{rev}}_{(X,Y),(X',Y')}
    =\bigl(c_{(X',Y'),(X,Y)}\bigr)^{-1}
    =\bigl(c_{X',X}\otimes c^{\mathrm{rev}}_{Y',Y}\bigr)^{-1}
    =c_{X',X}^{-1}\otimes c_{Y,Y'},$$
  while in $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ the braiding of
  $S(X,Y)=(Y,X)$ and $S(X',Y')=(Y',X')$ is
  $c_{Y,Y'}\otimes c^{\mathrm{rev}}_{X,X'}=c_{Y,Y'}\otimes c_{X',X}^{-1}$; these agree up to
  the canonical symmetry of the Deligne product. Hence $S$ is a braided equivalence, i.e.
  $\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ is real. $\square$

### 2.3 The metaplectic family

Let $\mathcal M(p;r,\kappa,\lambda)$ be the Ardonne–Finch–Titsworth metaplectic categories, $N=2p+1$ odd, and $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})$ ($\dim V=p+1$), with the $2|2$ cut.

**Theorem 2.4 (Weil normal form; §22 Theorem 1).** *With $\zeta_0=R^{\psi_+\psi_+}_{\mathbf 1}$ (the $\lambda$-dependent vacuum $R$-symbol), $a\equiv \lambda r/4$, $c\equiv(r+N)/2\pmod N$:*
$$\rho(s_1)=\rho(s_3)=\zeta_0 T_a,\qquad \rho(s_2)=\zeta_0 S_c T_a S_c^{-1},\qquad H=\kappa S_c,$$
*where $T_b=\operatorname{diag}(w^{bi^2})$, $w=e^{2\pi i/N}$, and $(S_c)_{ij}=\frac{2}{\sqrt N}\cos(2\pi cij/N)$ ($i,j\ge1$), $(S_c)_{00}=N^{-1/2}$, $(S_c)_{0j}=\sqrt{2/N}$.*

**Proof.** Let $N=2p+1$ and let $\mathcal M(p;r,\kappa,\lambda)$ be the AFT metaplectic
  category with simples $\mathbf 1,\epsilon,\phi_1,\dots,\phi_p,\psi_+,\psi_-$, quantum
  dimensions $1,1,2,\dots,2,\sqrt N,\sqrt N$ and fusion rules as in Ardonne–Finch–Titsworth
  [arXiv:1608.03762]; in particular
  $\psi_+\otimes\psi_+=\mathbf 1\oplus\bigoplus_{j=1}^p\phi_j$, so
  $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})$ has dimension $p+1$ with left-comb basis
  $e_0,\dots,e_p$ indexed by the intermediate channels $c_0=\mathbf 1$, $c_i=\phi_i$
  ($1\le i\le p$). The AFT $F$- and $R$-symbols used are (shown for $\lambda=+1$; for $\lambda=-1$ the AFT convention replaces the $R$-symbols by their inverses $R^{-1}=\bar R$, equivalently $h_a\mapsto -h_a=\lambda h_a$, while all $F$-matrices are real):
  $$h_{\mathbf 1}=0,\qquad h_{\phi_i}=\frac{r\,i(N-i)}{2N},\qquad
    h_{\psi_+}=\frac{r(p+\kappa s_p-\chi_N(r)+2)}8,$$
  where $s_p=-(-1)^{p(p+1)/2}$ and $\chi_N(r)=\bigl(\frac Nr\bigr)$ is the Jacobi symbol, and
  $$R^{ab}_c=\sigma_1(a,b,c)\,\sigma_2(a,b,c)\,e^{\pi i\lambda(h_a+h_b-h_c)},$$
  with $\sigma_1(\psi_+,\psi_+,\mathbf 1)=\sigma_2(\psi_+,\psi_+,\mathbf 1)=1$ and
  $\sigma_1(\psi_+,\psi_+,\phi_i)=:\varepsilon_i=(-1)^{s_i}$, where
  $$s_i=\begin{cases}0,&i\bmod4\in\{0,1\}\ (p\text{ even}),\\ 1,&i\bmod4\in\{2,3\}\ (p\text{ even}),\\ 0,&i\bmod4\in\{0,3\}\ (p\text{ odd}),\\ 1,&i\bmod4\in\{1,2\}\ (p\text{ odd}),\end{cases}$$
  and $\sigma_2(\psi_+,\psi_+,\phi_i)=1$. The $F$-matrix $H=F^{\psi_+\psi_+\psi_+}_{\psi_+}$ has
  entries
  $$H_{ij}=(-1)^{ij}\operatorname{Re}J(i,j),\qquad
    J(i,j)=2^{\zeta_{ij}}\frac{\kappa}{\sqrt N}\,e^{\pi i r ij/N},\qquad
    2^{\zeta_{ij}}=2^{(2-\delta_{i0}-\delta_{j0})/2}\qquad(0\le i,j\le p).$$
  (These are the defining data of $\mathcal M(p;r,\kappa,\lambda)$; their unitarity and
  pentagon/hexagon equations were verified exactly for $p=1,2,3$ and all admissible
  $r,\kappa,\lambda$ and for $p=4$ and all $r,\kappa$ with $\lambda=1$; see the Status paragraph.) In
  the left-comb basis the braid generators are
  $$D:=\rho(s_1)=\rho(s_3)=\operatorname{diag}\bigl(R^{\psi_+\psi_+}_{c_i}\bigr)_{i=0}^p,
    \qquad \rho(s_2)=H D H^{-1}.$$
  Put $w=e^{2\pi i/N}$, $\zeta_0:=R^{\psi_+\psi_+}_{\mathbf 1}
  =e^{2\pi i\lambda h_{\psi_+}}$,
  $a\equiv\lambda r\cdot4^{-1}\pmod N$, and $c\equiv(r+N)/2\pmod N$.

  *(a) $H=\kappa S_c$.* For $0\le i,j\le p$,
  $$H_{ij}=(-1)^{ij}\operatorname{Re}\Bigl[2^{\zeta_{ij}}\frac{\kappa}{\sqrt N}e^{\pi i r ij/N}\Bigr]
    =2^{\zeta_{ij}}\frac{\kappa}{\sqrt N}(-1)^{ij}\cos\frac{\pi r ij}{N}.$$
  Since $ij\in\mathbb Z$, $(-1)^{ij}=\cos(\pi ij)$, and because $N$ is odd,
  $$\cos(\pi ij)\cos\frac{\pi r ij}{N}
    =\frac12\Bigl[\cos\frac{\pi ij(N+r)}{N}+\cos\frac{\pi ij(N-r)}{N}\Bigr]
    =\cos\frac{2\pi c\,ij}{N},$$
  using $2c\equiv r+N\pmod{2N}$ and $N-r\equiv-(N+r)\pmod{2N}$ with $\cos$ even. Comparing
  $2^{\zeta_{ij}}$ in the three cases (both indices $\ge1$: $2$; exactly one index $0$:
  $\sqrt2$; both $0$: $1$) gives exactly $H_{ij}=\kappa(S_c)_{ij}$, where
  $$(S_c)_{00}=\frac1{\sqrt N},\qquad (S_c)_{0j}=(S_c)_{j0}=\frac{\sqrt2}{\sqrt N}\quad(j\ge1),\qquad
    (S_c)_{ij}=\frac2{\sqrt N}\cos\frac{2\pi c\,ij}{N}\quad(i,j\ge1).$$

  *(b) $D=\zeta_0 T_a$.* For $i\ge1$, the scalar $R^{\psi_+\psi_+}_{\mathbf 1}$ cancels:
  $$\frac{D_i}{D_0}=\frac{R^{\psi_+\psi_+}_{\phi_i}}{R^{\psi_+\psi_+}_{\mathbf 1}}
    =\sigma_1\sigma_2\,e^{-\pi i\lambda h_{\phi_i}}=\varepsilon_i\,e^{-\pi i\lambda h_{\phi_i}}.$$
  Write $4a=\lambda r+kN$ with $k\in\mathbb Z$. Since $4a$ is even, $\lambda r$ is odd and $N$ is odd,
  $0\equiv 1+k\pmod2$, so $k$ is odd. Then
  $$-\pi i\lambda h_{\phi_i}=-\frac{\pi i\lambda r\,i(N-i)}{2N}
    =-\frac{\pi i(4a-kN)i(N-i)}{2N}
    =-\frac{2\pi i a\,i(N-i)}{N}+\frac{\pi i k\,i(N-i)}2.$$
  Now $-2\pi i a\,i(N-i)/N=2\pi i a\,i^2/N-2\pi i a\,i$ (an integral multiple of $2\pi i$),
  and $i(N-i)$ is even (as $N$ is odd), so for $k$ odd
  $\pi i k\,i(N-i)/2\equiv\pi i\,i(N-i)/2\pmod{2\pi i}$. Hence
  $$D_i=\zeta_0\,\varepsilon_i\,(-1)^{i(N-i)/2}\,w^{a i^2}.$$
  A direct check of the four residue classes of $i\bmod4$ gives
  $\varepsilon_i(-1)^{i(N-i)/2}=1$: for $N\equiv1\pmod4$ ($p$ even) the parities of
  $i(N-i)/2$ are $(0,0,1,1)$, and for $N\equiv3\pmod4$ ($p$ odd) they are $(0,1,1,0)$,
  matching the definition of $s_i$ in both cases. Therefore $D_i=\zeta_0 w^{a i^2}$, i.e.
  $D=\zeta_0 T_a$ with $(T_b)_{ii}=w^{bi^2}$.

  *(c) Conclusion.* $a$ and $c$ are units modulo $N$ because $4$ and $2$ are invertible mod $N$
  and $\gcd(r,N)=1$. Finally
  $$\rho(s_2)=H D H^{-1}=(\kappa S_c)(\zeta_0 T_a)(\kappa S_c)^{-1}
    =\zeta_0\,S_c T_a S_c^{-1},$$
  since $\kappa=\pm1$ is scalar. This proves Theorem 2.4. $\square$

**Theorem 2.5 (braid image; §22 Theorem 2).** *The projective braid image is $PSL(2,\mathbb Z/N)$ (of order $\frac{N^3}{2}\prod_{q\mid N}(1-q^{-2})$) and $|G|=|PSL(2,\mathbb Z/N)|\cdot\operatorname{ord}(\zeta_0)$, with $\operatorname{ord}\zeta_0=8$ when $N\equiv3\bmod4$.* Orders reproduced: $N=3$: $96$; $N=5$: $120/240$; $N=7$: $1344$; $N=9$: $648/1296$; $N=13$: $1092/4368$.

**Proof.** *The quoted lemma.* For every odd $N$, let $E_N$ be the space of even functions
  $f\colon\mathbb Z/N\to\mathbb C$ with orthonormal basis $e_0=\delta_0$,
  $e_j=(\delta_j+\delta_{-j})/\sqrt2$ ($1\le j\le p$), and define
  $$(T_b f)(x)=e^{2\pi i b x^2/N}f(x),\qquad
    (S_c f)(x)=\frac1{\sqrt N}\sum_{y\in\mathbb Z/N}e^{2\pi i cxy/N}f(y)$$
  for $b\in\mathbb Z/N$, $c\in(\mathbb Z/N)^\times$; put
  $G_W=\langle T_1,S_1\rangle\subset U(E_N)$. **Lemma W** (classical theta/Weil
  representation) states: (1) $T_1^N=1$, $S_1^2=1$, and the projective image of $G_W$ in
  $PU(E_N)$ is $PSL(2,\mathbb Z/N)$ of order $\frac{N^3}2\prod_{q\mid N}(1-q^{-2})$;
  (2) the subgroup $H_N:=\langle T_1,S_1T_1S_1^{-1}\rangle\le G_W$ has order
  $|PSL(2,\mathbb Z/N)|$ for $N\equiv1\pmod4$ and $2|PSL(2,\mathbb Z/N)|=|SL(2,\mathbb Z/N)|$
  for $N\equiv3\pmod4$, and its scalar subgroup is trivial for $N\equiv1\pmod4$ and
  $\{\pm1\}$ for $N\equiv3\pmod4$. (This is the classical theta representation of level $N$;
  see Weil, *Acta Math.* 111 (1964), and Igusa, *Amer. J. Math.* 86 (1964). The report recalls
  the mechanism: reduction $\Gamma_\theta\to SL(2,\mathbb Z/N)$ is surjective, every element of
  $\Gamma(N)$ acts by a scalar by Poisson summation, and the multiplier is a quadratic Gauss
  sum.)

  *Matrices.* The matrices of $T_b$ and $S_c$ in the basis $e_0,\dots,e_p$ are exactly those
  of Theorem 2.4: $T_b$ is diagonal with entries $w^{bi^2}$; $S_c e_0=N^{-1/2}\mathbf 1$ and
  $S_c e_j=\sqrt{2/N}\cos(2\pi cxj/N)$, giving the entries $(S_c)_{00}=N^{-1/2}$,
  $(S_c)_{0j}=(S_c)_{j0}=\sqrt{2/N}$ and $(S_c)_{ij}=(2/\sqrt N)\cos(2\pi cij/N)$ for
  $i,j\ge1$.

  *(1) Projective image.* Let $G=\rho(B_4)=\langle\rho(s_1),\rho(s_2)\rangle
  =\langle\zeta_0 T_a,\zeta_0 S_c T_a S_c^{-1}\rangle$ by Theorem 2.4. Let $U_c$ be the
  permutation operator $(U_cf)(x)=f(cx)$. Then $S_c=S_1U_{c^{-1}}=U_cS_1$ (the Fourier transform
  of $f(c^{-1}\cdot)$ equals the evaluation at $cx$ of the Fourier transform), and
  $$U_c^{-1}T_aU_c=T_{ac^{-2}},\qquad
    U_c^{-1}S_cT_aS_c^{-1}U_c=S_1T_aS_1^{-1}.$$
  Since $a$ and $c$ are units, $T_a=T_1^a$, $T_{ac^{-2}}=T_1^{ac^{-2}}$ and
  $S_1T_aS_1^{-1}=(S_1T_1S_1^{-1})^a$. Both $T_1$ and $S_1T_1S_1^{-1}$ have order exactly
  $N$ ($T_1^N=1$ and $(T_1^k)_{11}=w^k\ne1$ for $0<k<N$; the second is conjugate to $T_1$),
  so forming powers by the units $a$ and $ac^{-2}$ generates the same cyclic subgroups. Hence
  $\langle T_a,S_cT_aS_c^{-1}\rangle$ is conjugate by $U_c$ to
  $H_N=\langle T_1,S_1T_1S_1^{-1}\rangle$.

  Under the Weil representation, $T_1$ corresponds to $E_{12}(1)$ (or $E_{12}(2)$, depending on
  the normalization of $T_b$; the two differ by the unit $2$) and $S_1T_1S_1^{-1}$ to
  $E_{21}(-1)$ (resp. $E_{21}(-2)$). The group generated by $E_{12}(1)$ and $E_{21}(-1)$ is all
  of $SL(2,\mathbb Z/N)$: indeed
  $$E_{12}(1)E_{21}(-1)E_{12}(1)
    =\begin{pmatrix}0&1\\-1&0\end{pmatrix}=-S,$$
  so $-I=(-S)^2$ and $S=(-I)(-S)$ lie in it, and $\langle S,T\rangle=SL(2,\mathbb Z/N)$. Hence
  the reduction of $H_N$ is surjective onto $SL(2,\mathbb Z/N)$; its projective image surjects
  onto $PSL(2,\mathbb Z/N)$ and is contained in it because $H_N\le G_W$, whose projective image
  is $PSL(2,\mathbb Z/N)$ by Lemma W(1). Thus the projective image of $G$ is
  $PSL(2,\mathbb Z/N)$.

  *(2) Order.* Put
  $G'=U_c^{-1}GU_c=\langle\zeta_0T_1^{ac^{-2}},\zeta_0(S_1T_1S_1^{-1})^a\rangle$.
  Since $T_1^N=1$, we have $(\zeta_0T_1^{ac^{-2}})^N=\zeta_0^N\in G'$. Now
  $\zeta_0=e^{2\pi ih_{\psi_+}}$ with $8h_{\psi_+}=r(p+\kappa s_p-\chi_N(r)+2)\in\mathbb Z$,
  so $\operatorname{ord}(\zeta_0)\in\{1,2,4,8\}$ is a power of $2$. Since $N$ is odd, there is
  an integer $m$ with $Nm\equiv1\pmod{\operatorname{ord}(\zeta_0)}$, whence
  $\zeta_0=(\zeta_0^N)^m\in G'$. Then $T_1^{ac^{-2}}=\zeta_0^{-1}(\zeta_0T_1^{ac^{-2}})\in G'$
  and $(S_1T_1S_1^{-1})^a\in G'$, so $H_N\le G'$ and $G'=\langle\zeta_0\rangle H_N$. Therefore
  $$|G|=|G'|=\frac{|H_N|\operatorname{ord}(\zeta_0)}
    {|\langle\zeta_0\rangle\cap H_N|}.$$
  If $N\equiv1\pmod4$, Lemma W(2) gives $|H_N|=|PSL|$ and $H_N\cap\mathbb C^\times=1$, so
  $|G|=|PSL|\operatorname{ord}(\zeta_0)$. If $N\equiv3\pmod4$, then $p$ is odd and
  $8h_{\psi_+}=r(p+\kappa s_p-\chi_N(r)+2)$ is odd (odd $+$ odd $-$ odd $+$ even $=$ odd,
  times odd $r$), so $h_{\psi_+}\in\frac18+\frac14\mathbb Z$ and
  $\operatorname{ord}(\zeta_0)=8$. Lemma W(2) gives $|H_N|=2|PSL|$ and
  $H_N\cap\mathbb C^\times=\{\pm1\}$; since $\zeta_0$ has order $8$,
  $\langle\zeta_0\rangle\cap H_N=\{\pm1\}$ has order $2$, and
  $|G|=2|PSL|\cdot8/2=8|PSL|=|PSL|\operatorname{ord}(\zeta_0)$. By convention $PSL(2,\mathbb Z/N):=SL(2,\mathbb Z/N)/\{\pm I\}$ (for composite odd $N$ the centre of $SL(2,\mathbb Z/N)$ can be larger, e.g. $4I$ for $N=15$, but it is $\{\pm I\}$ that is the kernel of the projective representation of Lemma W), so
  $$|PSL(2,\mathbb Z/N)|=\frac12|SL(2,\mathbb Z/N)|
    =\frac12\prod_{q^{k}\parallel N}q^{3k}(1-q^{-2})
    =\frac{N^3}{2}\prod_{q\mid N}\Bigl(1-\frac1{q^2}\Bigr).$$
  The listed orders follow: $N=3$: $12\cdot8=96$; $N=5$: $60\cdot2=120$ or $60\cdot4=240$;
  $N=7$: $168\cdot8=1344$; $N=9$: $324\cdot2=648$ or $324\cdot4=1296$; $N=13$:
  $1092\cdot1=1092$ or $1092\cdot4=4368$. $\square$

**Theorem 2.6 (orbit and spectra; §22 Lemma O, Theorem 3).** *The orbit of the ray $[|0\rangle]$ (the vacuum state up to scalar) is in bijection with $\mathbb P^1(\mathbb Z/N)$ (size $N\prod_{q\mid N}(1+1/q)$). The state of type $Q\mid N$ has Schmidt spectrum*
$$\kappa_Q=\Bigl(\tfrac1Q,\bigl(\tfrac2Q\bigr)^{(Q-1)/2},0^{(N-Q)/2}\Bigr),$$
*multiplicity $M(Q)=\prod_{q^k\parallel N}\phi_q(e_q)$ and $C(Q)=\frac{N\varphi(N)}{2}\operatorname{ord}(\zeta_0)M(Q)$ in the finite braid image. For prime $N$ the fractions are $1/(N+1)$ and $N/(N+1)$ (correcting the fraction $(N+1)/(N+2)$ printed in §17).*

**Proof.** *Setup.* By Theorem 2.4 and the identification of its matrices with those of
  Lemma W, $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})\cong E_N$ (even functions on
  $\mathbb Z/N$, basis $e_0=\delta_0$, $e_j=(\delta_j+\delta_{-j})/\sqrt2$), the vacuum is
  $|0\rangle=e_0=\delta_0$, and the braid generators act by $\rho(s_1)=\zeta_0T_a$,
  $\rho(s_2)=\zeta_0S_cT_aS_c^{-1}$. Since $\psi_+\otimes\psi_+=\mathbf 1\oplus\bigoplus_i\phi_i$
  is multiplicity-free, every block of the $2|2$ cut is one-dimensional, so for
  $v=\sum_{i=0}^pc_ie_i$ with $\sum|c_i|^2=1$ the Schmidt spectrum is the multiset
  $\{|c_i|^2\}_{i=0}^p$.

  *Lemma O (orbit of $\delta_0$).* Let $N=\prod_qq^{k_q}$. The orbit of the line $[\delta_0]$
  under $G_W=\langle T_1,S_1\rangle$ is in bijection with
  $\mathbb P^1(\mathbb Z/N)=\{(A:C)\text{ primitive}\}/(\mathbb Z/N)^\times$ via
  $g\cdot[\delta_0]\leftrightarrow[\text{first column of }g]$. For $(A:C)$ put
  $Q=N/\gcd(C,N)$ ($\gcd(0,N)=N$). Then the corresponding state $v_{(A:C)}$ is supported on
  $P\mathbb Z/N$ with $P=\gcd(C,N)$, has $|v(x)|^2=1/Q$ on its support, and its spectrum is
  $$\kappa_Q=\Bigl(\frac1Q,\ \underbrace{\frac2Q,\dots,\frac2Q}_{(Q-1)/2},\
    \underbrace{0,\dots,0}_{(N-Q)/2}\Bigr).$$
  The number of orbit points of type $Q=\prod_qq^{e_q}$ is
  $M(Q)=\prod_{q^k\parallel N}\varphi_q(e_q)$ with $\varphi_q(k)=q^k$,
  $\varphi_q(e)=q^{e-1}(q-1)$ for $1\le e\le k-1$, $\varphi_q(0)=1$.

  *Proof of Lemma O.* First let $N=q^k$ be a prime power. Points of
  $\mathbb P^1(\mathbb Z/N)$ are primitive pairs $[A:C]$ modulo units. If $C$ is a unit,
  normalize $C=1$ and put $A'=AC^{-1}$; any $g\in SL(2,\mathbb Z/N)$ with first column
  $(A',1)$ factors as $g=T_{A'}S_1T_b$ for a suitable $b$ (solve from the second column), so
  $g\cdot\delta_0=T_{A'}S_1\delta_0=N^{-1/2}(x\mapsto w^{A'x^2})$. Hence $|v(x)|^2=1/N$ for
  all $x$: full support, $Q=N$. If $C$ is not a unit, primitivity forces $A$ to be a unit;
  normalizing $A=1$ gives the point $[1:C]$ with $C\in q\mathbb Z/q^k$. Take
  $g=E_{21}(C)=\begin{pmatrix}1&0\\ C&1\end{pmatrix}\in SL(2,\mathbb Z/N)$. Since
  $E_{21}(b)=ST_{-b}S^{-1}$ in $SL(2,\mathbb Z/N)$, the projective Weil representation gives,
  up to a scalar,
  $$v=g\cdot\delta_0=S_1T_{-C}S_1^{-1}\delta_0=S_1T_{-C}(N^{-1/2}\mathbf 1)
    =\frac1N\sum_{y\in\mathbb Z/N}e^{2\pi i(xy-Cy^2)/N}$$
  (using $S_1^{-1}=S_1$ on even functions and $S_1\delta_0=N^{-1/2}\mathbf 1$). Let
  $d=\gcd(C,N)=q^j$, $Q=N/d=q^{k-j}$, $C=dC'$ with $\gcd(C',Q)=1$. Write $y=a+Qt$
  ($a\bmod Q$, $t\bmod d$). Then
  $$\frac{xy-Cy^2}{N}=\frac{xa-dC'a^2}{dQ}+\frac{xt}{d}
    \quad\pmod1$$
  (because $CQ^2/N=C'Q\in\mathbb Z$). Summing over $t$ gives $\sum_{t\bmod d}e^{2\pi ixt/d}=0$
  unless $d\mid x$. For $x=dx'$,
  $$v(dx')=\frac dN\sum_{a\bmod Q}e^{2\pi i(x'a-C'a^2)/Q}.$$
  The quadratic Gauss sum is nonzero of modulus $\sqrt Q$ (complete the square:
  $C'a^2-x'a=C'(a-x'/(2C'))^2-x'^2/(4C')$, and $\sum_a e^{2\pi iC'a^2/Q}$ has modulus
  $\sqrt Q$ for odd $Q$ and $C'$ a unit). Hence
  $|v(x)|^2=d^2Q/N^2=1/Q$ on the support $d\mathbb Z/N$ (which has cardinality $N/d=Q$) and
  $0$ elsewhere. The number of $C\in q\mathbb Z/q^k$ with $v_q(C)=e$ ($1\le e\le k-1$) is
  $q^{k-e-1}(q-1)=q^{m-1}(q-1)$ with $m=k-e=v_q(Q)$; $Q=q^k$ corresponds to the chart $C=1$, with $A\in\mathbb Z/q^k$
  arbitrary ($q^k$ choices) and $Q=1$ to $C=0$ (one choice). This gives $M(Q)$ at a prime power.
  The stabilizer of $[\delta_0]$ is the Borel subgroup: $g\cdot\delta_0\propto\delta_0$ iff
  the support has size $1$ iff $Q=1$ iff $N\mid C$ iff $g$ is upper triangular; conversely every
  upper triangular $g=T_b\operatorname{diag}(u,u^{-1})$ fixes the line $[\delta_0]$. Hence
  $g\mapsto g\cdot[\delta_0]$ induces a bijection $SL(2,\mathbb Z/N)/B\cong\mathbb P^1(\mathbb Z/N)$.
  Distinct points give distinct lines: for non-unit $C$ the function $v$ determines $C'\bmod Q$
  (e.g. by Fourier transforming $x'\mapsto v(dx')$), hence $C=dC'\bmod N$; for unit $C$ the
  chirp $w^{A'x^2}$ determines $A'=AC^{-1}$.
  For composite $N$, CRT gives $\mathbb Z/N\cong\prod_q\mathbb Z/q^{k_q}$; the pairing
  $e^{2\pi ixy/N}$ factors as the product of the local pairings, so
  $T_b=\bigotimes_qT_{b_q}$, $S_c=\bigotimes_qS_{c_q}$ and
  $\delta_0=\bigotimes_q\delta_0$, and the Weil representation is the tensor product of the
  local ones. The orbit of $[\delta_0]$ is the product of the local orbits (bijective to
  $\prod_q\mathbb P^1(\mathbb Z/q^{k_q})=\mathbb P^1(\mathbb Z/N)$), the local supports
  multiply to cardinality $Q=\prod_qQ_q$ with $|v(x)|^2=\prod_q1/Q_q=1/Q$, and the
  multiplicities multiply. Finally
  $$\sum_{Q\mid N}M(Q)=\prod_q\Bigl(1+\sum_{e=1}^{k-1}q^{e-1}(q-1)+q^k\Bigr)
    =\prod_qq^{k-1}(q+1)=N\prod_q\Bigl(1+\frac1q\Bigr)=|\mathbb P^1(\mathbb Z/N)|.$$
  This proves Lemma O. The local Gauss-sum computation was reconstructed here; it was checked
  against explicit Weil matrices for $N=3,5,7,9,11,13,15$ in
  `checks/​meta/​weyl_​orbit_​check.sage`, and the orbit/spectra under the actual braid matrices
  for $N\in\{3,5,7,9,11,13,15,17,21,25,27,35,45\}$ in `orbit_​exact_​general.sage` and
  `orbit_​exact_​more.sage` (rerun).

  *§22 Theorem 3 (distribution).* By Theorem 2.5 the projective braid image is
  $PSL(2,\mathbb Z/N)$, acting transitively on the orbit $\mathbb P^1(\mathbb Z/N)$ of
  Lemma O; the braid group acts through $G=\rho(B_4)$ with $|G|=|PSL(2,\mathbb Z/N)|\operatorname{ord}(\zeta_0)$.
  Every fibre of $G\to\{\text{orbit lines}\}$ has the same size $|G|/|\mathbb P^1|$, so the
  number of $\beta\in G$ with spectrum $\kappa_Q$ is
  $$C(Q)=\frac{|G|}{|\mathbb P^1(\mathbb Z/N)|}M(Q)
    =\frac{N\varphi(N)}2\operatorname{ord}(\zeta_0)M(Q),$$
  where the middle equality uses
  $$\frac{|PSL(2,\mathbb Z/N)|}{|\mathbb P^1(\mathbb Z/N)|}
    =\frac{\frac12\prod_qq^{3k_q-2}(q^2-1)}{\prod_qq^{k_q-1}(q+1)}
    =\frac12\prod_qq^{2k_q-1}(q-1)
    =\frac N2\prod_qq^{k_q-1}(q-1)=\frac{N\varphi(N)}2.$$
  For prime $N$: $M(1)=1$, $M(N)=N$, $|\mathbb P^1|=N+1$, so
  $C(1)=\frac{N(N-1)}2\operatorname{ord}(\zeta_0)$ and
  $C(N)=\frac{N^2(N-1)}2\operatorname{ord}(\zeta_0)$, with fractions $1/(N+1)$ and $N/(N+1)$
  over $G$. This corrects the fraction $(N+1)/(N+2)$ printed in §17 (which is inconsistent with
  §17's own counts $72/24$, $100/20$, $1176/168$: $72/96=3/4=N/(N+1)$ for $N=3$, etc.).
  Finally $\sum_QC(Q)=|G|$ since $\sum_QM(Q)=|\mathbb P^1|$. $\square$

**Consequences.** The minimal non-zero squared Schmidt coefficient is exactly $1/N$ (a genuine gap) and distinct spectra are at least $1/N^2$ apart. Additive-error QSVD at precision $<1/(2N)$ decides "product vs entangled", and at precision $<1/(2N^2)$ identifies the spectrum. Exactly, a word of length $L$ gives a $2\times2$ matrix in $SL(2,\mathbb Z/N)$ (multiply $L$ matrices), and $Q=N/\gcd(C,N)$ from its first column: $O(L)$ ring operations instead of $O(LN^3)$. No orbit-level Schmidt statistic distinguishes the AFT parameters beyond $(N,\operatorname{ord}\zeta_0)$.

*Status.* Theorems 2.5–2.6, Theorem 2.9 and Proposition 2.13 assume the classical level-$N$ theta/Weil representation (Lemma W), verified in finite instances only; Theorem 2.4 is purely algebraic from the AFT $F/R$ data (the formula for $a$ carries the sign of $\lambda$); only $\psi_+^{\otimes4}$ with the $2|2$ cut is treated; the word-length ball distribution is settled in §2.6. Certificates: `.ultramath/​smxt17dko/​m4/​` (`verify_ident.sage`, `orbit_​exact_​general.sage`, `orbit_p1_check.py`, `orders_fp.py`, `distribution_​check.sage`, `complexity_​check.sage`).

![Left: the squared Schmidt coefficients $\kappa_Q=(1/Q,(2/Q)^{(Q-1)/2},0^{(N-Q)/2})$ of the four-anyon $2|2$ orbit types $Q=1,3,9$ at $N=9$, with the quantised gap $1/N$ (Theorem 2.6). Right: multiplicities of the flat $3|3$ spectra $\kappa_r^{(6)}=(1/r)^{\times r}\oplus0^{N-r}$ in the six-anyon vacuum orbit for $N=3,5,7,9$ (Theorem 2.12); the bar labels are the counts and the totals are $|\mathbb P^3(\mathbb Z/N)|=40,156,400$ for $N=3,5,7$ (there equal to $(N+1)(N^2+1)$) and $1080$ for $N=9$.](figs/p1_fig2_metaplectic.pdf){width=95%}

### 2.4 Density versus Clifford quantisation

**Theorem 2.7 (density; §9.1 Theorem C).** *Fibonacci $B_4$: the projective image is dense in $PU(2)$, so the Schmidt parameter $t(\beta)$ is dense in $[0,1]$ with gap infimum $0$; exact values $t=5.3961536\cdot10^{-11}$ ($n=90481$) and $6.4566356\cdot10^{-12}$ ($n=311219$) from powers of $s_1s_2^{-1}$.*

**Proof.** *Matrices and Schmidt parameter.* Fibonacci $=\mathrm{SU}(2)_3$, object $\tau$,
  $n=4$, cut $12|34$; $V=\operatorname{Hom}(\mathbf 1,\tau^{\otimes4})\cong\mathbb C^2$ with
  fusion basis $\{1,\tau\}$ of the first two anyons and vacuum $|0\rangle=e_1$. With
  $\varphi=(1+\sqrt5)/2$,
  $$F=\begin{pmatrix}\varphi^{-1}&\varphi^{-1/2}\\ \varphi^{-1/2}&-\varphi^{-1}\end{pmatrix},\qquad
    D=\operatorname{diag}(d_0,d_1)=\operatorname{diag}(e^{-4\pi i/5},e^{3\pi i/5}),$$
  $$s_1=s_3=D,\qquad s_2=FDF.$$
  (Exact check of braid relations and unitarity in $\overline{\mathbb Q}$: `fib_cert.sage`,
  rerun.) In this basis the $2|2$ cut has one-dimensional blocks, so a unit vector $(a,b)$ has
  spectrum $\{|a|^2,|b|^2\}$; hence $t(\beta)=|(\rho(\beta))_{21}|^2$ and the spectrum is
  $\{1-t(\beta),t(\beta)\}$.

  *Density in $PU(2)$.* Both $A:=s_1$ and $B:=s_2$ are unitary with
  $\det A=\det B=d_0d_1=e^{-\pi i/5}$ (exact check). Put $A'=A/\sqrt{\det A}$,
  $B'=B/\sqrt{\det B}\in SU(2)$; their images generate the projective image
  $\Gamma\le PU(2)\cong SO(3)$. Exact computation (`checks/​isingfib/​density_​check.sage`) gives
  $$\operatorname{tr}(AB^{-1})=\varphi^{-2}=\frac{3-\sqrt5}2,\qquad
    \operatorname{tr}[A'^2,B'^2]=\operatorname{tr}[A^2,B^2]=\frac{9-5\sqrt5}2.$$
  The algebraic number $\varphi^{-2}$ is an algebraic integer with Galois conjugate
  $(3+\sqrt5)/2>2$. If $A'B'^{-1}$ had finite order $m$, its eigenvalues would be roots of
  unity and its trace $\zeta+\zeta^{-1}$ would be an algebraic integer all of whose Galois
  conjugates lie in $[-2,2]$, contradicting the conjugate $>2$. Hence $A'B'^{-1}$ has
  infinite order, so the closure $K$ of $\Gamma$ in $SO(3)$ is infinite.

  By the closed-subgroup classification of $SO(3)$, $K$ is either $SO(3)$ or conjugate to a
  subgroup of $O(2)$ (with $SO(2)$ included). In the latter case, the squares of any two
  elements of $O(2)$ lie in the abelian group $SO(2)$ and commute; hence in $SO(3)$ the
  images of $A'^2$ and $B'^2$ commute, so $[A'^2,B'^2]=\pm I$ in $SU(2)$ and
  $\operatorname{tr}[A'^2,B'^2]=\pm2$, contradicting $(9-5\sqrt5)/2\ne\pm2$. Therefore
  $K=SO(3)$ and the projective image is dense in $PU(2)$.

  *From density to dense $t$.* $PU(2)$ acts transitively on $\mathbb{CP}^1$ with compact
  stabilizer, so a dense subgroup has dense orbit of $[e_1]$. The map
  $t\colon\mathbb{CP}^1\to[0,1]$, $[a:b]\mapsto |b|^2/(|a|^2+|b|^2)$, is continuous and
  surjective; hence $t(B_4)$ is dense in $[0,1]$. In particular the infimum of
  $\min\{|a|^2,|b|^2\}$ over rank-$2$ braid states is $0$ (values of $t$ approach $0$), and for
  every $\varepsilon>0$ there is $\beta$ with $0<t(\beta)<\varepsilon$: the spectra
  $\{1,0\}$ (identity, $t=0$, rank $1$) and $\{1-t(\beta),t(\beta)\}$ (rank $2$) differ by
  $t(\beta)<\varepsilon$. Hence no additive-error estimator with error $\ge\varepsilon/2$ can
  decide exact rank $1$ uniformly.

  *Explicit values.* Let $U=s_1s_2^{-1}\in SU(2)$. Exact computation gives
  $\operatorname{tr}U=\varphi^{-2}=2\cos\theta$; by the same Galois argument
  $\theta/\pi\notin\mathbb Q$. Write $U=W\operatorname{diag}(e^{i\theta},e^{-i\theta})W^\dagger$
  with $W=\begin{pmatrix}\alpha&\beta\\ \gamma&\delta\end{pmatrix}$ unitary. Then
  $$(U^n)_{21}=\gamma\bar\alpha\,e^{in\theta}+\delta\bar\beta\,e^{-in\theta};$$
  unitarity gives $\gamma\bar\alpha=-\delta\bar\beta$, so
  $(U^n)_{21}=2i\gamma\bar\alpha\sin(n\theta)$ and
  $t(U^n)=4|\gamma|^2|\alpha|^2\sin^2(n\theta)$. Moreover
  $(U)_{21}=\varphi^{-3/2}(d_1d_0^{-1}-1)\ne0$ (since $d_1d_0^{-1}=e^{7\pi i/5}\ne1$), so
  $\gamma\bar\alpha\ne0$ and $c:=4|\gamma|^2|\alpha|^2>0$. Since $\theta/\pi$ is irrational,
  $\{n\theta\bmod\pi\}$ is dense, so $t(U^n)$ has $0$ as a limit point along a subsequence.
  Evaluating $U^n$ exactly in $\overline{\mathbb Q}$ (`fib_cert.sage`, rerun) gives
  $$t(U^{90481})=5.3961536\ldots\cdot10^{-11},\qquad
    t(U^{311219})=6.4566356\ldots\cdot10^{-12},$$
  with $(U^n)_{21}\ne0$ and $t(U^n)\ne0$ certified exactly (not floating point). $\square$

**Theorem 2.8 (Clifford quantisation; §9.1 Theorem D).** *Ising $B_4$: the image is a scalar lift of order $192$ of the projective one-qubit Clifford group; spectra only $\{1,0\}$ or $\{\tfrac12,\tfrac12\}$ (counts $64/128$, $t$-values $32/128/32$). Ising $B_6$: a scalar lift of the projective two-qubit Clifford group, with the $755/26$ split over the $781$ positive words of length $\le4$ in $s_1,\dots,s_5$.*

**Proof.** Ising $=\mathrm{SU}(2)_2$, object $\sigma$, fusion $\sigma\otimes\sigma=\mathbf 1\oplus\psi$.

  *(i) $B_4$.* $V=\operatorname{Hom}(\mathbf 1,\sigma^{\otimes4})\cong\mathbb C^2$ with basis
  $\{1,\psi\}$ of the first two anyons and cut $12|34$. With $\zeta_{16}=e^{2\pi i/16}$,
  $$F=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
    D=\operatorname{diag}(\zeta_{16}^{-1},\zeta_{16}^3),\qquad
    s_1=s_3=D,\quad s_2=FDF.$$
  Exact computation in $\mathbb Q(\zeta_{16})$ (`ising_exact.sage`, rerun) verifies the braid
  relations and unitarity, and an exact BFS over the generated group gives $|G|=192$, $24$
  projective classes (fiber size $8$), orbit of the line $[e_1]$ of size $6$. Writing
  $t(\beta)=|(\rho(\beta))_{21}|^2$, exact enumeration gives
  $t=0$ for $32$ elements, $t=\tfrac12$ for $128$ elements and $t=1$ for $32$ elements; hence
  the spectra $\{t,1-t\}$ are $\{1,0\}$ for $64$ elements ($t=0$ or $1$) and
  $\{\tfrac12,\tfrac12\}$ for $128$ elements ($t=\tfrac12$). The generators normalize the
  one-qubit Pauli group (`ising4_pauli.sage`, rerun), and the exact BFS shows that the scalar
  subgroup of $G$ is $\mu_8=\{\zeta_{16}^{2k}:0\le k\le7\}$ (order $8$, generated by
  $\zeta_8=\zeta_{16}^2$); thus $G$ is a finite scalar lift of order $192$ of the projective one-qubit Clifford group (a
  scalar lift of the projective Clifford group $S_4$ contained in the normalizer of the Pauli
  group). The projective image has order $24$ with order distribution
  $\{1{:}1,2{:}9,3{:}8,4{:}6\}$ and acts as all of $S_3$ on the three Pauli axes
  (`checks/​isingfib/​ising4_​proj.sage`), so it is $S_4$, the one-qubit projective Clifford
  group. (See the caveats for the scalar-lift subtlety: $G$ is not literally the matrix group
  $\langle H,S\rangle$.)

  *(ii) $B_6$.* $V=\operatorname{Hom}(\mathbf 1,\sigma^{\otimes6})$ with cut $123|456$;
  fusion basis $(x_2,x_4)\in\{1,\psi\}^2$, dimension $4$, identified with
  $\mathbb C^2\otimes\mathbb C^2$. With $A=FDF$, $d_0=\zeta_{16}^{-1}$, $d_1=\zeta_{16}^3$,
  $$s_1=D\otimes I,\quad s_2=A\otimes I,\quad
    s_3=\operatorname{diag}(d_0,d_1,d_1,d_0),\quad
    s_4=I\otimes A,\quad s_5=I\otimes D.$$
  Exact checks in $\mathbb Q(\zeta_{16})$ (`ising6_exact.sage`, rerun): unitarity and braid
  relations; each of the five generators normalizes the two-qubit Pauli group, so $G$ lies in
  the normalizer of the Pauli group (a finite Clifford group once a scalar subgroup is fixed).
  The vacuum
  $|00\rangle$ is a stabilizer state, and the image of a
  stabilizer state under a Clifford unitary is a stabilizer state (if $S$ stabilizes $|\psi\rangle$
  then $gSg^{-1}$ stabilizes $g|\psi\rangle$), so every braid-generated state $|\psi_\beta\rangle$
  is a two-qubit stabilizer state.
  *Stabilizer lemma* (from the report): a pure two-qubit state $|\psi\rangle$ with stabilizer
  $S$ (a maximal abelian subgroup of the Pauli group of order $4$) has reduced density matrix
  $\rho_A$ satisfying $\operatorname{Tr}(\rho_A P)=\langle\psi|P\otimes I|\psi\rangle$. If some
  non-identity $P\otimes I$ lies in $S$, then $P\otimes I$ fixes the $A$-factor and $|\psi\rangle$
  is a product state (spectrum $\{1,0\}$); otherwise
  $\langle\psi|P\otimes I|\psi\rangle=0$ for all $P\ne I$ (if it were $\pm1$, then $\pm P\otimes I$
  would stabilize $|\psi\rangle$), so $\rho_A=I/2$ and the spectrum is $\{\tfrac12,\tfrac12\}$.
  Hence only the two spectra $\{1,0\}$ and $\{\tfrac12,\tfrac12\}$ occur. Exact word count over
  all $781=1+5+25+125+625$ positive words of length $\le4$ in $s_1,\dots,s_5$: writing
  $|\psi\rangle=(B_{ij})$ in the $2\times2$ basis, $|\det B|^2$ is $0$ for $755$ words and
  $\tfrac14$ for $26$ words (`ising6_exact.sage`, rerun). Since $|\det B|^2=\lambda_1\lambda_2$
  is the product of the two squared Schmidt coefficients, $0$ corresponds to $\{1,0\}$ and
  $\tfrac14$ to $\{\tfrac12,\tfrac12\}$.
  *Order and projective image.* Exact computation (`checks/​isingfib/​ising6_​clifford_​exact.sage`):
  (a) the permutation action of the five generators on the $15$ non-identity two-qubit Pauli
  matrices modulo sign generates a group of order $720=|\mathrm{Sp}(4,2)|$; (b) $G$ contains
  explicit words giving $Z\otimes I$, $I\otimes Z$, $X\otimes I$, $I\otimes X$ and the scalar
  $\zeta_8I$: for instance $s_3^2(s_5^2)^{-1}=Z\otimes I$,
  $s_3^2(s_1^2)^{-1}=I\otimes Z$, $s_1^4=-iI$, and
  $\zeta_8:=(s_3^2(s_5^2)^{-1})(s_1^2)^{-1}=\zeta_{16}^2I$ (all checked exactly). Hence $G$
  contains the normal subgroup $K_0=P\cdot\mu_8$ ($P$ the $64$-element phased Pauli group,
  $\mu_8$ the scalars), of order $128$. Since $K_0$ is the kernel of the action on the
  projective Pauli group and the permutation image has order $720$,
  $$|G|=720\cdot128=92160=2^{11}\cdot3\cdot15
    =2^{n^2+2n+3}\prod_{j=1}^2(2^{2j}-1)\big|_{n=2}.$$
  The scalar subgroup of $G$ is exactly $\mu_8$ (it is contained in $K_0\cap U(1)=\mu_8$ and
  contains it), so the projective image has order $92160/8=11520$, the order of the projective
  two-qubit Clifford group. Thus $G$ is a finite two-qubit Clifford group of order $92160$
  (a scalar lift of the full projective two-qubit Clifford group), of the same order as the
  standard two-qubit Clifford group. $\square$

Further numerical observation (§17): Fibonacci $B_6$ — the Lie algebra of logarithms of the five braid generators on $\operatorname{Hom}(\mathbf 1,\tau^{\otimes6})$ has dimension $25$.

### 2.5 What QSVD/QSVT can and cannot extract

* **Finite precision (§9.1 Prop. E).** Additive-error estimates cannot distinguish $\varepsilon$-close spectra; exact classical cost is $O(Ld^3)$ for dimension $d$; QSVD is approximate and cannot certify exact rank or order.

* **Gauss-sum gap lemma (§1, §2).** For a finite metric group $(A,q)$: if $\tau_n(q)=\sum_{a\in A}e^{2\pi i n q(a)}\notin\mathbb R$ then $|\operatorname{Im}\tau_n(q)|\ge1$. For the family $(A,q)=((\mathbb Z_2)^n,\frac14\sum x_i)$ with $n\equiv2\pmod4$ one has $\tau_1=\pm 2^{n/2}i$, normalised imaginary part $2^{-n/2}$; amplitude estimation needs $\Omega(2^{n/2})$ queries while exact evaluation is polylogarithmic.

* **Complexity.** Anti-involution existence for $2$-groups is in NP (no hardness result); QSVT is approximate and basis-covariant and has no exact arithmetic or cohomological output; there is no theorem linking a Schmidt-spectral property of braid-generated states to reality or chirality.

* **Non-pointed anomaly (§12).** For a $\mathbb Z_2^T$ structure $(\sigma,\alpha)$ with fixed simples $K=K_\sigma$ and Kramers character $\eta$, the Kramers signature is $D_\eta=\operatorname{diag}(\theta_a\eta_a)_{a\in K}$ with $p_++p_-=|K|$, $p_+-p_-=\sum_{a\in K}\theta_a\eta_a$; for $\mathrm{SO}(p)_2$ with $p\equiv5\pmod8$ prime, one has $D=2\sqrt p$ and $Z_{\mathrm{WL}}(\mathbb{RP}^4)=(1+\eta_Z)/(2\sqrt p)\in\{0,1/\sqrt p\}$, so the Wang–Levin indicator is never $\pm1$ on this family (non-quantisation).

### 2.6 Word-length balls, the six-anyon sector and product categories (source §25)

**Universality of the generating pair (Theorem 2.9; §25 Theorem 1.1).** For every odd $N=2p+1$ and admissible $r$ (any $\kappa,\lambda$), the projective braid generators on $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})$ are $A=E_{12}(u)$, $B=E_{21}(v)$ with $u=2a$, $v=-2a\,c^{-2}$, and $uv\equiv-1\pmod N$; hence $(A,B)$ is conjugate in $\mathrm{GL}(2,\mathbb Z/N)$ to $(E_{12}(1),E_{21}(-1))$. Consequently the Cayley graph, the word metric, the diameter and every ball or random-walk spectral distribution depend only on $N$, not on $(r,\kappa,\lambda)$ (verified for all admissible $r$ and odd $N\le29$).

**Proof.** **Setup.** Let $N=2p+1$, $r$ odd with $(r,N)=1$, $\kappa,\lambda\in\{\pm1\}$. On $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})$ ($\dim V=p+1$), in the left-comb basis $e_0,\dots,e_p$ indexed by the intermediate channels $c_0=\mathbf 1,c_i=\phi_i$ ($1\le i\le p$), the braid group $B_4$ acts by $\rho(s_1)=\rho(s_3)=D$ and $\rho(s_2)=H D H^{-1}$ with $D=\operatorname{diag}(R^{\psi_+\psi_+}_{c_i})_{i=0}^p$ and $H=F^{\psi_+\psi_+\psi_+}_{\psi_+}$ (AFT $F/R$ data, §22 report §1).

**Step 1 (Weil normal form; §22 Theorem 1, proved in `.ultramath/​smxt17dko/​m4/​report.md` §1).** Put $\zeta_0:=R^{\psi_+\psi_+}_{\mathbf 1}=e^{2\pi i\lambda h_{\psi_+}}$, $a\equiv \lambda r\cdot4^{-1}\pmod N$, $c\equiv (r+N)/2\pmod N$. Then $a,c$ are units mod $N$ and
$$\rho(s_1)=\rho(s_3)=\zeta_0\,T_a,\qquad \rho(s_2)=\zeta_0\,S_c\,T_a\,S_c^{-1},\qquad H=\kappa S_c,$$
with $T_b=\operatorname{diag}(w^{bi^2})_{0\le i\le p}$ and
$$(S_c)_{00}=N^{-1/2},\quad (S_c)_{0j}=(S_c)_{j0}=\sqrt{2/N}\ (j\ge1),\quad (S_c)_{ij}=\tfrac{2}{\sqrt N}\cos\tfrac{2\pi cij}{N}\ (i,j\ge1).$$
*Recalled proof.* (a) $H=\kappa S_c$: use $(-1)^{ij}=\cos(\pi ij)$ and $\cos(\pi rij/N)(-1)^{ij}=\cos(\pi(r+N)ij/N)=\cos(2\pi cij/N)$, the prefactors $2^{(2-\delta_{i0}-\delta_{j0})/2}$ matching the three cases of (1.1). (b) For $i\ge1$ one has $D_i/D_0=\varepsilon_i e^{-\pi i h_{\phi_i}}$ with $h_{\phi_i}=r\,i(N-i)/(2N)$ (the scalar $R^{\psi_+\psi_+}_{\mathbf 1}$ cancels). Write $4a=r+kN$ with $k$ odd; then
$$-\pi i h_{\phi_i}=-\frac{\pi i r i(N-i)}{2N}=-\frac{2\pi i a\, i(N-i)}{N}-\frac{\pi i k\, i(N-i)}{2}\equiv \frac{2\pi i a i^2}{N}+\pi i\,\frac{i(N-i)}{2}\pmod{2\pi i},$$
and $(-1)^{i(N-i)/2}=\varepsilon_i$ in the four residue classes of $i\bmod4$ (parities $(0,0,1,1)$ for $N\equiv1$, $(0,1,1,0)$ for $N\equiv3\bmod4$). Hence $D=\zeta_0T_a$ and $\rho(s_2)=HDH^{-1}=\zeta_0S_cT_aS_c^{-1}$. (c) $4$ and $2$ are invertible mod $N$ and $(r,N)=1$, so $a,c\in(\mathbb Z/N)^\times$. $\square$

**Step 2 (theta model and Lemma W).** Let $E_N$ be the space of even functions $f\colon\mathbb Z/N\to\mathbb C$ with orthonormal basis $e_0=\delta_0$, $e_j=(\delta_j+\delta_{-j})/\sqrt2$ ($1\le j\le p$), $\dim E_N=p+1$. For $b\in\mathbb Z/N$, $c\in(\mathbb Z/N)^\times$ put $(T_bf)(x)=w^{bx^2}f(x)$ and $(S_cf)(x)=N^{-1/2}\sum_{y\in\mathbb Z/N}w^{cxy}f(y)$; in the basis $e_0,\dots,e_p$ the matrix of $T_b$ is the $T_b$ of Step 1 and that of $S_c$ is (1.1) (direct computation: $S_c\delta_0=N^{-1/2}\sum_x\delta_x$ has $e_0$-coefficient $N^{-1/2}$ and $e_j$-coefficients $\sqrt2/\sqrt N$; and $\langle e_i,S_ce_j\rangle=(w^{cij}+w^{-cij})/\sqrt N$). We use

> **Lemma W** (classical level-$N$ theta/Weil representation; Weil, Acta Math. 111 (1964); Igusa, Amer. J. Math. 86 (1964)). For every odd $N$ the assignment $E_{12}(2b)\mapsto[T_b]$, $S\mapsto[S_1]$ extends to a projective representation $\Theta\colon\mathrm{SL}(2,\mathbb Z/N)\to\mathrm{PU}(E_N)$ with kernel $\{\pm I\}$; in particular the projective image of $G_W=\langle T_1,S_1\rangle$ is $\mathrm{PSL}(2,\mathbb Z/N)$, of order $\frac{N^3}{2}\prod_{q\mid N}(1-q^{-2})$.

*(Lemma W is the only non-elementary input; it is a standard theorem about the theta group $\Gamma_\theta=\langle S,T^2\rangle$ — the reduction map $\Gamma_\theta\to\mathrm{SL}(2,\mathbb Z/N)$ is surjective because $2$ is invertible mod $N$, and the theta transformation formula (Poisson summation) shows that every element of $\Gamma(N)$ acts by a scalar determined by a quadratic Gauss sum. It is not reproved in the source; finite instances are verified exactly in §22 report §6 and in `verify/​my_​verify_​ident.out`.)*

**Step 3 (from the theta model to $\mathrm{SL}(2,\mathbb Z/N)$).** Let $(U_cf)(x)=f(cx)$ be the permutation operator. Then
$$U_cT_bU_c^{-1}=T_{bc^2},\qquad U_cS_1U_c^{-1}=S_{c^2},\qquad U_cS_1=S_c .$$
Indeed $(U_cS_1f)(x)=(S_1f)(cx)=N^{-1/2}\sum_y w^{cxy}f(y)=S_cf$. In $\mathrm{SL}(2,\mathbb Z/N)$ conjugation by $g_c:=\operatorname{diag}(c,c^{-1})$ gives $g_cE_{12}(2b)g_c^{-1}=E_{12}(2bc^2)$ and $g_cSg_c^{-1}=\begin{pmatrix}0&-c^2\\c^{-2}&0\end{pmatrix}$; since $\Theta(g_cSg_c^{-1})=[U_cS_1U_c^{-1}]=[S_{c^2}]$, the operator $U_c$ corresponds to $g_c$ and $S_c=U_cS_1$ corresponds to
$$M_c:=g_cS=\begin{pmatrix}0&-c\\ c^{-1}&0\end{pmatrix}.$$
Therefore
$$\Theta^{-1}[\rho(s_1)]=E_{12}(2a),\qquad \Theta^{-1}[\rho(s_2)]=M_cE_{12}(2a)M_c^{-1}=\begin{pmatrix}1&0\\-2ac^{-2}&1\end{pmatrix}=E_{21}(-2ac^{-2}),$$
using $M_c^{-1}=\begin{pmatrix}0&c\\-c^{-1}&0\end{pmatrix}$ and $M_cE_{12}(2a)M_c^{-1}=\begin{pmatrix}1&0\\-2ac^{-2}&1\end{pmatrix}$. Setting
$$u:=2a,\qquad v:=-2ac^{-2}\pmod N,$$
the projective braid generators are $A=E_{12}(u)$, $B=E_{21}(v)$ — this is (4.1) of §22.

**Step 4 (the congruence $uv\equiv-1$).** From $4a\equiv\lambda r$ and $2c\equiv r+N\equiv r\pmod N$ we get $2a\equiv\lambda c\pmod N$ (as $2$ is invertible mod $N$). Hence $u=2a\equiv\lambda c$ and $v=-2ac^{-2}\equiv -\lambda c\,c^{-2}=-\lambda c^{-1}$, so
$$uv\equiv -1\pmod N. \qquad\square$$

**Step 5 (conjugacy in $\mathrm{GL}(2,\mathbb Z/N)$).** For $D=\operatorname{diag}(d_1,d_2)$ one has $DE_{12}(x)D^{-1}=E_{12}(d_1d_2^{-1}x)$ and $DE_{21}(x)D^{-1}=E_{21}(d_1^{-1}d_2x)$. With $D:=\operatorname{diag}(u^{-1},1)\in\mathrm{GL}_2(\mathbb Z/N)$ (its determinant $u^{-1}$ is a unit because $u\equiv c\in(\mathbb Z/N)^\times$):
$$DAD^{-1}=E_{12}(u^{-1}u)=E_{12}(1),\qquad DBD^{-1}=E_{21}(uv)=E_{21}(-1).$$
Conjugation by $D$ preserves $\mathrm{SL}(2,\mathbb Z/N)$ and the centre $\{\pm I\}$, hence induces an automorphism of $\mathrm{PSL}(2,\mathbb Z/N)$. $\square$

**Step 6 (consequences: Cayley graph, word metric, distributions).**

1. *Cayley graphs.* Conjugation by $D$ is an isomorphism $\mathrm{Cay}(\mathrm{PSL}(2,\mathbb Z/N),\{A^{\pm1},B^{\pm1}\})\cong \mathrm{Cay}(\mathrm{PSL}(2,\mathbb Z/N),\{E_{12}(1)^{\pm1},E_{21}(-1)^{\pm1}\})$; hence the word metric, the diameter, the shell sequence and every ball statistic depend only on $N$ (not on $r,\kappa,\lambda$).

2. *Braid words.* The projection $B_4\to G_N$ sends $s_1,s_3\mapsto A$ and $s_2\mapsto B$; a word of length $L$ in the six letters $s_i^{\pm1}$ maps to a word of length $L$ in $A^{\pm1},B^{\pm1}$, and conversely every word of length $L$ in $A^{\pm1},B^{\pm1}$ lifts (use $s_1$ for $A$, $s_2$ for $B$). Hence the image of the radius-$L$ braid ball equals the ball $B_L(G_N)$ (as a set), and the distribution of a uniform random braid word of length $L$ is the $L$-step random walk on $G_N$ with step distribution $A^{\pm1}$: $1/3$ each and $B^{\pm1}$: $1/6$ each — independent of $(r,\kappa,\lambda)$.

3. *Schmidt spectra.* By §22 Lemma O / Theorem 3 (Theorem 2.6) the Schmidt spectrum of $\rho(\beta)|0\rangle$ depends only on the type $Q(g_\beta)=N/\gcd(C,N)$ of the image $g_\beta=\begin{pmatrix}A&B_0\\C&D_0\end{pmatrix}\in G_N$ (first column $(A,C)$). This type is invariant under $g\mapsto DgD^{-1}$ for $D=\operatorname{diag}(d,1)$, because the first column becomes $(A,Cd^{-1})$ and $\gcd(C,N)$ is unchanged (as $d$ is a unit). For two parameter sets with pairs conjugate to $(E_{12}(1),E_{21}(-1))$ by $D_i=\operatorname{diag}(u_i^{-1},1)$, the automorphism $g\mapsto D_2^{-1}D_1gD_1^{-1}D_2$ is conjugation by $\operatorname{diag}(u_2/u_1,1)$, hence preserves $Q$ and maps the ball $B_L(G_N)$ of one generating pair onto the ball of the other. Therefore the multiset of Schmidt spectra over any ball, and over the length-$L$ words, is independent of $(r,\kappa,\lambda)$ and depends only on $N$. The *set* of spectral values $\{\kappa_Q:Q\mid N\}$ already depends only on $N$ (Theorem 2.6).

4. *Opposite braiding $\lambda=-1$.* All AFT $F$-matrices are real, so $\lambda=-1$ replaces $R$ by $R^{-1}=\bar R$ and $\rho(s_i)$ by $\overline{\rho(s_i)}$ (§22 report §1); the projective generators become $(A^{-1},B^{-1})=(E_{12}(-u),E_{21}(-v))$ with $(-u)(-v)=uv\equiv-1$, so the same conclusion holds.

*Direct check (this audit).* `verify/​universality_​check.py` (rerun, 0.6 s) verifies for all odd $3\le N\le29$ and all admissible $r$ that $uv\equiv-1$ and that the BFS shell sequences of $(E_{12}(u),E_{21}(v))$ are independent of $r$; output `all admissible r for odd N<=29: uv=-1 and shells independent of r: True`. `verify/​verify_​ident.sage` (rerun) verifies $\rho(s_1)=\zeta_0T_a$, $\rho(s_2)=\zeta_0S_cT_aS_c^{-1}$, $H=\kappa S_c$ in $\mathbb Q(\zeta_{8N})$ for all $p\le3$ and all admissible $(r,\kappa,\lambda)$ and $p=4$ with all $(r,\kappa)$ (30 cases, `ALL CHECKS PASSED`).

**Growth series (Theorem 2.10; §25 Theorem 2.2).** With $S=\{E_{12}(1)^{\pm1},E_{21}(-1)^{\pm1}\}$ the shells of $\mathrm{PSL}(2,\mathbb Z)$ are $1,4,12,25,48,96,192,\dots$, with $\mathrm{shell}_d=3\cdot2^d$ ($d\ge4$) and $|B_d|=3\cdot2^{d+1}-6$ ($d\ge3$), via the normal-form length formula.

**Proof.** **Step 0 (presentation and generators).** $\mathrm{PSL}(2,\mathbb Z)=\mathrm{SL}(2,\mathbb Z)/\{\pm I\}\cong\langle x,y\mid x^2=y^3=1\rangle\cong\mathbb Z/2*\mathbb Z/3$, with $x=S=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ and $y=ST=\begin{pmatrix}0&-1\\1&1\end{pmatrix}$. In $\mathrm{SL}(2,\mathbb Z)$:
$$xy=S\cdot ST=(SS)T=-T\equiv T=E_{12}(1)=A,$$
$$yx=ST\cdot S=\begin{pmatrix}-1&0\\1&-1\end{pmatrix}\equiv E_{21}(-1)=B,$$
$$y^{-1}x=y^2x=ST\,ST\,S=\begin{pmatrix}1&-1\\0&1\end{pmatrix}\equiv A^{-1},\qquad xy^{-1}=xy^2=\begin{pmatrix}1&0\\1&1\end{pmatrix}\equiv B^{-1},$$
so in $\mathrm{PSL}(2,\mathbb Z)$
$$A=xy,\qquad A^{-1}=y^{-1}x,\qquad B=yx,\qquad B^{-1}=xy^{-1},\qquad S=\{A^{\pm1},B^{\pm1}\}=\{xy,\ y^2x,\ yx,\ xy^2\}. \tag{2.1}$$
Every element has a unique reduced normal form: a word in the free product, i.e. an alternating string of syllables $x$ and $y^\varepsilon$ with $\varepsilon\in\{1,2\}$. (The matrices $x,y$ generate $\mathrm{SL}(2,\mathbb Z)$ as an amalgam $C_4*_{C_2}C_6$, hence $\mathrm{PSL}(2,\mathbb Z)\cong C_2*C_3$; standard.)

**Step 1 (word length from the normal form).** For a reduced normal form $w$ of syllable length $m\ge1$ define
$$\lambda(w)=\begin{cases}
m/2, & m\ \text{even},\\
(m+1)/2, & m\ \text{odd},\ m\ge3,\ \text{first and last syllable }x,\\
(m+3)/2, & m\ \text{odd},\ \text{first and last syllable }y\ \text{(including }m=1),\\
3, & w=x\ (m=1).
\end{cases}\tag{2.2}$$
(For $m$ odd the first and last syllables have the same type because the types alternate.) Claim: $\lambda(w)=\ell(w)$, the word length with respect to $S$.

*Proof of the claim.* Use the standard criterion: if $\lambda\colon G\to\mathbb Z_{\ge0}$ satisfies $\lambda(1)=0$ and
$$\text{(i)}\quad \lambda(ws)\le\lambda(w)+1\quad(\forall w\in G,\ s\in S),\qquad
\text{(ii)}\quad \forall w\ne1\ \exists s\in S:\ \lambda(ws)=\lambda(w)-1,$$
then $\lambda=\ell$. Indeed (ii) produces, by induction on $\lambda(w)$, a word of length $\lambda(w)$ representing $w$, so $\ell(w)\le\lambda(w)$; and (i) gives $\lambda(w)\le\lambda(1)+\ell(w)=\ell(w)$ by writing $w$ as a product of $\ell(w)$ generators.

*(ii) The descent is explicit.* Let $w=t_1\cdots t_m$ be a reduced normal form.

- $m=2k$ even, $k\ge1$: the pair $t_{2k-1}t_{2k}$ has opposite types, so $g:=t_{2k-1}t_{2k}\in S$ and $wg^{-1}=t_1\cdots t_{2k-2}$ has $2k-2$ syllables, so $\lambda(wg^{-1})=(2k-2)/2=k-1=\lambda(w)-1$.

- $m=2k+1$, first/last syllable $x$, $k\ge2$: $w=x y^{\varepsilon_1}x\cdots x y^{\varepsilon_k}x$. With $s:=xy^{-\varepsilon_k}\in S$ one gets $ws=x y^{\varepsilon_1}x\cdots x y^{\varepsilon_{k-1}}x$ (the top two syllables $y^{\varepsilon_k}x\cdot xy^{-\varepsilon_k}=1$ cancel), which has $2k-1$ syllables and starts/ends in $x$, so $\lambda(ws)=k=\lambda(w)-1$.

- $m=2k+1$, first/last syllable $y$, $k\ge1$: $w=y^{\varepsilon_1}x\cdots x y^{\varepsilon_{k+1}}$. With $s:=y^{-\varepsilon_{k+1}}x\in S$: $ws=y^{\varepsilon_1}x\cdots xy^{\varepsilon_k}$ has $2k-1$ syllables and starts/ends in $y$, so $\lambda(ws)=k+1=\lambda(w)-1$.

- Small cases: $w=x$: $xA=xy=y$ has $\lambda(y)=2$; $w=y$: $yB=y^2x=A^{-1}$ has $\lambda=1$; $w=y^2$: $y^2A^{-1}=yx=B$ has $\lambda=1$; $w=xyx=B^{-1}A^{-1}$: multiply by $A=xy$ gives $xy^2=B^{-1}$, $\lambda=1$; $w=xy^2x=AB$: multiply by $B^{-1}=xy^2$ gives $A$, $\lambda=1$.

*(i) The ascent inequality is a finite check.* Each generator $s=\sigma_1\sigma_2\in S$ has syllable length $2$, and in the free product $\mathbb Z/2*\mathbb Z/3$ only adjacent syllables of equal type interact ($x\cdot x=1$, $y^a y^b=y^{a+b\bmod3}$). Hence for a reduced normal form $w$ the reduced form of $ws$ is obtained by reducing only the last two syllables of $w$ together with $s$; in particular $\lambda(ws)$ depends only on the finite configuration
$$(m,\ \text{type of the first syllable},\ \text{type and exponent of the last two syllables},\ s).$$
The finite verification enumerates *all* reduced normal forms $w$ of syllable length $m\le10$ (this exhausts every such configuration: the reduction is local and, for fixed parity of $m$ and fixed endpoint types, the difference of the two sides of (i) is independent of $m$) and all $4$ generators $s\in S$, and checks (i) and (ii). Result: 0 failures (`work/​psl2z_​formula.py`, output `psl2z_formula.out`: `formula mismatches on ball radius 8: 0`, `local optimality failures (syllable length<=10): 0`); rerun in this audit with identical output (`verify/​my_​psl2z_​formula.out`). $\square$

**Step 2 (normal-form counts).** The number of reduced normal forms of syllable length $m$ with prescribed first/last type is:

| $m$ | first/last | number | $\lambda$ by (2.2) |
|---:|:---:|---:|---:|
| $1$ | $x/x$ | $1$ | $3$ |
| $1$ | $y/y$ | $2$ | $2$ |
| $2k$ ($k\ge1$) | $x/y$ or $y/x$ | $2\cdot 2^{k}$ | $k$ |
| $2k+1$ ($k\ge1$) | $x/x$ | $2^{k}$ | $k+1$ |
| $2k+1$ ($k\ge0$) | $y/y$ | $2^{k+1}$ | $k+2$ |

Reason: the types alternate, so the type at each position is determined by the first type and $m$; the free choices are the exponents $\varepsilon\in\{1,2\}$ of the $y$-syllables. A form of type $x/y$ (resp. $y/x$) of length $2k$ has exactly $k$ syllables of type $y$, giving $2^k$ forms each; a form of type $x/x$ of length $2k+1$ has $k$ syllables of type $y$, giving $2^k$; a form of type $y/y$ of length $2k+1$ has $k+1$, giving $2^{k+1}$. (This table is also printed in the report and reproduced by `psl2z_formula.py`.)

**Step 3 (shells and balls).** Counting the forms with $\lambda(w)=d$:

- $d=1$: $m=2$ forms of type $x/y$ or $y/x$: $2\cdot2^1=4$; no other case contributes (the $m=1$ forms have $\lambda=2,3$). Hence $s_1=4$.

- $d=2$: $m=4$: $2\cdot2^2=8$; $m=3$ type $x/x$: $2^1=2$; $m=1$ type $y/y$: $2$; total $s_2=12$.

- $d=3$: $m=6$: $2\cdot2^3=16$; $m=5$ type $x/x$: $2^2=4$; $m=3$ type $y/y$: $2^2=4$; and $w=x$ ($m=1$): $1$; total $s_3=25$.

- $d\ge4$: $m=2d$ type $x/y$ or $y/x$: $2\cdot 2^d=2^{d+1}$; $m=2d-1$ type $x/x$: $2^{d-1}$; $m=2d-3$ type $y/y$ (with $k=d-2\ge1$): $2^{d-1}$; no other case has $\lambda=d$ (indeed $\lambda(w)=d$ for $m$ even forces $m=2d$, and for $m$ odd $m\in\{2d-1,2d-3\}$, the two possibilities being the $x/x$ case at $2d-1$ and the $y/y$ case at $2d-3$; the exceptional $w=x$ occurs only at $d=3$). Hence
$$s_d=2^{d+1}+2^{d-1}+2^{d-1}=3\cdot 2^d\qquad(d\ge4).$$
Therefore the shells are $1,4,12,25,48,96,192,\dots$ and, for $d\ge3$,
$$|B_d(\mathrm{PSL}(2,\mathbb Z))|=1+4+12+25+\sum_{k=4}^{d}3\cdot2^k=42+3(2^{d+1}-16)=3\cdot 2^{d+1}-6. \tag{2.3}$$
$\square$

*Direct check (this audit).* (a) `verify/​psl2z_​formula.py` rerun reproduces the shells through $d=12$ and (2.3) for $d\le12$. (b) Independent check (`verify/my_checks.py`): BFS in $\mathrm{PSL}(2,\mathbb Z)$ realised by actual $2\times2$ integer matrices (generators $A=\begin{pmatrix}1&1\\0&1\end{pmatrix}$, $B=\begin{pmatrix}1&0\\-1&1\end{pmatrix}$ and their inverses, matrices reduced mod $\pm I$) gives shells $1,4,12,25,48,96,192,384,768,1536$ for $d=0,\dots,9$ and ball sizes $1,5,17,42,90,186,378,762,1530,3066$; combined with the closed forms this confirms $s_d=3\cdot2^d$ and $|B_d|=3\cdot2^{d+1}-6$ for $d\ge3$.

**Finite quotients (Proposition 2.11; §25 Prop. 3.1–3.2).** $d_0(N)=\lceil g(N)/2\rceil$ and $g(N)\in\{2d_0-1,2d_0\}$; $\lceil\log_\varphi N\rceil\le g(N)\le2\lceil\log_2((|G_N|+6)/3)\rceil$ ($\varphi=(1+\sqrt5)/2$). Exact shells, diameter, $d_0$, girth and $Q$-type distributions for all $3\le N\le120$ (`wl_census.json`, `wl_summary.csv`): e.g. $d_0=13$ occurs only at $N=103$; the ball $Q$-distribution converges to the uniform distribution over $G_N$; exact random-walk total-variation tables for $N=3,5,7,9,15$, $L\le12$.

**Proof.** **Setting.** Let $\pi_N\colon\mathrm{PSL}(2,\mathbb Z)\to G_N=\mathrm{PSL}(2,\mathbb Z/N)$ be reduction mod $N$ ($N\ge3$; well defined since $\pm I$ is identified). For $N\ge3$ put
$$d_0(N):=\min\{d:\ |\mathrm{shell}_d(G_N)|\ne|\mathrm{shell}_d(\mathrm{PSL}(2,\mathbb Z))|\},\qquad
g(N):=\min\{\ell(w)>0:\ w\in\ker\pi_N\},$$
where $\ell$ is the word length for $S=\{E_{12}(1)^{\pm1},E_{21}(-1)^{\pm1}\}$ (Theorem 2.10). Recall
$$|G_N|=\frac{N^3}{2}\prod_{q\mid N}\Bigl(1-\frac1{q^2}\Bigr),\qquad |\mathbb P^1(\mathbb Z/N)|=N\prod_{q\mid N}\Bigl(1+\frac1q\Bigr),\qquad \frac{|G_N|}{|\mathbb P^1(\mathbb Z/N)|}=\frac{N\varphi(N)}2 .$$

**(a) Report Lemma 3.1: $d_0(N)=\lceil g(N)/2\rceil$, $g(N)\in\{2d_0-1,2d_0\}$, and $\pi_N$ is injective on $B_{d_0-1}(\mathrm{PSL}(2,\mathbb Z))$.**
If $d<\lceil g/2\rceil$ and $u\ne v\in B_d(\mathrm{PSL}(2,\mathbb Z))$ satisfy $\pi_N(u)=\pi_N(v)$, then $w:=uv^{-1}\in\ker\pi_N$ is nontrivial and $\ell(w)\le\ell(u)+\ell(v)\le2d<g$, contradicting the definition of $g$. Hence $\pi_N$ is injective on $B_d$ and $|\mathrm{shell}_d(G_N)|=|\mathrm{shell}_d(\mathrm{PSL}(2,\mathbb Z))|$ for $d<\lceil g/2\rceil$. Conversely, if $w\in\ker\pi_N$ has length $g$ and $w=s_1\cdots s_g$ with $s_i\in S$, put $a:=\lceil g/2\rceil$; then $u:=s_1\cdots s_a$ and $v:=s_g^{-1}\cdots s_{a+1}^{-1}$ satisfy $w=uv^{-1}$, hence $\pi_N(u)=\pi_N(v)$ and $u\ne v$ ($w\ne1$), while $\ell(u),\ell(v)\le a$. So $\pi_N$ is not injective on $B_a$, whence $|B_a(G_N)|<|B_a(\mathrm{PSL}(2,\mathbb Z))|$; since $\pi_N$ is injective on $B_{a-1}$ (as $a-1<\lceil g/2\rceil$), $|\mathrm{shell}_a(G_N)|=|B_a(G_N)|-|B_{a-1}(G_N)|<|\mathrm{shell}_a(\mathrm{PSL}(2,\mathbb Z))|$. Therefore $d_0=\lceil g/2\rceil$, i.e. $2d_0-1\le g\le2d_0$. $\square$

**(b) Report Proposition 3.2: universal bounds.** For every $N\ge3$
$$\lceil\log_\varphi N\rceil\le g(N)\le 2\Bigl\lceil\log_2\frac{|G_N|+6}{3}\Bigr\rceil,\qquad
\operatorname{diam}(G_N)\ge\Bigl\lceil\log_2\frac{|G_N|+6}{3}\Bigr\rceil-1,\qquad \varphi=\frac{1+\sqrt5}{2}.$$

*(i) Lower bound for $g$.* The matrix $E_{12}(\pm1)$ has $E_{12}(\pm1)^TE_{12}(\pm1)=\begin{pmatrix}1&\pm1\\\pm1&2\end{pmatrix}$ with eigenvalues $\varphi^{\pm2}$, so its singular values are $\varphi^{\pm1}$ and its operator norm is $\varphi$; likewise $\|E_{21}(\pm1)\|=\varphi$. A product of $m$ generators thus has operator norm $\le\varphi^m$, and every matrix entry is bounded by the operator norm. Let $w\in\ker\pi_N$, $w\ne\pm I$, be represented by a product of $m=\ell(w)$ generators; then $w=\pm I+NM$ with $M\in M_2(\mathbb Z)$. Its off-diagonal entries are multiples of $N$; they cannot both vanish, since then $w=\operatorname{diag}(a,d)$ with $ad=1$ forces $w=\pm I$. Hence one entry of $w$ has absolute value $\ge N$, so $N\le\varphi^m$.

*(ii) Upper bound for $g$.* For $m\ge3$ one has $|B_m(\mathrm{PSL}(2,\mathbb Z))|=3\cdot2^{m+1}-6$ (Theorem 2.10). Let $m:=\lceil\log_2((|G_N|+6)/3)\rceil$; since $|G_N|\ge12$ for $N\ge3$, $m\ge3$, so $|B_m|=3\cdot2^{m+1}-6>|G_N|$ (strict, because equality would force $m+1=\log_2((|G_N|+6)/3)$, contradicting the ceiling). Two distinct $u,v\in B_m$ therefore have the same image in $G_N$, and $uv^{-1}\in\ker\pi_N\setminus\{1\}$ has length $\le2m$; hence $g(N)\le2m$.

*(iii) Diameter.* $B_d(G_N)=\pi_N(B_d(\mathrm{PSL}(2,\mathbb Z)))$ has size $\le3\cdot2^{d+1}-6$ for $d\ge3$; at $d=\operatorname{diam}(G_N)$ (which is $\ge3$: for $N\ge4$, $|G_N|\ge24>|B_2|=17$, and $\operatorname{diam}(G_3)=3$ by direct computation) it equals $|G_N|$, giving $|G_N|\le3\cdot2^{d+1}-6$, i.e. $d\ge\lceil\log_2((|G_N|+6)/3)\rceil-1$. $\square$

**(c) The census (computational certificate).** For each $3\le N\le120$ the script `wl_census.py` performs exact BFS in $G_N$ with generating set $\{E_{12}(1)^{\pm1},E_{21}(-1)^{\pm1}\}$ (elements stored as $4$-tuples mod $N$ with $M$ and $-M$ identified by lexicographically least representative). It records: the order $|G_N|$ (asserted equal to $\frac{N^3}{2}\prod_{q\mid N}(1-q^{-2})$); the exact shell sequence, hence the diameter; $d_0$ = first index at which the shell differs from the universal sequence $1,4,12,25,48,96,192,384,768,1536,3072,6144,12288$; the girth, computed as $g=2d_0-1$ if the reduction mod $N$ of the universal shell $d_0$ meets $B_{d_0-1}(G_N)$ and $g=2d_0$ otherwise (this is correct: a kernel element of length $2d_0-1$ splits as $ab$ with $\ell(a)=d_0,\ell(b)=d_0-1$, so $\pi(a)=\pi(b^{-1})\in B_{d_0-1}$; conversely a collision of the universal shell $d_0$ with $B_{d_0-1}$ produces a kernel element of length $\le2d_0-1$); and the cumulative $Q$-counts at every radius, where $Q(g):=N/\gcd(c,N)$ for $c$ the lower-left entry of a representative $g=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ (so $Q$ is the orbit type of §22 Lemma O). *What is enumerated:* all $118$ values $3\le N\le120$; the largest group is $|G_{119}|=822528$ (since $119=7\cdot17$), and e.g. $|G_{103}|=546312$, $|G_{115}|=728640$, $|G_{120}|=552960$ (all matching $\frac{N^3}{2}\prod_{q\mid N}(1-q^{-2})$). *Outcome of the run, reproduced in this audit (byte-identical JSON, log identical modulo timings):*

- for all $3\le N\le120$: $|B_\infty(G_N)|=|G_N|$, $g(N)\in\{2d_0-1,2d_0\}$, $d_0(N)=\lceil g(N)/2\rceil$, and all shells before $d_0$ equal the universal values;

- the first-deficiency radii take values $2,\dots,13$; $d_0=13$ occurs *only* at $N=103$; $d_0=12$ occurs exactly at $N\in\{85,93,104,107,109,114,115\}$;

- both bounds of report Proposition 3.2 hold for all $3\le N\le120$;

- the full-group $Q$-distribution equals $\frac{|G_N|}{|\mathbb P^1(\mathbb Z/N)|}M(Q)$ for every $N$ and every divisor $Q\mid N$, where $M(Q)=\prod_{q^k\parallel N}q^{e_q}$ or $q^{e_q-1}(q-1)$ according to $e_q=v_q(Q)=k$, $1\le e_q<k$, or $e_q=0$ (factor $1$) (this is the §22 Theorem 3 formula; verified in this audit by `verify/my_checks.py` against `wl_census.json`: 0 mismatches);

- examples of the ball $Q$-distribution: $N=9$: $L=0\!:\{1{:}1\}$, $L=1\!:\{1{:}3,9{:}2\}$, $L=2\!:\{1{:}5,9{:}12\}$, $L=3\!:\{1{:}7,3{:}4,9{:}31\}$, $L=4\!:\{1{:}9,3{:}16,9{:}65\}$, $L=5\!:\{1{:}9,3{:}36,9{:}127\}$, $L=6\!:\{1{:}17,3{:}54,9{:}195\}$, $L=8\!:\{1{:}27,3{:}54,9{:}243\}$ (the full uniform values); $N=15$: $L=10$: $\{1{:}60,3{:}180,5{:}298,15{:}888\}$ (1426 of 1440 elements), $L=11$: $\{1{:}60,3{:}180,5{:}300,15{:}900\}$; $N=25$: $L=10$: $\{1{:}113,5{:}578,25{:}3545\}$, $L=18$: $\{1{:}250,5{:}1000,25{:}6250\}$. (All reproduced from `verify/​wl_​census.json`; the table `wl_summary.csv` is the derived per-$N$ summary and is reproduced by this audit from `wl_census.json`.)

**(d) Random-walk distribution over braid words (computational certificate).** If one draws uniformly a braid *word* of length $L$ in the six letters $s_1^{\pm1},s_2^{\pm1},s_3^{\pm1}$, its image in $G_N$ is the $L$-step walk with step distribution: $A^{\pm1}$ each with probability $1/3$ ($s_1,s_3\mapsto A$), $B^{\pm1}$ each with probability $1/6$ ($s_2\mapsto B$). `wl_randomwalk.py` computes the exact integer counts (out of $6^L$) and the $Q$-marginal total-variation distance $\mathrm{TV}_Q(L)=\frac12\sum_{Q\mid N}|p_L(Q)-M(Q)/|\mathbb P^1(\mathbb Z/N)||$ for $N\in\{3,5,7,9,15\}$, $L\le12$. Reproduced values:

| $N$ | $\mathrm{TV}_Q(0)$ | $\mathrm{TV}_Q(2)$ | $\mathrm{TV}_Q(4)$ | $\mathrm{TV}_Q(8)$ | $\mathrm{TV}_Q(12)$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 0.7500 | 0.2500 | 0.0880 | 0.0109 | 0.0014 |
| 5 | 0.8333 | 0.3333 | 0.1343 | 0.0220 | 0.0036 |
| 7 | 0.8750 | 0.3750 | 0.1698 | 0.0375 | 0.0086 |
| 9 | 0.9167 | 0.4167 | 0.2114 | 0.0657 | 0.0229 |
| 15 | 0.9583 | 0.4583 | 0.2840 | 0.1740 | 0.0967 |

(Exact integer example: $N=9$, $L=3$, counts $(Q{=}1,Q{=}3,Q{=}9)=(80,6,130)$ out of $216$ words.) Rerun in this audit: output identical (`verify/​my_​wl_​randomwalk.out`).

**Six-anyon sector (Theorem 2.12; §25 Theorem 4.3).** $\dim\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes6})=(N^2+1)/2$; the exact $B_6$ braid matrices for $p=1,2,3,4$ are unitary and satisfy the braid relations; the vacuum orbit has size $(N+1)(N^2+1)=|\mathbb P^3(\mathbb Z/N)|$ for $N=3,5,7$ ($40,156,400$) and $1080$ for $N=9$, and spans $V$; for $N=3$ the projective braid image has order $25920=|\mathrm{PSp}(4,3)|$. All $3|3$ Schmidt spectra are rational and flat on their support $r\mid N$: $\kappa_r^{(6)}=(1/r)^{\times r}\oplus0^{N-r}$, with multiplicities $N=3:\{1{:}16,\,3{:}24\}$, $N=5:\{1{:}36,\,5{:}120\}$, $N=7:\{1{:}64,\,7{:}336\}$, $N=9:\{1{:}144,\,3{:}288,\,9{:}648\}$. Conjecture: for all odd $N$ the vacuum orbit is in bijection with the Lagrangian subgroups of $(\mathbb Z/N)^4$ and the projective image is $\mathrm{PSp}(4,\mathbb Z/N)$.

**Proof.** **(a) Dimension formula (proved for all odd $N$).** Write $\sigma=\psi_+$. The AFT fusion rules (§22 report §1) give
$$\sigma\otimes\sigma=\mathbf 1\oplus\bigoplus_{i=1}^{p}\phi_i,\qquad \phi_i\otimes\sigma=\psi_+\oplus\psi_-=\sigma\oplus\psi_- .$$
Hence $\sigma^{\otimes3}=\sigma\otimes\sigma^{\otimes2}=\sigma\oplus\bigoplus_{i=1}^{p}(\sigma\oplus\psi_-)=(p+1)\psi_+\oplus p\,\psi_-$. All simples of $\mathcal M(p;r,\kappa,\lambda)$ are self-dual, so $\operatorname{Hom}(\mathbf 1,\sigma^{\otimes6})\cong\operatorname{Hom}(\sigma^{\otimes3},(\sigma^{\otimes3})^*)\cong\operatorname{End}(\sigma^{\otimes3})$, of dimension
$$\dim\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes6})=(p+1)^2+p^2=2p^2+2p+1=\frac{N^2+1}{2}\qquad (N=2p+1). \qquad\square$$

**(b) The $3|3$ basis and the Schmidt blocks.** Stay with $\sigma=\psi_+$. The $3|3$ basis is
$$B_{3|3}=\{(f,h,k):\ f\in\operatorname{chan}(\sigma,\sigma),\ h\in\operatorname{chan}(f,\sigma),\ k\in\operatorname{chan}(h,\sigma)\cap\operatorname{chan}(\sigma,\sigma)\},$$
i.e. the left comb $(a_1a_2)a_3\to h$ and the right pair $a_5a_6\to k$ with $k\in h\otimes a_4$ (§4.2 of the report). For fixed $h$, the pairs $(f,k)$ form a product basis $\operatorname{Hom}(h,\sigma^{\otimes3})\otimes\operatorname{Hom}(h,\sigma^{\otimes3})$ (self-duality), so $|B_{3|3}|=\sum_h m_h^2=(p+1)^2+p^2=(N^2+1)/2$ with multiplicities $m_{\psi_+}=p+1$, $m_{\psi_-}=p$; in particular $\sum_h m_h=N$. The $3|3$ cut of a state $v\in V$, $v=\sum_{(f,h,k)}c_{f,h,k}\,e_{f,h,k}$, is the block decomposition by $h$: the Schmidt coefficients of $v$ are the singular values of the blocks $C^{(h)}=(c_{f,h,k})_{f,k}$, i.e. the squared Schmidt coefficients are the eigenvalues of $C^{(h)}C^{(h)\dagger}$ (there are $\sum_hm_h=N$ of them).

**(c) The $B_6$ braid matrices (exact matrices, and unitary/braid relations).** The generators $\rho(s_i)\in U(V)$, $i=1,\dots,5$, are obtained from the AFT $F$- and $R$-symbols by the standard recoupling formulas (implemented in `braid6.py`): $s_1$ acts diagonally by $R^{\sigma\sigma}_f$; $s_5$ diagonally by $R^{\sigma\sigma}_k$; $s_2$ block-diagonally in $(h,k)$ by $F^{\sigma\sigma\sigma}_h\,\operatorname{diag}(R^{\sigma\sigma}_g)\,F^{\sigma\sigma\sigma\,-1}_h$; $s_3$ block-diagonally in $(f,k)$ by $F^{f\sigma\sigma}_k\operatorname{diag}(R^{\sigma\sigma}_g)F^{f\sigma\sigma\,-1}_k$; $s_4$ block-diagonally in $(f,h)$ by $F^{h\sigma\sigma}_k\operatorname{diag}(R^{\sigma\sigma}_g)F^{h\sigma\sigma\,-1}_k$. The AFT $R$-symbols are $R^{ab}_c=\sigma_1(a,b,c)\sigma_2(a,b,c)e^{\pi i(h_a+h_b-h_c)}$ with the AFT sign $\varepsilon_i=(-1)^{s_i}$ and the twists of §22 report §1; the $F$-matrices are the AFT $F$-symbols (the $H=\kappa S_c$ block, $F^{\phi_i\phi_i\phi_i}_{\phi_i}=C$, $F^{\phi_i\phi_j\phi_i}_{\phi_j}=B$, $F^{\phi_i\phi_i\phi_j}_{\phi_j}=A$, and the $\psi$-, $\varepsilon$-blocks, `meta_F.py`).
*Certificate.* Arithmetic is exact in the cyclotomic field $K=\mathbb Q(\zeta_{8N})$ (`verify6_braid.sage`). For each $p\in\{1,2,3,4\}$ ($N=3,5,7,9$) it builds the five matrices, converts them to $K$ (replacing $\overline{}$ by the Galois automorphism $z\mapsto z^{-1}$) and verifies: (i) $M M^\dagger=I$ for all five; (ii) the braid relations $s_is_{i+1}s_i=s_{i+1}s_is_{i+1}$ for $i=1,2,3$ and $s_is_j=s_js_i$ for $|i-j|\ge2$. Output (rerun in this audit, identical): $p=1$: dim $5$, unitary True, braid True; $p=2$: dim $13$; $p=3$: dim $25$; $p=4$: dim $41$; all True. $\square$

**(d) The vacuum orbit (exact BFS).** The vacuum state is $e_0=e_{(1,\sigma,1)}$ (the two outer channels trivial and the middle channel $\sigma$). `certify6_cut33.sage` computes the orbit of the ray $[e_0]$ under $\{\rho(s_i)^{\pm1}\}_{i=1}^{5}$ by exact BFS in $K$-vector space (rays normalised by their first non-zero coordinate). Result (rerun, identical):

| $N$ | $\dim V$ | orbit size | $|\mathbb P^3(\mathbb Z/N)|$ | rank of orbit vectors | failures |
|---:|---:|---:|---:|---:|---:|
| 3 | 5 | 40 | 40 | 5 | 0 |
| 5 | 13 | 156 | 156 | 13 | 0 |
| 7 | 25 | 400 | 400 | 25 | 0 |
| 9 | 41 | 1080 | 1080 | 41 | 0 |

Here $|\mathbb P^3(\mathbb Z/N)|=N^3\prod_{q\mid N}(1+q^{-1}+q^{-2}+q^{-3})$, which equals $(N+1)(N^2+1)$ for prime $N$ (giving $40,156,400$) and equals $1080$ for $N=9$ (while $(9+1)(9^2+1)=820$; the paper's formula $(N+1)(N^2+1)$ is asserted only for $N=3,5,7$). The last column ("rank") is the dimension of the linear span of the orbit; it equals $\dim V$ in all four cases.

*Finiteness of the projective image for $N=3$.* For $N=3$ the exact BFS in $\mathbb Q(\zeta_{24})$ computes the projective group generated by the five matrices to have order $25920=|\mathrm{PSp}(4,3)|$ (`group6_p1.sage`). For $N=5,7,9$ the orbit and spectrum computations are exact BFS on rays and do not require an a priori finiteness statement; note that a finite spanning orbit does not by itself force a projective group to be finite (e.g. $\langle\operatorname{diag}(t,1),\text{swap}\rangle$ has the finite spanning orbit $\{[e_1],[e_2]\}$). $\square$

**(e) The case $N=3$: projective image order.** `group6_p1.sage` runs BFS on the projective group generated by the five matrices (projective keys: matrices normalised by their first non-zero entry) in $\mathbb Q(\zeta_{24})$ and obtains $|P|=25920$. This equals $|\mathrm{PSp}(4,3)|=|\mathrm{Sp}(4,3)|/2=3^4(3^2-1)(3^4-1)/2=81\cdot8\cdot80/2=25920$. It is the only case in which the projective order is computed. $\square$

**(f) The exact $3|3$ Schmidt spectra (exact characteristic polynomials).** For every orbit state $v$ (a representative of each of the $40,156,400,1080$ rays), `certify6_cut33.sage` computes in $K=\mathbb Q(\zeta_{8N})$ the normalised Gram blocks $G^{(h)}=C^{(h)}C^{(h)\dagger}/\sum|c|^2$ for $h\in\{\psi_+,\psi_-\}$ and the characteristic polynomial $P_v(x)=\prod_h\operatorname{charpoly}(G^{(h)})(x)\in K[x]$, and compares $P_v$ with the candidate polynomials
$$x^{N-r}\Bigl(x-\frac1r\Bigr)^r,\qquad r\mid N$$
(degree $N$, $r$ non-zero eigenvalues $1/r$). Result (rerun, identical, `bad=0`):

| $N$ | orbit size | $r=1$ | $r=3$ | $r=5$ | $r=7$ | $r=9$ | failures |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 40 | 16 | 24 | — | — | — | 0 |
| 5 | 156 | 36 | — | 120 | — | — | 0 |
| 7 | 400 | 64 | — | — | 336 | — | 0 |
| 9 | 1080 | 144 | 288 | — | — | 648 | 0 |

Thus every $3|3$ Schmidt spectrum is flat on its support of size $r\mid N$: $\kappa^{(6)}_r=(1/r)^{\times r}\oplus 0^{\times(N-r)}$. The multiplicities sum correctly: $16+24=40$, $36+120=156$, $64+336=400$, $144+288+648=1080$. For $N=3,5,7$ (prime) only $r=1$ and $r=N$ occur, with multiplicities $(N+1)^2$ and $N(N^2-1)$ (e.g. $N=5$: $36$ and $120$); for $N=9$ the intermediate divisor $r=3$ occurs with multiplicity $288$. $\square$

**(g) The conjecture (open).** *For every odd $N$ the vacuum orbit is in equivariant bijection with the Lagrangian subgroups of $(\mathbb Z/N)^4$ (size $N^3\prod_{q\mid N}(1+q^{-1}+q^{-2}+q^{-3})$) and the projective braid image is $\mathrm{PSp}(4,\mathbb Z/N)$.* Proved only in the cases $N\in\{3,5,7,9\}$ (orbit size and spanning by the table above; group order only for $N=3$). The flat spectra with support $r\mid N$ and the multiplicity formula at composite $N$ are likewise open beyond $N\le9$.

**Other tuples and product categories (§25).** For $N=3,5,7,9$ the all-$\psi_-$ four-anyon orbit has the same orbit size and Schmidt-spectrum distribution as $\psi_+^{\otimes4}$. For $\mathrm{Ising}\boxtimes\mathrm{Ising}$ the orbit of $6$ states splits into $2$ product and $4$ maximally entangled $(1/4)^{\times4}$ states; weighted by the $192$ Ising group elements the counts are $64/128$. A product-category Schmidt tensor rule gives a gap at least the product of the factor gaps.

**Proof remarks.** (i) The $\psi_-$ comparison is a finite certificate at $(r,\kappa,\lambda)=(1,1,1)$: `psi4_compare.sage` builds both $B_4$ representations from the AFT $F/R$ data and finds orbit sizes $4,6,8,12$ and the same spectra for $\psi_+^{\otimes4}$ and $\psi_-^{\otimes4}$. (ii) For $\mathrm{Ising}\boxtimes\mathrm{Ising}$ the Ising $B_4$ matrices give an orbit of $6$ rays with spectra $(1/2,1/2)$ (4 rays) and $(0,1)$ (2 rays) and group order $192$ (`ising_prod.sage`); on the product the $2|2$ Schmidt coefficients are the pairwise products, giving $2$ product states $(1,0,0,0)$ and $4$ states $(1/4)^{\times4}$, and weighting the six rays by the $192$ group elements (stabiliser of order $32$) gives $64/128$. (iii) The product-category gap rule: if $|\psi\rangle=\sum_i\lambda_i^{1/2}|i\rangle_A|i\rangle_B$ and $|\varphi\rangle=\sum_j\mu_j^{1/2}|j\rangle_{A'}|j\rangle_{B'}$ then $|\psi\rangle\otimes|\varphi\rangle=\sum_{i,j}(\lambda_i\mu_j)^{1/2}|ij\rangle_{AA'}|ij\rangle_{BB'}$ is a Schmidt decomposition, so the squared Schmidt coefficients are $\{\lambda_i\mu_j\}$ and the gap is at least the product of the factor gaps.

**Fidelity and query remark (Proposition 2.13; §25 Prop. 6.1).** On the four-anyon $2|2$ cut, $\rho_0=|\mathbf 0\rangle\langle\mathbf 0|$ and any type-$Q=N$ orbit state have fidelity $F(\rho_0,\rho_1)=\langle\mathbf 0|\rho_1|\mathbf 0\rangle=1/N$; the Helstrom error is exactly $P_e=1/(2N)$ (and $P_e^{(k)}=\frac12N^{-k}$ for $k$ copies). The precision $\eta=\Theta(1/N)$ is intrinsic to eigenvalue estimation, not a state-copy lower bound; chirality is invisible to every orbit-level Schmidt statistic by Theorem 2.1.

**Proof.** **Setup.** Consider the $2|2$ cut of $\psi_+^{\otimes4}$: $V=\operatorname{Hom}(\mathbf 1,\psi_+^{\otimes4})\cong\bigoplus_{c}\operatorname{Hom}(c,\sigma\otimes\sigma)\otimes\operatorname{Hom}(c,\sigma\otimes\sigma)$, where $c$ runs over $\mathbf 1,\phi_1,\dots,\phi_p$ (each multiplicity $1$, since $\sigma\otimes\sigma=\mathbf 1\oplus\bigoplus_i\phi_i$). In the orthonormal basis $e_0,\dots,e_p$ a state is $|v\rangle=\sum_{i=0}^p c_i\,e_i=\sum_i c_i\,|i\rangle_{12}|i\rangle_{34}$ (Schmidt decomposition across the $2|2$ cut), so its reduced density matrix on strands $1,2$ is
$$\rho_1=\rho_{12}=\sum_{i=0}^p|c_i|^2\,|i\rangle\langle i| .$$
The product (vacuum) state $|0\rangle=e_0=|0\rangle_{12}|0\rangle_{34}$ has $\rho_0=|0\rangle\langle0|$.

**Step 1 (the coefficients of a type-$Q=N$ state).** By §22 Lemma O, a vacuum-orbit state of type $Q\mid N$ is, in the theta model $E_N$ (even functions on $\mathbb Z/N$ with $e_0=\delta_0$, $e_j=(\delta_j+\delta_{-j})/\sqrt2$), a function $v$ supported on the subgroup $P\mathbb Z/N$ with $P=\gcd(C,N)$ (so the support has cardinality $Q=N/P$), with $|v(x)|^2=1/Q$ on the support. For type $Q=N$: $P=1$, the support is all of $\mathbb Z/N$, and $|v(x)|^2=1/N$ for every $x$. Orbit states are even ($v(-x)=v(x)$, because $T_b$ and $S_c$ preserve $E_N$), hence
$$|c_0|^2=|v(0)|^2=\frac1N,\qquad |c_j|^2=\Bigl|\frac{v(j)+v(-j)}{\sqrt2}\Bigr|^2=2|v(j)|^2=\frac2N\quad(1\le j\le p),$$
and $\sum_i|c_i|^2=\frac1N+p\cdot\frac2N=\frac{N}{N}=1$. Thus
$$\rho_1=\frac1N|0\rangle\langle0|+\frac2N\sum_{j=1}^p|j\rangle\langle j| ,$$
the *same* diagonal matrix for every type-$Q=N$ orbit state (so the uniform mixture over all such states has the same $\rho_1$).

**Step 2 (fidelity).** Since $\rho_0$ is pure, $F(\rho_0,\rho_1)=\bigl(\operatorname{Tr}\sqrt{\sqrt{\rho_0}\rho_1\sqrt{\rho_0}}\bigr)^2=\langle0|\rho_1|0\rangle=|c_0|^2=1/N$. Hence $F(\rho_0,\rho_1)=\langle\mathbf 0|\rho_1|\mathbf 0\rangle=1/N$, as stated. $\square$

**Step 3 (trace distance and Helstrom error).** In the orthonormal basis $e_0,\dots,e_p$,
$$\rho_0-\rho_1=\operatorname{diag}\Bigl(1-\frac1N,\,-\frac2N,\dots,-\frac2N\Bigr),$$
so
$$\|\rho_0-\rho_1\|_1=\Bigl(1-\frac1N\Bigr)+p\cdot\frac2N=2-\frac{2}{N}=2\Bigl(1-\frac1N\Bigr),\qquad D(\rho_0,\rho_1):=\tfrac12\|\rho_0-\rho_1\|_1=1-\frac1N .$$
The minimum-error (Helstrom) probability for equal priors is
$$P_e=\frac{1-D}{2}=\frac{1}{2N},$$
so the bound $P_e\le 1/(2N)$ of the paper holds with equality.
Numerically $P_e=1/6,1/10,1/14,1/18$ for $N=3,5,7,9$ (`verify/my_numbers.py`). $\square$

**Step 4 ($k$ copies).** For $k$ copies, $\rho_0^{\otimes k}=|0^k\rangle\langle0^k|$ and $\rho_1^{\otimes k}$ is diagonal in the product basis $\{e_{i_1}\otimes\cdots\otimes e_{i_k}\}$ with entries $\prod_t|c_{i_t}|^2$; the $(0,\dots,0)$ entry is $N^{-k}$, all entries are $\ge0$ and sum to $1$. Hence
$$\|\rho_0^{\otimes k}-\rho_1^{\otimes k}\|_1=2(1-N^{-k}),\qquad D_k=1-N^{-k},\qquad P_e^{(k)}=\frac{1}{2}N^{-k}.$$
So $P_e^{(k)}=\frac12N^{-k}$: the bound stated in the paper holds with equality. $\square$

**Step 5 (the "precision" remark).** By §22 Theorem 3 / Theorem 2.6, the squared Schmidt coefficients of every orbit state are $0$ or $\ge1/N$ (the minimal non-zero one is $1/N$), and distinct orbit spectra differ by at least $1/N^2$. Hence an additive-error estimate of the squared Schmidt eigenvalues with error $\eta<1/(2N)$ decides "product vs. entangled", and $\eta<1/(2N^2)$ identifies the spectrum (§22 report §4.1). This concerns the precision of *eigenvalue estimation*; it is not a lower bound on the number of state copies, as Step 3 shows: a single copy already distinguishes $\rho_0$ from $\rho_1$ with error exactly $1/(2N)$. "Chirality is invisible to every orbit-level Schmidt statistic by Theorem 2.1" is Theorem 2.1 of the paper (reversal invariance, §17 Theorem 1) and is not re-proved here. $\square$

*Direct check (this audit).* `verify/​my_​theta_​orbit.sage` constructs the theta-model operators $T_a$, $S_cT_aS_c^{-1}$ over $\mathbb Q(\zeta_N)$ for $N=3,5,7,9$ ($r=1$), computes the orbit of $\delta_0$ and, for every orbit state, verifies (i) the support has cardinality $Q=N/\gcd(C,N)$ where $(A,C)$ is the first column of the corresponding $\mathrm{SL}(2,\mathbb Z/N)$ matrix, and (ii) $|v(x)|^2=1/Q$ on the support; output: $N=3$: orbit $4$, $Q$-stats $\{1{:}1,3{:}3\}$; $N=5$: orbit $6$, $\{1{:}1,5{:}5\}$; $N=7$: orbit $8$, $\{1{:}1,7{:}7\}$; $N=9$: orbit $12$, $\{1{:}1,3{:}2,9{:}9\}$, `bad 0` in all four cases. This confirms $|c_0|^2=|v(0)|^2=1/N$ for the type-$Q=N$ states. The arithmetic of Steps 3–4 is checked in `verify/my_numbers.py`.

*Status and open (§25).* The $\mathrm{PSp}(4,\mathbb Z/N)$ and Lagrangian-orbit conjecture, the multiplicities at composite $N$, mixed tuples $(\psi_+,\psi_+,\psi_-,\psi_-)$ (which need the full $4$-anyon Racah matrix), $n>6$, other cuts, non-product categories, unconditional query lower bounds and an exact diameter/girth formula for $\mathrm{PSL}(2,\mathbb Z/N)$ remain open. Certificates: `.ultramath/​smxtlhid8/​m2/​work/​` (`psl2z_formula.py`, `universality_​check.py`, `wl_census.py`, `wl_randomwalk.py`, `braid6.py`, `verify6_braid.sage`, `certify6_cut33.sage`, `group6_p1.sage`, `psi4_compare.sage`, `ising_prod.sage`).


## 3. Fixed-tuple signatures and centre factor swaps

### 3.1 Signatures from $\mathbb Z_2^T$ structures

Let $(\sigma,\alpha)$ be a $\mathbb Z_2^T$ structure on a UMTC $\mathcal C$, $K=K_\sigma$ the set of $\sigma$-fixed simples, and for a fixed tuple $\mathbf a=(a_1,\dots,a_n)$ let $V=\operatorname{Hom}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$ and $U$ the involution induced by $\alpha$ (after averaging the positive Hermitian form, if necessary). Then
$$[v,w]_\sigma=\langle v,Uw\rangle,\qquad p+q=\dim V,\qquad p-q=\operatorname{Tr}U .$$

### 3.2 Centre factor-swap signatures

**Theorem 3.1 (all product-form factor swaps; §7).** *Let $\mathcal C$ be a UMTC and $g\in\operatorname{Aut}^{\mathrm{br}}(\mathcal C)$. On $Z(\mathcal C)=\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ put $\sigma_g(a,b)=(g^{-1}b,ga)$. Then $\sigma_g$ is an anti-braided involution and for every tuple of $\sigma_g$-fixed simples $X_i=(a_i,ga_i)$, with $V=\operatorname{Hom}_{Z(\mathcal C)}(\mathbf 1,X_1\otimes\cdots\otimes X_n)$ and $U$ the involution induced by $\sigma_g$ (after averaging the positive form), one has $\dim V=M^2$, $\operatorname{Tr}U=M$, where $M=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$; hence*
$$(p,q)=\Bigl(\frac{M(M+1)}2,\ \frac{M(M-1)}2\Bigr).$$
*Taking $g=\mathrm{id}$ and $a_1=\cdots=a_n=a$ is Corollary `cor:centresig`.*

**Proof.** Let $\mathcal C$ be a UMTC and $g\in\operatorname{Aut}^{\mathrm{br}}(\mathcal C)$. On $Z(\mathcal C)\simeq\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ the braiding is
  $$c_{(a,b),(a',b')}=c_{\mathcal C}(a,a')\otimes c_{\mathcal C}(b',b)^{-1}.$$
  Let $\tau(a,b)=(b,a)$ be the factor swap. Then $\tau$ is anti-braided: applying $\tau$ to $c_{(a,b),(a',b')}$ gives $c_{\mathcal C}(b',b)^{-1}\otimes c_{\mathcal C}(a,a')$, while
  $$c_{\tau(a',b'),\tau(a,b)}^{-1}=c_{(b',a'),(b,a)}^{-1}=\bigl(c_{\mathcal C}(b',b)\otimes c_{\mathcal C}(a,a')^{-1}\bigr)^{-1}=c_{\mathcal C}(b',b)^{-1}\otimes c_{\mathcal C}(a,a'),$$
  which is the same morphism (the two tensor factors are interchanged by $\tau$). The functor $g\boxtimes g^{-1}$ is braided: $g$ is braided, hence also $g^{-1}$, and $g\colon\mathcal C^{\mathrm{rev}}\to\mathcal C^{\mathrm{rev}}$ is braided because $g(c_{a',a}^{-1})=g(c_{a',a})^{-1}=c_{ga',ga}^{-1}$. Therefore
  $$\sigma_g:=\tau\circ(g\boxtimes g^{-1})=(g^{-1}\boxtimes g)\circ\tau,\qquad \sigma_g(a,b)=(g^{-1}b,ga),$$
  is anti-braided (composition of an anti-braided equivalence with a braided equivalence). Moreover
  $$\sigma_g^2(a,b)=\sigma_g(g^{-1}b,ga)=(g^{-1}(ga),\,g(g^{-1}b))=(a,b),$$
  and similarly on morphisms, so $\sigma_g$ is an anti-braided involution. (The coherence is the canonical isomorphism $\sigma_g^2\cong\mathrm{id}$; if $g$ is strict it is the identity. See the caveat on $\alpha$ below.)

  A simple $X=(a,b)$ is $\sigma_g$-fixed iff $g^{-1}b=a$, i.e. $b=ga$; hence the fixed tuples appearing in the statement are $X_i=(a_i,ga_i)$. Put
  $$A:=a_1\otimes\cdots\otimes a_n.$$
  Since $g$ is monoidal, $X_1\otimes\cdots\otimes X_n=(A,gA)$ (using the canonical identification $ga_1\otimes\cdots\otimes ga_n\cong gA$). In the product category,
  $$V=\operatorname{Hom}_{\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}}(\mathbf 1\boxtimes\mathbf 1,(A,gA))
  \cong \operatorname{Hom}_{\mathcal C}(\mathbf 1,A)\otimes\operatorname{Hom}_{\mathcal C^{\mathrm{rev}}}(\mathbf 1,gA)=:W_a\otimes W_{ga}.$$
  The category $\mathcal C^{\mathrm{rev}}$ has the same monoidal structure as $\mathcal C$ (only the braiding is inverted), so $\dim W_{ga}=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,gA)=\dim\operatorname{Hom}_{\mathcal C}(g^{-1}\mathbf 1,A)=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,A)=M$, because $g$ is an equivalence with $g(\mathbf 1)\cong\mathbf 1$. Thus $\dim V=M^2$.

  We compute the action of $\sigma_g$ on $V$. For $u\in W_a$ and $v\in W_{ga}$ (viewed as morphisms $\mathbf 1\to A$ and $\mathbf 1\to gA$), the element $u\otimes v$ corresponds to the morphism $\mathbf 1=\mathbf 1\otimes\mathbf 1\xrightarrow{u\otimes v}A\otimes gA=(A,gA)$. Using $\sigma_g=(g^{-1}\boxtimes g)\circ\tau$: first $\tau(u\otimes v)=v\otimes u\colon\mathbf 1\to gA\otimes A=\tau(A,gA)$, then $(g^{-1}\boxtimes g)(v\otimes u)=g^{-1}(v)\otimes g(u)\colon\mathbf 1\to A\otimes gA$. Hence
  $$U(u\otimes v)=g^{-1}(v)\otimes g(u).$$
  Let $G=g_*\colon W_a\to W_{ga}$ and $H=G^{-1}\colon W_{ga}\to W_a$; then $U=(H\otimes G)\circ\mathrm{flip}$, where $\mathrm{flip}(u\otimes v)=v\otimes u$. Choose bases $\{e_i\}_{i=1}^M$ of $W_a$ and $\{f_\alpha\}_{\alpha=1}^M$ of $W_{ga}$ with
  $$Ge_i=\sum_\alpha G_{\alpha i}f_\alpha,\qquad Hf_\alpha=\sum_j H_{j\alpha}e_j.$$
  Then
  $$U(e_i\otimes f_\alpha)=Hf_\alpha\otimes Ge_i=\sum_{j,\beta}H_{j\alpha}G_{\beta i}\,e_j\otimes f_\beta,$$
  so the diagonal coefficient of $e_i\otimes f_\alpha$ is $H_{i\alpha}G_{\alpha i}$ and
  $$\operatorname{Tr}U=\sum_{i,\alpha}H_{i\alpha}G_{\alpha i}=\operatorname{Tr}(HG)=\operatorname{Tr}(\mathrm{id}_{W_a})=M.$$
  (This is the standard identity $\operatorname{Tr}((H\otimes G)\circ\mathrm{flip})=\operatorname{Tr}(HG)$; it was also checked exactly on random unimodular matrices in `check_b3.py` §A.) Moreover
  $$U^2(u\otimes v)=U\bigl(g^{-1}v\otimes gu\bigr)=g^{-1}(gu)\otimes g(g^{-1}v)=u\otimes v,$$
  so $U$ is an involution; after averaging the positive form it is unitary and Hermitian (Proposition `prop:fixedsig`), hence diagonalizable with eigenvalues $\pm1$. Therefore its signature $(p,q)$ satisfies $p+q=\dim V=M^2$ and $p-q=\operatorname{Tr}U=M$, whence
  $$p=\frac{M^2+M}{2}=\frac{M(M+1)}{2},\qquad q=\frac{M^2-M}{2}=\frac{M(M-1)}{2},\qquad (p,q)=\Bigl(\frac{M(M+1)}2,\frac{M(M-1)}2\Bigr).$$
  Taking $g=\mathrm{id}$ and $a_1=\cdots=a_n=a$ gives $X_i=(a,a)$, $M=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,a^{\otimes n})$ and $U$ the ordinary flip on $W\otimes W$, with $+1$-eigenspace $\mathrm{Sym}^2W$ of dimension $M(M+1)/2$ and $-1$-eigenspace $\Lambda^2W$ of dimension $M(M-1)/2$: this is Corollary `cor:centresig`. $\square$

**What the factor-swap signature detects (§7).** It is determined by $M$ alone (hence by the fusion ring), is positive semidefinite (zero iff $M=0$, positive definite iff $M=1$, indefinite iff $M\ge2$), and detects neither chirality, nor fusion multiplicities beyond $M$, nor Frobenius–Schur indicators. Explicit examples: on $A=\mathbb Z_2^2$, $q_{\mathrm{ch}}=(x^2+y^2)/4$ (chiral, no anti-isometry, global Frobenius–Schur indicators $|G_n|^2/|A|=1,0,1,4,1,0$, where $G_n=\sum_a\theta_a^n$) and $q_{\mathrm{hyp}}=xy/2$ (non-chiral, indicators $1,4,1,4,1,4$) have identical factor-swap signatures; Ising ($\sigma$, $n=4$: $M=2$) and Fibonacci ($\tau$, $n=4$: $M=2$) both give $(3,1)$ despite different fusion rings.

**Coherence $\alpha$ (§7).** For fixed $\sigma$ the operator $U$ on $V$ is independent of $\alpha$ (which only enters $U^2=\prod_i\alpha_{a_i}=1$): in the toric code all four Kramers characters give the same $(1,0)$/$(0,0)$ signatures while $Z(\mathbb{RP}^4)=+1,+1,+1,-1$.

**Other $\mathbb Z_2^T$ structures (§7).** For an involution $\pi$ permuting factors, the trace of $U$ is $\prod_{\text{2-cycles}}d_c\cdot\prod_{\text{fixed }k}\operatorname{Tr}A_k$; free permutations give the $M(M\pm1)/2$ family, fixed factors can give negative signatures. For the canonical time-reversal $\tau_T$ on a double $D(G)$ and the two-copy tuple $(X,X)$ with $X=(1,\pi)$ self-dual, $V=\operatorname{Hom}_{D(G)}(\mathbf 1,X\otimes X)$ is 1-dimensional and $U=\nu_\pi$ (the Frobenius–Schur indicator): for $G=Q_8$ and $\pi$ the 2-dimensional Pauli representation $\nu=-1$ and the signature is $(0,1)$, against $(1,0)$ for $\pi$ trivial. On $Z(D(Q_8))$, the factor swap $\tau_0$ gives $(1,0)$ on the fixed simple $((1,\pi_2),(1,\pi_2))$, while $\tau_T\boxtimes\tau_T$ gives $(0,1)$ on $((1,\pi_2),(1,\mathbf 1))$.

## 4. Anomaly signatures and weights

Let $(\sigma,\alpha)$ be a $\mathbb Z_2^T$ structure on $\mathcal C$, $K=K_\sigma$, $\eta\colon K\to\{\pm1\}$ a Kramers character.

**Theorem 4.1 (Kramers signature; §12 Theorem A).** *With $D_\eta=\operatorname{diag}(\theta_a\eta_a)_{a\in K}$ on $V_\sigma=\bigoplus_{a\in K}\operatorname{End}(a)\cong\mathbb C^{|K|}$, $D_\eta$ is a Hermitian involution with signature $(p,q)$ satisfying $p+q=|K|$, $p-q=\sum_{a\in K}\theta_a\eta_a\in\mathbb Z$; for pointed categories this is `prop:anomsig`.*

**Proof.** Let $(\sigma,\alpha)$ be a $\mathbb Z_2^T$ structure on a UMTC $\mathcal C$, $K=K_\sigma=\{a\in I:\sigma(a)\simeq a\}$, and $\eta\colon K\to\{\pm1\}$ a Kramers character. Put $\varepsilon_a:=\theta_a\eta_a$ and
  $$D_\eta:=\operatorname{diag}(\varepsilon_a)_{a\in K}\quad\text{on}\quad V_\sigma:=\bigoplus_{a\in K}\operatorname{End}(a).$$

  *Step 1 (fixed twists are signs; report Lemma 2.1).* Let $a\in K$. An anti-braided equivalence sends twists to inverse twists: $\theta_{\sigma(a)}=\theta_a^{-1}$ (equivalently, it conjugates the ribbon twist; in the notation of `reality.tex` Definition `def:reality`, $\theta_{\sigma(a)}=\bar\theta_a$). Since $\sigma(a)\simeq a$, we get $\theta_a=\theta_a^{-1}$. Twists in a UMTC are unitary scalars, $|\theta_a|=1$; hence $\theta_a=\theta_a^{-1}=\bar\theta_a$, i.e. $\theta_a\in\{\pm1\}$.

  *Step 2 ($D_\eta$ is a Hermitian involution).* By Step 1, $\theta_a\in\{\pm1\}$; by hypothesis $\eta_a\in\{\pm1\}$. Hence every $\varepsilon_a=\theta_a\eta_a$ lies in $\{\pm1\}$. For each simple $a$, $\operatorname{End}(a)\cong\mathbb C$, so $\dim V_\sigma=|K|$ and, in the standard positive-definite Hermitian form (orthonormal basis of matrix units), $D_\eta$ is a diagonal matrix with real entries $\pm1$. Therefore
  $$D_\eta^*=D_\eta,\qquad D_\eta^2=\mathrm{id}_{V_\sigma};$$
  $D_\eta$ is a Hermitian involution.

  *Step 3 (signature).* The $+1$-eigenspace $\ker(D_\eta-1)=\bigoplus_{a\in K:\varepsilon_a=+1}\operatorname{End}(a)$ has dimension $p=\#\{a\in K:\varepsilon_a=+1\}$, and the $-1$-eigenspace has dimension $q=\#\{a\in K:\varepsilon_a=-1\}$. Hence
  $$p+q=|K|,\qquad p-q=\sum_{a\in K}\varepsilon_a=\sum_{a\in K}\theta_a\eta_a\in\mathbb Z,$$
  because each summand is $\pm1$. Equivalently $p=\frac{|K|+\sum_{a\in K}\theta_a\eta_a}{2}$ and $q=\frac{|K|-\sum_{a\in K}\theta_a\eta_a}{2}$ are nonnegative integers. If both $p,q>0$, then $[v,w]=\langle v,D_\eta w\rangle$ on $V_\sigma$ is an indefinite Hermitian form, i.e. a Krein space as noted in the report.

  *Pointed case.* If $\mathcal C=(A,q)$ is pointed, then all $d_a=1$ and $D=\sqrt{|A|}$. The anomaly formula of `reality.tex` §`sec:obstruction` (lines 1456–1475) reads
  $$Z(\mathbb{RP}^4)=\frac{1}{\sqrt{|A|}}\sum_{a\in A^T}\theta(a)\eta(a),\qquad A^T=K,$$
  so the identity above becomes $p-q=\sum_{a\in K}\theta_a\eta_a=\sqrt{|A|}\,Z(\mathbb{RP}^4)$. Theorem `thm:square` and Proposition `prop:anomsig` of `reality.tex` give $|K|=|P|4^m$ and $\sum_{a\in K}\theta(a)\eta(a)=\pm|P|2^m$ with $P=(1+\sigma)A$, hence $p+q=|P|4^m$, $p-q=\pm|P|2^m$: this is precisely `prop:anomsig`. $\square$

**Theorem 4.2 (weights; §12 Theorem B).** *For $w\colon K\to\mathbb R_{\ge0}$, $P_w-Q_w=\sum_K w_a\varepsilon_a$ with $\varepsilon_a=\theta_a\eta_a$. Weight $1$ gives Theorem 4.1; weight $d_a$ gives the Wang–Levin numerator $\sum_K d_a\theta_a\eta_a=D\,Z_{\mathrm{WL}}(\mathbb{RP}^4)$; weight $d_a^2$ gives an honest signature for weakly integral UMTCs but is not the anomaly.*

**Proof.** Keep the notation of Theorem 4.1: $(\sigma,\alpha)$ is a $\mathbb Z_2^T$ structure on a UMTC $\mathcal C$, $\eta\colon K\to\{\pm1\}$ is a Kramers character, and $\varepsilon_a=\theta_a\eta_a\in\{\pm1\}$ for $a\in K$ (Lemma 2.1 and Theorem 4.1). For a weight function $w\colon K\to\mathbb R_{\ge0}$ define
  $$P_w:=\sum_{\substack{a\in K\\ \varepsilon_a=+1}}w_a,\qquad Q_w:=\sum_{\substack{a\in K\\ \varepsilon_a=-1}}w_a.$$
  Since $K=\{a:\varepsilon_a=+1\}\sqcup\{a:\varepsilon_a=-1\}$ and $\varepsilon_a=\pm1$ on the two pieces,
  $$P_w+Q_w=\sum_{a\in K}w_a,\qquad P_w-Q_w=\sum_{a\in K}w_a\varepsilon_a=\sum_{a\in K}w_a\theta_a\eta_a.$$
  This is Proposition 3.1 of the report. Three specialisations:

  *Weight $w_a=1$.* Then $(P_1,Q_1)=(p,q)$ is the signature of Theorem 4.1: $P_1+Q_1=|K|$ and $P_1-Q_1=\sum_{a\in K}\theta_a\eta_a$.

  *Weight $w_a=d_a$.* Then
  $$P_d-Q_d=\sum_{a\in K}d_a\theta_a\eta_a.$$
  By Definition 3.2 of the report (which is Wang–Levin's $\eta_2$ in our notation: $T_a^2=\eta_a$ on the fixed set $K$, $T_a^2=0$ off $K$, and $e^{i\theta_a^{\mathrm{WL}}}=\theta_a$),
  $$Z_{\mathrm{WL}}(\mathbb{RP}^4)=\frac{1}{D}\sum_{a\in K}d_a\theta_a\eta_a,\qquad D=\sqrt{\sum_{a\in I}d_a^2},$$
  so $P_d-Q_d=D\,Z_{\mathrm{WL}}(\mathbb{RP}^4)$. If all quantum dimensions are integers (an integral UMTC — true for every pointed category, every double $D(G)$ since $d_{(C,\pi)}=|C|\dim\pi$, and metaplectic $\mathrm{SO}(N)_2$ with $N$ a square, where $d_X=\sqrt N\in\mathbb Z$ and $d_{Y_j}=2$), then $P_d,Q_d\in\mathbb Z_{\ge0}$ and $(P_d,Q_d)$ is the signature of the Hermitian involution
  $$\bigoplus_{a\in K}\varepsilon_a\,\mathrm{id}_{\mathbb C^{d_a}}\quad\text{on}\quad \bigoplus_{a\in K}\mathbb C^{d_a},$$
  whose $+1$ and $-1$ eigenspaces have dimensions $\sum_{\varepsilon_a=+1}d_a=P_d$ and $\sum_{\varepsilon_a=-1}d_a=Q_d$ and whose total dimension is $\sum_{a\in K}d_a$. For pointed categories $d_a=1$ for all $a$, so $P_d-Q_d=\sum_{a\in K}\varepsilon_a=\sum_{a\in K}\theta_a\eta_a=\sqrt{|A|}\,Z(\mathbb{RP}^4)$ by `prop:anomsig`; this is exactly Proposition `prop:anomsig`.

  *Weight $w_a=d_a^2$.* Then
  $$P_{d^2}-Q_{d^2}=\sum_{a\in K}d_a^2\varepsilon_a=:S_2.$$
  If all $d_a^2$ are integers (a weakly integral UMTC; quantum dimensions are nonnegative, so $d_a^2\in\mathbb Z_{\ge0}$), then the same construction with multiplicities $d_a^2$ gives a Hermitian involution
  $$\bigoplus_{a\in K}\varepsilon_a\,\mathrm{id}_{\mathbb C^{d_a^2}}\quad\text{on}\quad \bigoplus_{a\in K}\mathbb C^{d_a^2}$$
  of dimension $\sum_{a\in K}d_a^2$, with signature $(P_{d^2},Q_{d^2})$ and trace $S_2$. In general $S_2$ is **not** the anomaly $D\,Z_{\mathrm{WL}}(\mathbb{RP}^4)$ (nor $D\,Z(\mathbb{CP}^2)$): Theorem 4.3 exhibits 16 doubles with $Z_{\mathrm{WL}}(\mathbb{RP}^4)=Z(\mathbb{CP}^2)=1$ but $S_2$ varying, e.g. $S_2(D(S_3))=10\ne6=D(S_3)$. This proves the last clause. $\square$

**Theorem 4.3 ($d^2$ is not the anomaly; §12 Theorem C).** *For 16 doubles $D(G)$ (with Kitaev signs $\eta=\nu_\pi$) all $Z_{\mathrm{WL}}(\mathbb{RP}^4)=Z(\mathbb{CP}^2)=1$, while $S_2=\sum_{a\in K}d_a^2\varepsilon_a$ varies: $2,3,4,4,6,\mathbf{10},8,8,\mathbf{42},\mathbf{18},\mathbf{20},8,8,\mathbf{20},\mathbf{24},\mathbf{748}$ for $C_2,C_3,V_4,C_4,C_6,S_3,D_8,Q_8,A_4,D_{10},D_{12},C_2^3,C_4\times C_2,S_3\times C_2,D_{16},A_5$ (e.g. $S_2(D(S_3))=10\ne6$).* The unweighted and $d$-weighted signatures refine the constant sign: $D(S_3)$ has unweighted signature $(5,1)$ and $d$-weighted $(9,3)$; $D(C_4)$ and $D(A_4)$ collide at weight $1$ as $(6,2)$ but differ at weight $d$ ($(6,2)$ vs $(18,6)$); $D(G)$ signatures are $(12,4)$ for $Q_8$, $(14,6)$ for $D_8$, $(20,8)$ for $D_{16}$, $(10,2)$ for $A_5$.

**Proof.** This is a finite exact computation on 16 Drinfeld doubles $D(G)$. We state the dataset, the exact algorithm, and the output.

  *Dataset.* For a finite group $G$, $D(G)=Z(\mathrm{Vec}_G)$ has simple objects $(C,\pi)$, where $C$ runs over the conjugacy classes of $G$, $g\in C$ is a representative, and $\pi\in\operatorname{Irr}(Z_G(g))$ with character $\chi_\pi$; the standard formulas (used in `dg2.g`, report §4.1 lines 292–298) are
  $$d_{(C,\pi)}=|C|\,\dim\pi,\qquad \theta_{(C,\pi)}=\frac{\chi_\pi(g)}{\dim\pi},\qquad \tau_T(C,\pi)=(C,\pi^*),$$
  where $\pi^*$ is the complex-conjugate representation. The simples fixed by $\tau_T$ are those with $\pi\simeq\pi^*$, equivalently characters $\chi_\pi$ real on all classes. For these the Kitaev Kramers sign is the Frobenius–Schur indicator
  $$\eta_{(C,\pi)}=\nu_\pi=\frac{1}{|Z_G(g)|}\sum_{x\in Z_G(g)}\chi_\pi(x^2)\in\{\pm1\},$$
  and by Lemma 2.1 (or direct evaluation) $\theta_{(C,\pi)}=\chi_\pi(g)/\dim\pi\in\{\pm1\}$ on $K=K_{\tau_T}$. Put $\varepsilon_{(C,\pi)}=\theta_{(C,\pi)}\eta_{(C,\pi)}$. The computed sums are
  $$S_1=\sum_{a\in K}d_a\theta_a\eta_a,\qquad S_{\mathrm{all},2}=\sum_{a\in I}d_a^2\theta_a,\qquad S_2=\sum_{a\in K}d_a^2\varepsilon_a,\qquad D=|G|$$
  (the last identity $D=|G|$ follows from $\sum_{(C,\pi)}d_{(C,\pi)}^2=|G|^2$). The two anomaly indicators are $Z_{\mathrm{WL}}(\mathbb{RP}^4)=S_1/D$ (the report’s Definition 3.2) and $Z(\mathbb{CP}^2)=S_{\mathrm{all},2}/D$ (Wang–Levin $\eta_1$, which reduces to the pointed formula of `reality.tex` §`sec:obstruction` when all $d_a=1$).

  *Exact enumeration (the certificate).* `dg2.g` runs in GAP and, for each of the 16 groups $G\in\{C_2,C_3,V_4,C_4,C_6,S_3,D_8,Q_8,A_4,D_{10},D_{12},C_2^3,C_4\times C_2,S_3\times C_2,D_{16},A_5\}$:

  1. loops over `ConjugacyClasses(G)`; for a class representative $g$ it computes $Z=\mathrm{Centralizer}(G,g)$, its character table `CharacterTable(Z)`, its conjugacy classes, and `Irr(CharacterTable(Z))`;

  2. for each irreducible character $\chi$ of $Z$: `dim := chi[1]`; $d:=|C|\cdot\dim$; `theta := chi[pos]/​dim` where `pos` is the class of $g$ in $Z$; the Frobenius–Schur indicator `nu := Sum(Elements(Z), x -> chi[class of x^2]) /​ Size(Z)`; and `selfdual :=` all character values equal to their complex conjugates;

  3. filters the fixed simples (`selfdual`), and sums `S1` $=\sum_K d\theta\nu$, `S2` $=\sum_K d^2\theta\nu$, `Sall2` $=\sum_I d^2\theta$, together with $\sum_K\theta\eta$, $\sum_K d$, $\sum_K d^2$.
  All arithmetic is exact (GAP cyclotomic integers/rationals). The output is `dg.out`; I reran `/​opt/​math/​bin/​gap -q .ultramath/​smxskszle/​m8/​dg2.g` from the repository root and obtained a byte-identical output (`.ultramath/​smxttenm9/​m5/​dg_​rerun.out`).

  *Result table* (reproduced from `dg.out`; columns as defined above):

  | $G$ | $\lvert G\rvert=D$ | $\#\mathrm{simples}$ | $\lvert K\rvert$ | $S_1=D Z_{\mathrm{WL}}(\mathbb{RP}^4)$ | $S_{\mathrm{all},2}=D Z(\mathbb{CP}^2)$ | $S_2$ |
  |---|---:|---:|---:|---:|---:|---:|
  | $C_2$ | 2 | 4 | 4 | 2 | 2 | 2 |
  | $C_3$ | 3 | 9 | 3 | 3 | 3 | 3 |
  | $V_4$ | 4 | 16 | 16 | 4 | 4 | 4 |
  | $C_4$ | 4 | 16 | 8 | 4 | 4 | 4 |
  | $C_6$ | 6 | 36 | 12 | 6 | 6 | 6 |
  | $S_3$ | 6 | 8 | 6 | 6 | 6 | **10** |
  | $D_8$ | 8 | 22 | 20 | 8 | 8 | 8 |
  | $Q_8$ | 8 | 22 | 16 | 8 | 8 | 8 |
  | $A_4$ | 12 | 14 | 8 | 12 | 12 | **42** |
  | $D_{10}$ | 10 | 16 | 8 | 10 | 10 | **18** |
  | $D_{12}$ | 12 | 32 | 24 | 12 | 12 | **20** |
  | $C_2^3$ | 8 | 64 | 64 | 8 | 8 | 8 |
  | $C_4\times C_2$ | 8 | 64 | 32 | 8 | 8 | 8 |
  | $S_3\times C_2$ | 12 | 32 | 24 | 12 | 12 | **20** |
  | $D_{16}$ | 16 | 46 | 28 | 16 | 16 | **24** |
  | $A_5$ | 60 | 22 | 12 | 60 | 60 | **748** |

  Every row has $S_1=S_{\mathrm{all},2}=D=|G|$, i.e. $Z_{\mathrm{WL}}(\mathbb{RP}^4)=Z(\mathbb{CP}^2)=1$, in agreement with the assertion of the theorem and with `reality.tex` Example “Doubles” (lines 1536–1549) for the groups listed there. The last column gives the 16 values
  $$2,3,4,4,6,\mathbf{10},8,8,\mathbf{42},\mathbf{18},\mathbf{20},8,8,\mathbf{20},\mathbf{24},\mathbf{748}$$
  for the groups in the order above, exactly as in the statement; in particular $S_2(D(S_3))=10\ne6=D(S_3)$, $S_2(D(A_4))=42\ne12$, $S_2(D(A_5))=748\ne60$.

  *The signature refinement assertions.* By Theorems 4.1 and 4.2, the unweighted, $d$-weighted and $d^2$-weighted signatures are
  $$(p,q)=\Bigl(\frac{|K|+\sum_K\theta\eta}{2},\ \frac{|K|-\sum_K\theta\eta}{2}\Bigr),\qquad
  (P_d,Q_d)=\Bigl(\frac{\sum_K d+S_1}{2},\ \frac{\sum_K d-S_1}{2}\Bigr),$$
  $$(P_{d^2},Q_{d^2})=\Bigl(\frac{\sum_K d^2+S_2}{2},\ \frac{\sum_K d^2-S_2}{2}\Bigr).$$
  The same run of `dg2.g` supplies $\sum_K\theta\eta$, $\sum_K d$, $\sum_K d^2$. In particular:

  - $D(S_3)$: $|K|=6$, $\sum_K\theta\eta=4$, $\sum_Kd=12$, $S_1=6$, $\sum_Kd^2=28$, $S_2=10$, giving $(p,q)=(5,1)$ and $(P_d,Q_d)=(9,3)$ (and $(P_{d^2},Q_{d^2})=(19,9)$);

  - $D(C_4)$: $|K|=8$, $\sum_K\theta\eta=4$, $\sum_Kd=8$, $S_1=4$, giving $(p,q)=(6,2)$ and $(P_d,Q_d)=(6,2)$;

  - $D(A_4)$: $|K|=8$, $\sum_K\theta\eta=4$, $\sum_Kd=24$, $S_1=12$, giving $(p,q)=(6,2)$ and $(P_d,Q_d)=(18,6)$; so $D(C_4)$ and $D(A_4)$ collide at weight $1$ but differ at weight $d$;

  - $D(Q_8)$: $|K|=16$, $\sum_K\theta\eta=8$, giving $(p,q)=(12,4)$;

  - $D(D_8)$: $|K|=20$, $\sum_K\theta\eta=8$, giving $(p,q)=(14,6)$;

  - $D(D_{16})$: $|K|=28$, $\sum_K\theta\eta=12$, giving $(p,q)=(20,8)$;

  - $D(A_5)$: $|K|=12$, $\sum_K\theta\eta=8$, giving $(p,q)=(10,2)$ (and $(P_{d^2},Q_{d^2})=(1198,450)$).
  All these numbers were re-derived from `dg.out` by `check_b3.py` §C and agree with the statement.

  *Independent hand check for $G=S_3$* (performed in `check_b3.py` §B). The 8 simples are: class $e$ with irreps $1,\mathrm{sgn},\mathrm{std}$ of dimensions $1,1,2$; class of transpositions $t$ (size 3) with centralizer $C_2$ and irreps $1,\mathrm{sgn}$ (dimensions 1,1); class of 3-cycles $c$ (size 2) with centralizer $C_3$ and irreps $1,\omega,\omega^2$ (dimensions 1,1,1). Thus $(d,\theta,\nu)$ are:
  $(1,1,1)$ for $(e,1)$; $(1,1,1)$ for $(e,\mathrm{sgn})$; $(2,1,1)$ for $(e,\mathrm{std})$; $(3,1,1)$ for $(t,1)$; $(3,-1,1)$ for $(t,\mathrm{sgn})$; $(2,1,1)$ for $(c,1)$; and the two non-fixed simples $(c,\omega),(c,\omega^2)$ have $d=2$, $\nu=0$, $\theta=\omega,\omega^2$, hence are excluded from $K$. Therefore $|K|=6$, $\sum_K\theta\eta=1+1+1+1-1+1=4$, $S_1=1+1+2+3-3+2=6=D$, $S_2=1+1+4+9-9+4=10$, $\sum_Kd=1+1+2+3+3+2=12$, and $(p,q)=(5,1)$, $(P_d,Q_d)=(9,3)$, in agreement with the GAP table. $\square$

![The $d^2$-weighted signature $S_2=\sum_{a\in K}d_a^2\varepsilon_a$ for the 16 doubles $D(G)$ of Theorem 4.3 (logarithmic scale). All have $Z_{\mathrm{WL}}(\mathbb{RP}^4)=Z(\mathbb{CP}^2)=1$, while $S_2$ varies from $2$ to $748$: the weight $d_a^2$ is not the anomaly.](figs/p1_fig3_anomaly_weights.pdf){width=92%}

**Theorem 4.4 (metaplectic non-quantisation; §12 Theorem 7.1).** *If $D Z_{\mathrm{WL}}(\mathbb{RP}^4)\notin\mathbb Z$ no Hermitian involution can have that trace. For $\mathrm{SO}(p)_2$ with $p\equiv5\pmod8$ prime: the twist-conjugation permutation is $\sigma(X)=X'$, $\sigma(Y_j)=Y_{uj}$ ($u^2\equiv-1\bmod p$), with fixed set $K=\{1,Z\}$; hence $D=2\sqrt p$ and $Z_{\mathrm{WL}}(\mathbb{RP}^4)=(1+\eta_Z)/(2\sqrt p)\in\{0,1/\sqrt p\}$ for either Kramers sign. Thus the Wang–Levin indicator is never $\pm1$ on this family; the unweighted signature is $(2,0)$ or $(1,1)$ and $p-q\in\{0,2\}$.* For $p=17$ the fixed set is $\{1,Z,X,X'\}$ and formal values include irrational ones. The same Gauss-sum argument shows that the Ising-type categories, Fibonacci and $\mathrm{SU}(2)_k$ are chiral and admit no $T$ structure (their Gauss sums $\tau=D^{-1}\sum_a d_a^2\theta_a$ equal $\zeta_{16}^m\notin\mathbb R$, $e^{7\pi i/10}\notin\mathbb R$ and $e^{2\pi i c/8}$ with $c=3k/(k+2)\in(0,3)$, respectively, while a real category has real Gauss sum). For the centre factor swap the fixed-tuple signature is only positive semidefinite (Theorem 3.1), whereas its Kramers/anomaly diagonal has all entries $\theta_{(a,a)}\eta_{(a,a)}=+1$, so the Kramers signature is positive definite: $(p,q)=(|I|,0)$, $(P_d,Q_d)=(D^2,0)$ and $(P_{d^2},Q_{d^2})=(\sum_a d_a^4,0)$. *Scope:* the coherence/Kramers sign of the metaplectic involution is not computed from $F,R$ data; either sign gives non-quantised values.

**Proof.** *Part 1: integrality obstruction (report Proposition 5.1).* Let $V$ be a finite-dimensional complex vector space and $J$ a Hermitian involution ($J^*=J$, $J^2=1$). Then $V=V_+\oplus V_-$ with $V_\pm=\ker(J\mp1)$, so $\operatorname{Tr}J=\dim V_+-\dim V_-\in\mathbb Z$. Hence if $D\,Z_{\mathrm{WL}}(\mathbb{RP}^4)\notin\mathbb Z$, no Hermitian involution can have trace $D\,Z_{\mathrm{WL}}(\mathbb{RP}^4)$.

  *Part 2: metaplectic data.* Let $p$ be a prime with $p\equiv5\pmod8$ and let $\mathcal C=\mathrm{SO}(p)_2$ be the metaplectic UMTC with fusion rules $\mathrm{SO}(p)_2$. Put $r=(p-1)/2$. By Hastings–Nayak–Wang arXiv:1303.1202 §2.1 (and the Ardonne–Cheng–Rowell–Wang classification as quoted in `reality.tex` §`sec:metaplectic`), the simple objects are
  $$1,\ Z,\ X,\ X',\ Y_1,\dots,Y_r,$$
  with quantum dimensions $d_1=d_Z=1$, $d_X=d_{X'}=\sqrt p$, $d_{Y_j}=2$, and fusion rules (with $Y_0=1$)
  $$X\otimes X=X'\otimes X'=\bigoplus_{j=0}^{r}Y_j,\qquad
  X\otimes X'=Z\oplus\bigoplus_{j=1}^{r}Y_j,$$
  $$X\otimes Y_j=X\oplus X',\quad Z\otimes X=X',\quad Z\otimes X'=X,\quad Z\otimes Z=1,\quad Z\otimes Y_j=Y_j,$$
  $$Y_j\otimes Y_j=1\oplus Z\oplus Y_{\min\{2j,p-2j\}},\qquad
  Y_i\otimes Y_j=Y_{|i-j|}\oplus Y_{\min\{i+j,p-i-j\}}\quad(i\ne j).$$
  The twists $\theta_a=e^{2\pi i h_a}$ are (HNW, p. 4; $h_Z=1$ there is $0\pmod1$)
  $$h_Z=0,\qquad h_X=\frac r8,\qquad h_{X'}=\frac{r+4}8,\qquad h_{Y_j}=\frac{j(p-j)}{2p}\quad(1\le j\le r).$$
  Note the useful congruence, valid modulo $1$,
  $$h_{Y_j}=\frac{j(p-j)}{2p}\equiv \frac{p-1}{2}\frac{j^2}{p}\pmod1,
  \qquad\text{since}\qquad
  \frac{j(p-j)}{2p}-\frac{(p-1)j^2}{2p}=\frac{j(1-j)}{2}\in\mathbb Z.$$
  The total quantum dimension is $D^2=1^2+1^2+p+p+4r=2+2p+2(p-1)=4p$, hence $D=2\sqrt p$.

  *Part 3: the anti-braided involution $\sigma$.* Since $p\equiv5\pmod8$ implies $p\equiv1\pmod4$, there exists $u\in\mathbb Z$ with $u^2\equiv-1\pmod p$; it is unique up to sign, and $u\not\equiv\pm1\pmod p$ because $p>2$ is odd. For $m\in\mathbb Z$ let $[m]\in\{1,\dots,r\}$ denote the representative of the class $\pm m\bmod p$ (so $Y_{[m]}$ is well defined: $Y_j=Y_{p-j}$ and $h_{Y_j}=h_{Y_{p-j}}$). Define a permutation $\sigma$ of the simple objects by
  $$\sigma(1)=1,\quad \sigma(Z)=Z,\quad \sigma(X)=X',\quad \sigma(X')=X,\quad \sigma(Y_j)=Y_{[uj]}\quad(1\le j\le r).$$
  This is independent of the choice of $u$ (replacing $u$ by $-u$ gives $[-uj]=[uj]$) and satisfies $\sigma^2=\mathrm{id}$: indeed $\sigma^2(Y_j)=Y_{[u^2j]}=Y_{[-j]}=Y_{[j]}=Y_j$, while $\sigma^2$ fixes $1,Z$ and swaps $X,X'$ twice.

  *Twist conjugation.* For $X$: $p\equiv5\pmod8$ gives $r=(p-1)/2\equiv2\pmod4$ (i.e. $r\equiv2$ or $6\pmod8$), so $h_X=r/8\equiv\frac14$ or $\frac34\pmod1$; hence $\theta_X=\pm i$ and
  $$\theta_{X'}=e^{2\pi i(r+4)/8}=-\theta_X=\theta_X^{-1}=\bar\theta_X.$$
  For $Y_j$: using the congruence above and $u^2\equiv-1\pmod p$,
  $$h_{Y_{[uj]}}\equiv\frac{p-1}{2}\frac{(uj)^2}{p}\equiv-\frac{p-1}{2}\frac{j^2}{p}\equiv-h_{Y_j}\pmod1,$$
  so $\theta_{\sigma(Y_j)}=\theta_{Y_j}^{-1}=\bar\theta_{Y_j}$. For $1,Z$ the twists are $1$. Thus $\theta_{\sigma(a)}=\theta_a^{-1}$ for every simple $a$.

  *Fusion preservation and dimensions.* Multiplication by $u$ is an automorphism of $\mathbb Z_p$; the fusion rule for $Y_i\otimes Y_j$ depends only on the unordered pair of classes $\pm(i-j),\pm(i+j)\in\mathbb Z_p$, which multiplication by $u$ sends to $\pm u(i-j),\pm u(i+j)$, exactly the index pair for $\sigma(Y_i)\otimes\sigma(Y_j)$; for $i=j$ the rule $Y_j^{\otimes2}=1\oplus Z\oplus Y_{[2j]}$ maps to $1\oplus Z\oplus Y_{[2uj]}$ since $[2uj]=[u\cdot2j]$. The rules involving $1,Z,X,X'$ are immediate from $\sigma(X)=X'$, $\sigma(Z)=Z$, $\sigma(1)=1$: e.g. $X\otimes X$ and $X'\otimes X'$ both map to $\bigoplus_{j=0}^rY_j$, $X\otimes X'=Z\oplus\bigoplus_{j=1}^rY_j$ is fixed, $X\otimes Y_j=X\oplus X'$ maps to $X'\otimes Y_{[uj]}=X\oplus X'$, $Z\otimes X=X'$ maps to $Z\otimes X'=X$, and $Z\otimes Y_j=Y_j$ maps to $Z\otimes Y_{[uj]}=Y_{[uj]}$. Thus $\sigma$ preserves the fusion ring and quantum dimensions ($d_{\sigma(a)}=d_a$).

  *Anti-braidedness.* The existence of an order-$2$ anti-braided equivalence inducing the permutation $\sigma$ is Theorem `thm:meta` (Metaplectic) of `reality.tex`: for odd $N$ with all prime divisors $\equiv1\pmod4$ (here $p\equiv5\pmod8$ implies $p\equiv1\pmod4$) the gauged metaplectic category is real with an order-$2$ anti-braided symmetry, induced by $j\mapsto uj$ on $\mathcal C(\mathbb Z_N,q_k)$ with $u^2\equiv-1\pmod N$. As a consistency check, the $S$-matrix of the modular data satisfies $S_{\sigma(a),\sigma(b)}=\overline{S_{ab}}$: with the Verlinde formula
  $$S_{ab}=\frac{1}{D}\sum_{c\in I}N_{ab}^c\,\frac{d_c\theta_c}{\theta_a\theta_b}$$
  (the convention used in `.ultramath/​smxskszle/​m8/​smat_​test.py` and `meta_check.py`), using that $\sigma$ is a fusion automorphism preserving $d$ and conjugating $\theta$, and that $\sigma^2=\mathrm{id}$ (so $\sigma^{-1}=\sigma$), we compute for all $a,b$:
  $$S_{\sigma(a),\sigma(b)}=\frac{1}{D}\sum_{c}N_{\sigma a,\sigma b}^c\frac{d_c\theta_c}{\theta_{\sigma a}\theta_{\sigma b}}
  =\frac{1}{D}\sum_c N_{ab}^{\sigma^{-1}c}\frac{d_c\theta_c}{\bar\theta_a\bar\theta_b}
  =\frac{1}{D}\sum_{c'}N_{ab}^{c'}\frac{d_{\sigma c'}\theta_{\sigma c'}}{\bar\theta_a\bar\theta_b}
  =\frac{1}{D}\sum_{c'}N_{ab}^{c'}\frac{d_{c'}\bar\theta_{c'}}{\bar\theta_a\bar\theta_b}
  =\overline{S_{ab}}.$$
  (This identity is a consequence of fusion preservation and twist inversion and does not by itself construct the braiding; the anti-braided involution is supplied by `thm:meta`.) The coherence $\alpha$ and the Kramers sign are not constructed from the modular data here; see the scope note. In particular $S_{\sigma(a),\sigma(b)}=\overline{S_{ab}}$ and $\sigma^2=\mathrm{id}$ as in the statement.

  *Fixed set.* By the definition of $\sigma$, $\sigma$ fixes $1$ and $Z$, swaps $X$ and $X'$ (distinct since $\theta_X=\pm i\ne\mp i=\theta_{X'}$), and satisfies $\sigma(Y_j)=Y_{[uj]}$. If $Y_j$ were fixed, then $[uj]=j$, i.e. $uj\equiv\pm j\pmod p$; as $1\le j\le r<p$ is invertible mod $p$, this gives $u\equiv\pm1\pmod p$, contradicting $u^2\equiv-1\pmod p$ for odd $p$. Hence
  $$K=K_\sigma=\{1,Z\}.$$
  (Uniqueness of the twist-conjugation permutation, stated in the report and checked numerically there for $p=5,13,29,37$, can also be seen directly: any anti-braided equivalence preserves quantum dimensions, hence fixes $1,Z$, must swap $X,X'$ because $\theta_{X'}=\bar\theta_X\ne\theta_X$, and permutes the $Y_j$'s; if $\rho(Y_j)=Y_{j'}$ then $h_{Y_{j'}}\equiv-h_{Y_j}\pmod1$ for all $j$. For $j=1$ this gives $\frac{p-1}{2p}(j'^2+1)\in\mathbb Z$, hence $p\mid j'^2+1$; write $c=j'$ with $c^2\equiv-1\pmod p$. Then for every $j$ the congruence $h_{Y_{j'}}\equiv-h_{Y_j}$ gives $j'^2\equiv-j^2\pmod p$, i.e. $j'\equiv\pm cj\pmod p$, so $\rho(Y_j)=Y_{[cj]}=\sigma(Y_j)$.)

  *Anomaly value and signature.* With $K=\{1,Z\}$, $d_1=d_Z=1$, $\theta_1=\theta_Z=1$, $\eta_1=1$ (a character has $\eta_{\mathbf 1}=1$) and $\eta_Z=\epsilon\in\{\pm1\}$,
  $$D\,Z_{\mathrm{WL}}(\mathbb{RP}^4)=\sum_{a\in K}d_a\theta_a\eta_a=1\cdot1\cdot1+1\cdot1\cdot\epsilon=1+\epsilon,$$
  so
  $$Z_{\mathrm{WL}}(\mathbb{RP}^4)=\frac{1+\epsilon}{2\sqrt p}\in\Bigl\{0,\ \frac1{\sqrt p}\Bigr\}.$$
  For $p\ge5$, neither value is $\pm1$: $0\ne\pm1$ and $0<1/\sqrt p<1$. Thus the Wang–Levin indicator is never $\pm1$ on this family. By Theorem 4.1 the unweighted signature has $p_++p_-=|K|=2$ and $p_+-p_-=1+\epsilon\in\{0,2\}$; hence $(p_+,p_-)=(2,0)$ if $\epsilon=+1$ and $(1,1)$ if $\epsilon=-1$, and $p_+-p_-\in\{0,2\}$. (Here $p_\pm$ denotes the signature dimensions to avoid collision with the prime $p$.)

  *The case $p=17$ (outside the main family).* Here $17\equiv1\pmod8$, $r=8$, $h_X=8/8=1$ and $h_{X'}=12/8=3/2$, so $\theta_X=1$ and $\theta_{X'}=-1$ are real; hence twist conjugation fixes both $X$ and $X'$, as well as $1,Z$. The same argument with $u^2\equiv-1\pmod{17}$ (e.g. $u=4$) shows no $Y_j$ is fixed, so $K=\{1,Z,X,X'\}$. With $\eta_a=\pm1$,
  $$D\,Z_{\mathrm{WL}}=\sum_{a\in K}d_a\theta_a\eta_a=1+\eta_Z+\sqrt{17}\,\eta_X-\sqrt{17}\,\eta_{X'}=1+\eta_Z+\sqrt{17}(\eta_X-\eta_{X'}).$$
  As $\eta_a$ ranges over signs, the numerator takes the values $0,\pm2\sqrt{17},2,2\pm2\sqrt{17}$; dividing by $D=2\sqrt{17}$ gives $0,\ \pm1,\ 1/\sqrt{17},\ -1+1/\sqrt{17},\ 1+1/\sqrt{17}$, which includes irrational values (and, for $\eta_Z=1,\eta_X=-\eta_{X'}$, the two values $-1+1/\sqrt{17}$ and $1+1/\sqrt{17}$). This agrees with `meta.out` and `check_b3.py` §E. $\square$

## 5. All $\mathbb Z_2^T$ structures on centres

**Proposition 5.1 (BrPic torsor reduction; §20 Prop. 1).** *Anti-braided autoequivalences of $Z(\mathcal C)=\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ form the coset $\operatorname{BrPic}(\mathcal C)\cdot\tau_0$. Writing $\sigma=h\tau_0$ and $\theta=\mathrm{Ad}(\tau_0)$, $\sigma$ is an anti-involution iff $h\theta(h)=1$; coherences $\alpha$ form a torsor and do not change any fixed-tuple signature. Monomial anti-braided involutions split into swap type $\tau_0(\alpha^{-1}\boxtimes\alpha)$ (signature $M(M\pm1)/2$) and preserve type $\sigma_1\boxtimes\sigma_2$ with $d_{\mathbf a}d_{\mathbf b}$-formula ($\dim V=d_{\mathbf a}d_{\mathbf b}$, $\operatorname{Tr}U=t_{\mathbf a}t_{\mathbf b}$); the rest are exotic.*

**Proof.** Let $\mathcal C$ be a UMTC and $Z(\mathcal C)=\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}$ with the braiding of the conventions. The factor swap $\tau_0(a,b)=(b,a)$ is anti-braided and involutive (report lines 81–86): for morphisms $f=(f_1,f_2)\colon(a,b)\to(a',b')$ one checks $\tau_0(c_{(a,b),(a',b')})=c_{(\tau_0(a',b'),\tau_0(a,b))}^{-1}$ using $c^{\mathrm{rev}}_{x,y}=c_{y,x}^{-1}$.

  By Etingof–Nikshych–Ostrik, $\operatorname{BrPic}(\mathcal C)\cong\operatorname{Aut}^{\mathrm{br}}(Z(\mathcal C))$ (report line 86, citing arXiv:0909.3140). Since $\tau_0$ is anti-braided, for every anti-braided autoequivalence $\sigma$ of $Z(\mathcal C)$ the composition $h=\sigma\tau_0^{-1}$ is braided (a composition of two anti-braided functors is braided). Hence every anti-braided autoequivalence is uniquely $\sigma=h\tau_0$ with $h\in\operatorname{Aut}^{\mathrm{br}}(Z(\mathcal C))$: the anti-braided autoequivalences form the coset $\operatorname{BrPic}(\mathcal C)\cdot\tau_0$.

  Put $\theta=\operatorname{Ad}(\tau_0)$, $\theta(h)=\tau_0 h\tau_0^{-1}$. Then $\theta^2=\mathrm{id}$ and, using $\tau_0^2=\mathrm{id}$,
  $$\sigma^2=(h\tau_0)(h\tau_0)=h(\tau_0 h\tau_0^{-1})\tau_0^2=h\,\theta(h).$$
  Thus $\sigma^2\cong\mathrm{id}$ (i.e. $\sigma$ is an anti-involution up to natural isomorphism) if and only if $h\,\theta(h)=1$ in $\operatorname{Aut}^{\mathrm{br}}(Z(\mathcal C))$, which is (1.1) of the report.

  For a fixed anti-involution $\sigma$, a coherence is a monoidal natural isomorphism $\alpha\colon\sigma^2\Rightarrow\mathrm{id}$. If one such $\alpha$ exists, any other $\alpha'$ gives $\alpha'\circ\alpha^{-1}\in\operatorname{Aut}_\otimes(\mathrm{Id}_{Z(\mathcal C)})$, and conversely composition with a monoidal natural automorphism of $\mathrm{Id}$ produces another coherence; hence the set of coherences is a torsor under monoidal natural automorphisms of the identity. For fixed $\sigma$ all choices of $\alpha$ induce the same operator $U$ on every fixed-tuple space and hence the same signature: $U$ is induced by the monoidal functor $\sigma$ alone, while $\alpha$ enters only in the identity $U^2=\prod_i\alpha_{a_i}=1$ (m1 report Proposition 3, lines 161–178; `reality.tex` lines 1735–1759). This is the coherence statement of Proposition 5.1.

  **Monomial classification.** Call $\sigma$ monomial if it maps each factor subcategory $\mathcal C\boxtimes\mathrm{Vec}$ and $\mathrm{Vec}\boxtimes\mathcal C^{\mathrm{rev}}$ to a factor subcategory. An autoequivalence permutes the two factors, so a monomial $\sigma$ either preserves both or swaps them.

  *Preserve type.* If $\sigma$ preserves both factors, write $\sigma(a,b)=(\sigma_1(a),\sigma_2(b))$ with $\sigma_1$ an autoequivalence of $\mathcal C$ and $\sigma_2$ an autoequivalence of $\mathcal C^{\mathrm{rev}}$. Restricting the anti-braided condition and $\sigma^2\cong\mathrm{id}$ to each factor shows that $\sigma_1$ is an anti-braided involution on $\mathcal C$ and $\sigma_2$ an anti-braided involution on $\mathcal C^{\mathrm{rev}}$ (equivalently on $\mathcal C$: reversing the braiding preserves the anti-braided condition, because both the source and target braidings are inverted). For a fixed tuple $X_i=(a_i,b_i)$ with $\sigma_1(a_i)=a_i$, $\sigma_2(b_i)=b_i$,
    $$V\cong\operatorname{Hom}_{\mathcal C}(\mathbf 1,\otimes_i a_i)\otimes\operatorname{Hom}_{\mathcal C^{\mathrm{rev}}}(\mathbf 1,\otimes_i b_i),\qquad U=U_{\mathbf a}\otimes U_{\mathbf b}.$$
    With $d_{\mathbf a}=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,\otimes a_i)$, $t_{\mathbf a}=\operatorname{Tr}U_{\mathbf a}$ (and similarly $d_{\mathbf b},t_{\mathbf b}$) this gives
    $$\dim V=d_{\mathbf a}d_{\mathbf b},\qquad \operatorname{Tr}U=t_{\mathbf a}t_{\mathbf b},\qquad (p,q)=\tfrac12\bigl(d_{\mathbf a}d_{\mathbf b}+t_{\mathbf a}t_{\mathbf b},\,d_{\mathbf a}d_{\mathbf b}-t_{\mathbf a}t_{\mathbf b}\bigr),$$
    which is (1.2)–(1.3) of the report. Taking $b_i=\mathbf 1$ realizes the signatures of $\sigma_1$ on $\mathcal C$ inside the centre.

  *Swap type.* Suppose $\sigma$ swaps the factors. Write $\sigma(a,b)=(f(b),g(a))$ for autoequivalences $f,g$ of the underlying category $\mathcal C$ (recall $\mathcal C$ and $\mathcal C^{\mathrm{rev}}$ have the same underlying category). The relation $\sigma^2\cong\mathrm{id}$ gives $f\circ g\cong\mathrm{id}$ and $g\circ f\cong\mathrm{id}$, so $g\cong f^{-1}$. Applying the anti-braided condition to the two factor subcategories gives $f(c_{\mathcal C}(x,y))=c_{\mathcal C}(f(x),f(y))$ (the two inversions cancel, so $f$ is braided as a functor $\mathcal C\to\mathcal C$), and similarly for $f^{-1}$. Hence
    $$\sigma(a,b)=(f(b),f^{-1}(a))=\tau_0(f^{-1}\boxtimes f)(a,b),$$
    i.e. $\sigma=\tau_0(\alpha^{-1}\boxtimes\alpha)$ with $\alpha=f\in\operatorname{Aut}^{\mathrm{br}}(\mathcal C)$. Conversely every $\tau_0(\alpha^{-1}\boxtimes\alpha)$ is an anti-braided involution: with $h=\alpha^{-1}\boxtimes\alpha$ one has $\theta(h)=\alpha\boxtimes\alpha^{-1}=h^{-1}$, so $h\theta(h)=1$.

For such a $\sigma$, a simple $X=(a,b)$ is fixed iff $a=\alpha b$, equivalently $b=\alpha^{-1}a$, so fixed tuples are $X_i=(a_i,\alpha^{-1}a_i)$. Setting $g=\alpha^{-1}$, this is exactly the fixed-tuple form $(a_i,g a_i)$ of the factor-swap theorem of §7 (`results/​reality-quantum-connections.md` lines 536–545). Hence with $M=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,a_1\otimes\cdots\otimes a_n)$ one has $\dim V=M^2$, $\operatorname{Tr}U=M$, and the signature is
$$(p,q)=\Bigl(\frac{M(M+1)}2,\frac{M(M-1)}2\Bigr).$$
  The remaining anti-braided involutions are by definition exotic; they are the elements of the coset outside the monomial subgroup and are not classified here.

**Theorem 5.2 (pointed centres; §20 Theorem A).** *For every pointed UMTC $(M,Q)$ and every $\mathbb Z_2^T$ structure $(\sigma,\alpha)$: on fixed tuples, $\dim V=1$ iff $X_1+\cdots+X_n=0$, and $U=+\mathrm{id}$. Hence the signature is $(1,0)$ or $(0,0)$ and the full multiset at length $n$ is*
$$\{|K_\sigma|^{n-1}\times(1,0),\ (|K_\sigma|^n-|K_\sigma|^{n-1})\times(0,0)\},\qquad K_\sigma=M^\sigma;$$
*it depends on $(\sigma,\alpha)$ only through $|K_\sigma|$ (in particular not on $\alpha$ or on $Q$).*

**Proof.** Let $(\mathcal M,Q)$ be a pointed UMTC, with finite abelian group $M$ and non-degenerate quadratic form $Q\colon M\to\mathbb Q/\mathbb Z$; work in its strict skeletal model $\mathrm{Vec}_M^Q$. Its simple objects are the elements $x\in M$, tensor product is $x\otimes y=x+y$, and
  $$\dim\operatorname{Hom}(\mathbf 1,x)= \begin{cases}1,&x=0,\\ 0,&x\ne 0.\end{cases}$$
  A $\mathbb Z_2^T$ structure $(\sigma,\alpha)$ has $\sigma\in\operatorname{Aut}(M)$, $Q\circ\sigma=-Q$ (anti-isometry), $\sigma^2=1$, and a monoidal coherence $\alpha$. Let $K_\sigma=M^\sigma$.

  Take a tuple $X_1,\dots,X_n\in K_\sigma$ of fixed simples. Then
  $$V=\operatorname{Hom}_{\mathcal M}(\mathbf 1,X_1\otimes\cdots\otimes X_n)
     =\operatorname{Hom}(\mathbf 1,X_1+\cdots+X_n)$$
  is $1$-dimensional if $X_1+\cdots+X_n=0$ in $M$, and $0$ otherwise. This proves assertion 1.

  *The operator is $U=+\mathrm{id}$.* The source proof (report lines 180–186) argues that in the strict model every $\mathbb C$-linear functor acts on each one-dimensional morphism space as the identity scalar, and the identifications $X_i=\sigma(X_i)$ are identities, so $U=\mathrm{id}$ on $V=\operatorname{Hom}(0,0)$. Here is the precise justification of the scalar issue. An anti-braided autoequivalence with underlying $\sigma$ has a scalar tensorator $j_{x,y}\in\mathbb C^\times$ on the one-dimensional space $\operatorname{Hom}(x+y,x+y)$, satisfying the 2-cocycle identity. Anti-braidedness reads
  $$j_{y,x}\,c^{-1}_{F(y),F(x)}=c_{x,y}\,j_{x,y},$$
  where $c_{x,y}$ is the braiding scalar; since $Q\circ\sigma=-Q$ gives $b(\sigma x,\sigma y)=-b(x,y)$ and hence $c_{\sigma y,\sigma x}=c_{x,y}^{-1}$, this reduces to $j_{y,x}=j_{x,y}$. Thus $j$ is a symmetric 2-cocycle. For a finite abelian group $M$, $H^2(M,\mathbb C^\times)\cong\operatorname{Hom}(\Lambda^2M,\mathbb C^\times)$ (the class is detected by the commutator $j_{x,y}/j_{y,x}$), so every symmetric 2-cocycle is a coboundary: $j_{x,y}=\eta_{x+y}/(\eta_x\eta_y)$ for some $\eta\colon M\to\mathbb C^\times$. Gauge-transforming $j$ by $\eta$ sets the tensorator to $1$. In this gauge $\sigma$ acts on the one-dimensional morphism space $\operatorname{Hom}(0,0)=\mathbb C\,\mathrm{id}_0$ by $\sigma(\mathrm{id}_0)=\mathrm{id}_0$ (as a $\mathbb C$-linear functor), and all tensorator factors are $1$; hence the induced operator on $V=\operatorname{Hom}(0,0)$ is $U=+\mathrm{id}_V$. A gauge change conjugates $U$ by a nonzero scalar and therefore does not change its eigenvalues or trace. This proves assertion 2 and, together with assertion 1, assertion 3: the signature is $(1,0)$ if $X_1+\cdots+X_n=0$ and $(0,0)$ otherwise.

  *Counting.* The map $K_\sigma^n\to K_\sigma$, $(X_1,\dots,X_n)\mapsto X_1+\cdots+X_n$, is a surjective homomorphism of finite groups (surjectivity: take $(k,0,\dots,0)$). Its kernel has size $|K_\sigma|^{n-1}$. Equivalently, the first $n-1$ entries are arbitrary in $K_\sigma$ and the last is forced. Hence exactly $|K_\sigma|^{n-1}$ fixed $n$-tuples have zero sum and give $(1,0)$, while the remaining $|K_\sigma|^n-|K_\sigma|^{n-1}$ tuples give $(0,0)$. This is (2.1) of the report and proves assertion 4.

  The resulting multiset depends only on $|K_\sigma|$ and $n$: in particular it is independent of the coherence $\alpha$ (m1 report Proposition 3) and of the form $Q$ (for fixed group $M$ and fixed permutation $\sigma$, the formula contains no $Q$; $Q$ merely restricts which $\sigma$ are allowed). For completeness, for fixed $\sigma$ there are $|M/(1-\sigma)M|=|K_\sigma|$ coherences (Kramers characters), all giving the same multiset, so counting pairs $(\sigma,\alpha)$ weights each $|K|$-entry by $|K|$ (report lines 174–178).

**Theorem 5.3 (odd order is blind; §20 Theorem B).** *If $|M|$ is odd then $|K_\sigma|=\sqrt{|M|}$ for every anti-isometry involution $\sigma$ ($M=K\oplus K_-$ with both isotropic). For a pointed $\mathcal C=(A,q)$ with $|A|$ odd every $\mathbb Z_2^T$ structure on $Z(\mathcal C)$ has $|K_\sigma|=|A|$ and the same signature multiset: no structure (factor-permutation or not) detects chirality in odd order.*

**Proof.** Let $M$ be a finite abelian group of odd order, $Q\colon M\to\mathbb Q/\mathbb Z$ a non-degenerate quadratic form, $b(x,y)=Q(x+y)-Q(x)-Q(y)$ its polar form, and $\sigma\in\operatorname{Aut}(M)$ an anti-isometry involution:
  $$Q\circ\sigma=-Q,\qquad \sigma^2=1.$$
  Put $K=\ker(\sigma-1)$ and $K_-=\ker(\sigma+1)$. Since $2$ is invertible in $M$ (the group has odd order), every $x\in M$ has the decomposition
  $$x=\frac{x+\sigma x}{2}+\frac{x-\sigma x}{2}\in K+K_-.$$
  Moreover $K\cap K_-=\{x:x=\sigma x=-x\}=\{x:2x=0\}=0$, so $M=K\oplus K_-$.

  *$K$ is isotropic.* For $x\in K$, $Q(x)=Q(\sigma x)=-Q(x)$, so $2Q(x)=0$ in $\mathbb Q/\mathbb Z$. Since $|M|$ is odd, the order of $Q(x)$ divides a power of $|M|$ and is odd (if $x$ has order $n$ then $n^2Q(x)=Q(nx)=0$, and $n$ is odd); hence $2Q(x)=0$ forces $Q(x)=0$. For $x,y\in K$ this gives $b(x,y)=Q(x+y)-Q(x)-Q(y)=0$. Thus $K$ is isotropic.

  *$K_-$ is isotropic.* For $x\in K_-$, $\sigma x=-x$, so
  $$Q(x)=Q(-x)=Q(\sigma x)=-Q(x),$$
  hence $2Q(x)=0$ and $Q(x)=0$ as before. For $x,y\in K_-$, using $b(\sigma u,\sigma v)=-b(u,v)$ (which follows from $Q\circ\sigma=-Q$) and $\sigma x=-x$, $\sigma y=-y$,
  $$b(x,y)=b(-x,-y)=b(\sigma x,\sigma y)=-b(x,y),$$
  so $2b(x,y)=0$. Since $b(x,y)$ has odd order (if $x$ has order $n$ then $n\,b(x,y)=b(nx,y)=0$), this forces $b(x,y)=0$. Hence $K_-$ is isotropic.

  *Size.* For a non-degenerate bilinear form, an isotropic subgroup $H\subseteq M$ satisfies $H\subseteq H^\perp$ and $|H|\,|H^\perp|=|M|$, hence $|H|^2\le |M|$. Applying this to $K$ and $K_-$,
  $$|K|^2\le |M|,\qquad |K_-|^2\le |M|,$$
  while $|K|\,|K_-|=|K\oplus K_-|=|M|$. Multiplying the two inequalities gives $|K|^2|K_-|^2\le |M|^2$ with equality, so equality holds in both, i.e.
  $$|K_\sigma|=|K|=\sqrt{|M|}.$$
  This proves (2.2) of the report.

  Now let $\mathcal C=(A,q)$ be a pointed UMTC with $|A|$ odd. Its centre $Z(\mathcal C)$ is the pointed UMTC with metric group $(A\times A,Q)$, $Q((x,y))=q(x)-q(y)$ (equivalently the hyperbolic double of $(A,q)$), of order $|A|^2$. Anti-braided autoequivalences of a pointed UMTC $\mathrm{Vec}_M^Q$ are anti-isometries of $(M,Q)$ (up to a gauge-trivial symmetric tensorator, as in the proof of Theorem 5.2). Hence every $\mathbb Z_2^T$ structure on $Z(\mathcal C)$ has underlying anti-isometry involution $\sigma$ of $(A\times A,Q)$ and satisfies
  $$|K_\sigma|=\sqrt{|A\times A|}=|A|.$$
  By Theorem 5.2, its full signature multiset at length $n$ is therefore
  $$\bigl\{|A|^{n-1}\times(1,0),\ (|A|^n-|A|^{n-1})\times(0,0)\bigr\},$$
  which depends only on $|A|$ and $n$, not on $q$ or on the particular structure. In particular, for a fixed odd group $A$ all pointed categories $(A,q)$ — including the chiral ones and their reverses $(A,-q)$ — have identical centre signature data, so no $\mathbb Z_2^T$ structure on $Z(\mathcal C)$ (factor-permutation or exotic) can detect chirality in odd order. This is the assertion of Theorem 5.3.

**Theorem 5.4 ($2$-primary exact census; §20 Theorem C).** *For $A=\mathbb Z_2^2$ there are $5$ classes with exact $|K_\sigma|$-profiles: class $0$ ($q_{\mathrm{hyp}}$) and class $3$: $\{4\!:\!15,8\!:\!6,16\!:\!1\}$; classes $1$ (non-chiral), $2$ and $4$ (chiral, $q_{\mathrm{ch}}$): $\{4\!:\!5,8\!:\!1\}$. All swap-type structures have $|K_\sigma|=|A|=4$; exotic anti-involutions exist for classes $0,1,2,4$ with profile $\{4,8\}$; a preserve-type structure separates $q_{\mathrm{ch}}$ from $q_{\mathrm{hyp}}$ ($\{4,8\}$ vs $\{4,8,16\}$), but the profile is not complete: non-chiral class $1$ and chiral classes $2,4$ share $\{4\!:\!5,8\!:\!1\}$. The centre forms $Q=q\oplus(-q)$ on $\mathbb Z_2^4$ fall into exactly two isometry classes $\{0,3\}$ and $\{1,2,4\}$, so the failure is forced by $Z(\mathcal C)$ itself. For $\mathbb Z_2^3$ all four (chiral) classes share $\{8\!:\!96,16\!:\!27,32\!:\!1\}$; for $\mathbb Z_4\times\mathbb Z_2$ all classes share $\{8\!:\!4\}$; odd cyclic groups have $|K|=|A|$.*

**Proof.** This statement is a finite enumeration. The certificate is the exact script
  `.ultramath/​smxt17dko/​m7/​work/​certify_​pointed.py` (pure Python, `fractions.Fraction`, no floating point in any decision; runtime about 4 s in my rerun), whose output is recorded in `.ultramath/​smxt17dko/​m7/​work/​pointed_​census.out` and reproduced verbatim in `.ultramath/​smxttenm9/​m8/​work/​rerun_​m7_​certify_​pointed.out`.

  *What is enumerated.* For each group $A$ in the list
  $(2),(3),(4),(2,2),(5),(6),(7),(8),(4,2),(3,3),(2,2,2)$ (i.e. $\mathbb Z_2,\mathbb Z_3,\mathbb Z_4,\mathbb Z_2^2,\mathbb Z_5,\mathbb Z_6,\mathbb Z_7,\mathbb Z_8,\mathbb Z_4\times\mathbb Z_2,\mathbb Z_3^2,\mathbb Z_2^3$):

  1. All functions $q\colon A\to\mathbb Q/\mathbb Z$ of the form
     $$q(x)=\sum_i q_i x_i^2+\sum_{i<j}\beta_{ij}x_ix_j,\qquad q_i=\frac{a_i}{n_i^2},\quad 2a_i\equiv0\pmod{n_i},\quad \beta_{ij}\in\frac1{\gcd(n_i,n_j)}\mathbb Z,$$
     on $A=\prod_i\mathbb Z_{n_i}$ are listed, the polar form is computed by
     $b(x,y)=q(x+y)-q(x)-q(y)$, and forms with degenerate polar form are discarded.

  2. The group $\operatorname{Aut}(A)$ is enumerated as row-reduced homomorphisms (all endomorphisms checked for bijectivity), and the non-degenerate forms are grouped into isometry classes.

  3. For each class representative $q$, the centre metric group is $M=A\times A$ with
     $Q((x,y))=q(x)-q(y)$. All anti-isometries $\sigma\in\operatorname{Aut}(M)$ with
     $$Q\circ\sigma=-Q,\qquad \sigma^2=1$$
     are enumerated by assigning images to a generating set subject to $Q(\sigma e_i)=-Q(e_i)$ and $b(\sigma e_i,\sigma e_j)=-b(e_i,e_j)$ (and $\sigma^2=1$, bijectivity). For each $\sigma$ the script records $|K_\sigma|=|\{m\in M:\sigma m=m\}|$ and the monomial type: **preserve** if $\sigma(A\times0)=A\times0$ and $\sigma(0\times A)=0\times A$, **swap** if $\sigma$ exchanges the two factors, and **exotic** otherwise.

  *Exact output for $A=\mathbb Z_2^2$.* There are $16$ non-degenerate forms and $5$ isometry classes (class labels as in the report). The script's output is:

  | class | $(q(e_1),q(e_2);b(e_1,e_2))$ | $\tau(q)$ | chiral? | $\#\sigma$ | $|K_\sigma|$-profile | by (type,$|K|$) |
  |---|---|---|---|---|---|---|
  | 0 | $(0,0;\tfrac12)=q_{\mathrm{hyp}}$ | $+2$ | no | 22 | $\{4\!:\!15,\ 8\!:\!6,\ 16\!:\!1\}$ | exotic $(4\!:\!12,8\!:\!4)$; preserve $(4\!:\!1,8\!:\!2,16\!:\!1)$; swap $(4\!:\!2)$ |
  | 1 | $(0,\tfrac14;\tfrac12)$ | $+2$ | no | 6 | $\{4\!:\!5,\ 8\!:\!1\}$ | exotic $(4\!:\!3,8\!:\!1)$; preserve $(4\!:\!1)$; swap $(4\!:\!1)$ |
  | 2 | $(\tfrac14,\tfrac14;0)=q_{\mathrm{ch}}$ | $+2i$ | yes | 6 | $\{4\!:\!5,\ 8\!:\!1\}$ | exotic $(4\!:\!3,8\!:\!1)$; swap $(4\!:\!2)$ |
  | 3 | $(\tfrac12,\tfrac12;\tfrac12)$ | $-2$ | no | 22 | $\{4\!:\!15,\ 8\!:\!6,\ 16\!:\!1\}$ | preserve $(4\!:\!9,8\!:\!6,16\!:\!1)$; swap $(4\!:\!6)$ |
  | 4 | $(\tfrac12,\tfrac34;\tfrac12)=-q_{\mathrm{ch}}$ | $-2i$ | yes | 6 | $\{4\!:\!5,\ 8\!:\!1\}$ | exotic $(4\!:\!3,8\!:\!1)$; swap $(4\!:\!2)$ |

  An independent enumeration over all $20160$ elements of $\mathrm{GL}_4(\mathbb F_2)$ is implemented in `.ultramath/​smxtlhid8/​m3/​scripts/​05_​pointed_​exotic.py`; its rerun (`.ultramath/​smxttenm9/​m8/​work/​rerun_​m3_​05_​pointed_​exotic.out`) gives for $q_{\mathrm{hyp}}$: $22$ anti-involutions $=16$ exotic $+4$ preserve $+2$ swap, exotic profile $\{4\!:\!12,8\!:\!4\}$, preserve profile $\{4\!:\!1,8\!:\!2,16\!:\!1\}$; and for $q_{\mathrm{ch}}$: $6=4$ exotic $+2$ swap, exotic profile $\{4\!:\!3,8\!:\!1\}$; and the explicit exotic $|K|=8$ matrix for $q_{\mathrm{hyp}}$
  $$\begin{pmatrix}0&1&0&1\\1&0&0&1\\1&1&1&1\\0&0&0&1\end{pmatrix}$$
  in the basis $(a_1,a_2,b_1,b_2)$.

  *Exact output for the other groups.* From the same script (my rerun): $\mathbb Z_2$: 2 classes, profile $\{2\!:\!1\}$ each; $\mathbb Z_3$: 2 classes, $\{3\!:\!2\}$ each; $\mathbb Z_4$: 4 classes, $\{4\!:\!2\}$ each; $\mathbb Z_5$: 2 classes, $\{5\!:\!2\}$; $\mathbb Z_6$: 4 classes, $\{6\!:\!2\}$; $\mathbb Z_7$: 2 classes, $\{7\!:\!2\}$; $\mathbb Z_8$: 4 classes, $\{8\!:\!4\}$; $\mathbb Z_4\times\mathbb Z_2$: 4 classes, all $\{8\!:\!4\}$; $\mathbb Z_3^2$: 2 classes, $\{9\!:\!24\}$; $\mathbb Z_2^3$: 4 classes, all chiral, all $\{8\!:\!96,\,16\!:\!27,\,32\!:\!1\}$ with 124 anti-involutions each (the split between swap and exotic differs: 2 or 6 swap-type).

  *Centre isometry partition.* The script `.ultramath/​smxt17dko/​m7/​work/​centre_​iso_​z22.py` enumerates $\operatorname{Aut}(\mathbb Z_2^4)\cong\mathrm{GL}_4(2)$ (order $20160$) and tests isometry of the five centre forms $Q=q\oplus(-q)$; its rerun (`.ultramath/​smxttenm9/​m8/​work/​rerun_​m7_​centre_​iso_​z22.out`) gives
  $$\text{centre isometry classes: } [[0,3],\ [1,2,4]].$$
  (The companion `orbits_z22.py`, rerun in `rerun_​m7_​orbits_​z22.out`, gives the conjugacy-orbit refinements quoted in the report; these are not part of the paper's statement.)

  *Derivation of the clauses.* The table gives the five profiles and the class identifications. Every swap-type anti-involution has $|K_\sigma|=|A|=4$: the fixed subgroup of $\tau_0(\alpha^{-1}\boxtimes\alpha)$ is the twisted diagonal $\{(a,\alpha a):a\in A\}$ (of size $|A|$), which is also visible in the `swap` column of the table. The exotic columns give support $\{4,8\}$ for classes $0,1,2,4$ and no exotic entries for class $3$. A preserve-type structure separates $q_{\mathrm{ch}}$ from $q_{\mathrm{hyp}}$: class $0$ has the preserve-type identity $\mathrm{id}\boxtimes\mathrm{id}$ with fixed subgroup $M$ of size $16$, while class $2$ ($q_{\mathrm{ch}}$) has no preserve-type anti-involution and its maximum $|K|$ is $8$; thus the full profiles are $\{4,8,16\}$ for class $0$ and $\{4,8\}$ for class $2$. The profile is not complete: classes $1$ (non-chiral), $2$ and $4$ (chiral) all have the same profile $\{4\!:\!5,8\!:\!1\}$; and since classes $1,2,4$ have isometric centres, no invariant of $Z(\mathcal C)$ alone can separate class $1$ from class $2$. For $\mathbb Z_2^3$ all four classes are chiral and share $\{8\!:\!96,16\!:\!27,32\!:\!1\}$; for $\mathbb Z_4\times\mathbb Z_2$ all classes share $\{8\!:\!4\}$; for odd cyclic groups $|K|=|A|$ (Theorem 5.3; also seen in the census for $\mathbb Z_3,\mathbb Z_5,\mathbb Z_7$).

**Multiplicity detection: $\mathcal C=D(A_4)$ (§20).** For the $3$-dimensional standard representation $\pi$ and the fixed-factor structure $\tau_T\boxtimes\tau_T$: at $n=3$, $\dim V=N_{\pi,\pi}^{\pi}=2$ (symmetric cubic and alternating volume form, reversal acts $+1,-1$) gives signature $(1,1)$; at $n=4$, $(d,t)=(7,3)$ gives $(5,2)$; on the centre the diagonal tuple gives $(2,2)$ at $n=3$ and $(29,20)$ at $n=4$. So non-pointed centres do produce signatures whose dimension is a genuine fusion multiplicity and whose trace is not a signed fixed-point count.

**Limits (§20).** The exotic part of $\operatorname{BrPic}(\mathcal C)$ is not classified for general non-pointed $\mathcal C$; chirality detection is settled completely only in the pointed sector (and there partially).

![Taxonomy of $\mathbb Z_2^T$ structures on a centre. Every anti-braided autoequivalence has the form $\sigma=h\tau_0$ with $h\in\operatorname{BrPic}(\mathcal C)$ and is an anti-involution iff $h\,\mathrm{Ad}(\tau_0)(h)=1$ (Proposition 5.1); monomial structures split into swap and preserve type, the remainder is exotic. On pointed centres the fixed-tuple signature multiset depends only on $|K_\sigma|$ (Theorem 5.2); Kramers and anomaly signatures use the weights of Theorem 4.2, of which only $1$ and $d_a$ are anomaly normalisations.](figs/p1_fig4_z2t_taxonomy.pdf){width=96%}

## 6. Addendum: chirality blindness and rigidity in the non-pointed sector (source §26)

**Theorem A (centre blindness to chirality).** For every UMTC $\mathcal D$, the categories $\mathcal C=\mathcal D\boxtimes\mathcal D$ and $\mathcal C'=\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$ have isomorphic Grothendieck fusion rings, $\mathcal C'$ is non-chiral ($(\mathcal C')^{\mathrm{rev}}=\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D\cong\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$), and $Z(\mathcal C)\cong Z(\mathcal C')$ as braided categories. For $\mathcal D$ one of the eight Ising-type categories or Fibonacci, $\mathcal C$ is chiral (twist multisets not conjugation-invariant). Hence these chiral and non-chiral non-pointed categories have identical centre data — all $\mathbb Z_2^T$ structures, coherences and fixed-tuple signature multisets — so no centre signature detects chirality in the non-pointed sector.

**Proof.** Let $\mathcal D$ be a UMTC and put $\mathcal C=\mathcal D\boxtimes\mathcal D$, $\mathcal C'=\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$.

  1. *Fusion rings.* $\mathrm{Gr}(\mathcal C)=\mathrm{Gr}(\mathcal D)\otimes\mathrm{Gr}(\mathcal D)$ and $\mathrm{Gr}(\mathcal C')=\mathrm{Gr}(\mathcal D)\otimes\mathrm{Gr}(\mathcal D^{\mathrm{rev}})=\mathrm{Gr}(\mathcal D)\otimes\mathrm{Gr}(\mathcal D)$, because $\mathcal D^{\mathrm{rev}}$ has the same underlying fusion category (same objects, Hom spaces and tensor product; only the braiding is inverted). Hence the two Grothendieck fusion rings are isomorphic.

  2. *$\mathcal C'$ is non-chiral.* For any braided categories $\mathcal A,\mathcal B$ one has $(\mathcal A\boxtimes\mathcal B)^{\mathrm{rev}}=\mathcal A^{\mathrm{rev}}\boxtimes\mathcal B^{\mathrm{rev}}$ (the reversed braiding of the product is the product of the reversed braidings). Hence
     $$(\mathcal C')^{\mathrm{rev}}=(\mathcal D\boxtimes\mathcal D^{\mathrm{rev}})^{\mathrm{rev}}
       =\mathcal D^{\mathrm{rev}}\boxtimes(\mathcal D^{\mathrm{rev}})^{\mathrm{rev}}
       =\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D.$$
     The factor swap $\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D\to\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$, $(x,y)\mapsto(y,x)$, is a braided equivalence: for braided $\mathcal A,\mathcal B$ the swap $\mathcal A\boxtimes\mathcal B\to\mathcal B\boxtimes\mathcal A$ sends $c_{\mathcal A}(a,a')\otimes c_{\mathcal B}(b,b')$ to $c_{\mathcal B}(b,b')\otimes c_{\mathcal A}(a,a')=c_{\mathcal B\boxtimes\mathcal A}((b,a),(b',a'))$. Thus $(\mathcal C')^{\mathrm{rev}}\cong\mathcal C'$ as braided categories, i.e. $\mathcal C'$ is non-chiral.

  3. *The centres are braided equivalent.* Using $\mathcal C^{\mathrm{rev}}=\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D^{\mathrm{rev}}$ and regrouping associatively, followed by the braided swap of the middle two factors,
     $$Z(\mathcal C)=(\mathcal D\boxtimes\mathcal D)\boxtimes(\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D^{\mathrm{rev}})
       \cong\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}.$$
     On the other hand, by (2) and the same braided swap,
     $$Z(\mathcal C')=(\mathcal D\boxtimes\mathcal D^{\mathrm{rev}})\boxtimes(\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D)
       \cong(\mathcal D\boxtimes\mathcal D^{\mathrm{rev}})\boxtimes(\mathcal D\boxtimes\mathcal D^{\mathrm{rev}})
       \cong\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}\boxtimes\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}.$$
     Hence $Z(\mathcal C)\cong Z(\mathcal C')$ as braided fusion categories. Every factor swap used is a braided equivalence by the computation in (2).

  4. *Chirality of $\mathcal C$ for the stated $\mathcal D$.* Suppose $\mathcal C\cong\mathcal C^{\mathrm{rev}}$ as braided categories. The twist of an object in $\mathcal C^{\mathrm{rev}}$ is the inverse of its twist in $\mathcal C$, so a braided equivalence $\mathcal C\cong\mathcal C^{\mathrm{rev}}$ would make the twist multiset of $\mathcal C$ invariant under conjugation $z\mapsto\bar z$.

     - For $\mathcal D=\mathrm{Ising}_\nu$ (the eight Ising-type categories, $\nu$ odd mod $16$), the twists are $1,-1,\zeta_{16}^{\nu}$ with $\zeta_{16}=e^{2\pi i/16}$. The twist multiset of $\mathcal C=\mathcal D\boxtimes\mathcal D$ is the multiset of pairwise products, supported on
       $$\{1,-1,\zeta^\nu,-\zeta^\nu,\zeta^{2\nu}\}.$$
       The conjugate multiset contains $\zeta^{-\nu}$, whose exponent $-\nu\pmod{16}$ is odd. It is not $0$ or $8$ (which are even), not $\nu$ (else $2\nu\equiv0\pmod{16}$), not $\nu+8$ (else $2\nu\equiv8\pmod{16}$), and not $2\nu$ (which is even). Hence $\zeta^{-\nu}$ is not in the original support and the multiset is not conjugation-invariant.

     - For $\mathcal D=\mathrm{Fib}$ with $\theta_\tau=\xi=e^{4\pi i/5}$ ($\xi^5=1$), the pairwise products are supported on $\{1,\xi,\xi^2\}$; the conjugate multiset contains $\xi^{-1}=\xi^4\notin\{1,\xi,\xi^2\}$.
     Hence in both cases $\mathcal C$ is chiral, while $\mathcal C'$ is non-chiral by (2). (This verification was repeated for every odd $\nu\in\{1,3,\dots,15\}$ and for Fibonacci in `.ultramath/​smxttenm9/​m8/​work/​m8_​independent_​checks.out`.)

  5. *Transport of centre data.* A braided equivalence $F\colon Z(\mathcal C)\to Z(\mathcal C')$ induces a bijection $\sigma\mapsto F\sigma F^{-1}$ between anti-braided autoequivalences (preserving the condition $\sigma^2\cong\mathrm{id}$), a bijection $\alpha\mapsto F\alpha F^{-1}$ between coherences, and isomorphisms $V_X=\operatorname{Hom}(\mathbf 1,\otimes X_i)\xrightarrow{\sim}V_{F(X)}$ intertwining the induced operators $U$ (since $F$ is a tensor equivalence). Hence $\dim V$ and $\operatorname{Tr}U$ — and therefore the entire collection of $\mathbb Z_2^T$ structures, coherences and fixed-tuple signature multisets — are identical for $Z(\mathcal C)$ and $Z(\mathcal C')$. Since $\mathcal C$ is chiral and $\mathcal C'$ is non-chiral, no centre signature can detect chirality in the non-pointed sector. This is the assertion.

**Theorem B (rigidity).** $\operatorname{BrPic}(\mathrm{Ising}_\nu)=1$ ($\nu$ odd) and $\operatorname{BrPic}(\mathrm{Fib})=1$; the only anti-braided autoequivalence of $Z(\mathcal C)$ is $\tau_0$ up to natural isomorphism and every $\mathbb Z_2^T$ structure is swap-type. Ingredients: triviality of the twist-preserving permutation symmetry, triviality of the soft braided coherence system (Smith form: $nv=100$, rank $91$, nullity $9$, gauge rank $9$), unique indecomposable module category, and $\operatorname{Aut}^\otimes(\mathrm{Ising}_\nu)=\operatorname{Aut}^\otimes(\mathrm{Fib})=1$. The complete fixed-tuple signature multisets follow from $\operatorname{sig}(M)=(M(M+1)/2,M(M-1)/2)$.

**Proof.** The proof has five steps.

  **1. Reduction to tensor autoequivalences and braided autoequivalences.** By ENO, $\operatorname{BrPic}(\mathcal C)\cong\operatorname{Aut}^{\mathrm{br}}(Z(\mathcal C))$. Also $\operatorname{BrPic}(\mathcal C)$ acts on equivalence classes of indecomposable $\mathcal C$-module categories, and the stabilizer of the regular module category $\mathcal C$ is $\operatorname{Aut}^{\otimes}(\mathcal C)$. If $\mathcal C$ has a unique indecomposable module category (necessarily the regular one), then $\operatorname{BrPic}(\mathcal C)=\operatorname{Aut}^{\otimes}(\mathcal C)$.

  **2. Ising $F$-symbols and trivial permutation symmetry.** The Ising fusion category has simples $\mathbf 1,\psi,\sigma$ with $\sigma\otimes\sigma=\mathbf 1\oplus\psi$, $\psi\otimes\psi=\mathbf 1$, $\psi\otimes\sigma=\sigma$. Its gauge-fixed unitary $F$-symbols were solved over $\mathbb Q(\sqrt2)$ by exhaustive sign search in `.ultramath/​smxtlhid8/​m3/​scripts/​01_​ising_​pentagon.sage` (rerun: `.ultramath/​smxttenm9/​m8/​work/​rerun_​m3_​01_​ising_​pentagon.out`, 3 gauge-related solutions). One solution is
  $$F^{\sigma\sigma\sigma}_\sigma=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix},\qquad
    F^{\psi\sigma\psi}_\sigma=F^{\sigma\psi\sigma}_\psi=-1,$$
  all other non-gauge-fixed scalar $F$-symbols $+1$, and $F=1$ when an input is $\mathbf 1$. The coloured-graph computation of `.ultramath/​smxtlhid8/​m3/​scripts/​02_​aut_​perm_​tables.sage` (rerun: `rerun_​m3_​02_​aut_​perm_​tables.out`) gives
  $$|\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{twist},\mathrm{fusion})|=1\quad\text{for } Z(\mathrm{Ising}_\nu)\text{ and }Z(\mathrm{Fib})$$
  (rank $9$ and $4$ respectively; the graph has object vertices coloured by $d^2$ and twist and one vertex per ordered fusion triple $(i,j,k)$ joined to $i,j,k$ by edges labelled $1,2,3$). I also checked all eight odd $\nu$ in `.ultramath/​smxttenm9/​m8/​work/​m8_​ising_​nu_​check.out`: the twist-preserving permutation group is trivial for every $Z(\mathrm{Ising}_\nu)$. A braided autoequivalence preserves $d^2$, twists and fusion, so every braided autoequivalence of $Z(\mathrm{Ising}_\nu)$ or $Z(\mathrm{Fib})$ is soft (fixes every simple object).

  **3. Soft braided autoequivalences of $Z(\mathrm{Ising})$.**
  For a soft braided autoequivalence, the tensorator is a family of scalars $j_{x,y}^z$ on each fusion channel $x\otimes y\ni z$. Monoidal coherence with the associator $F^{xyz}_w$ is
  $$F^{xyz}_w[a,b]\,j_{y,z}^b j_{x,b}^w
    =j_{x,y}^a j_{a,z}^w\,F^{xyz}_w[a,b],$$
  and braidedness reduces in the multiplicity-free commutative case (the $R$-symbols cancel) to $j_{x,y}^z=j_{y,x}^z$. For $Z(\mathrm{Ising})=\mathrm{Ising}\boxtimes\mathrm{Ising}^{\mathrm{rev}}$ (fusion category $\mathrm{Ising}^2$, rank $9$), the $F$-blocks are Kronecker products of $1\times1$ signs and the Hadamard matrix $H=\frac1{\sqrt2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$. Writing $j=\exp(2\pi i t)$ and using $H^{-1}=H$, the coherence equations linearise to
  $$t_{y,z}^b+t_{x,b}^w-t_{x,y}^{a_0}-t_{a_0,z}^w\equiv0\pmod1,$$
  where $a_0$ is the all-zero channel on the Hadamard coordinates (and the forced channel on sign coordinates); gauge transformations are $t_{x,y}^z\mapsto t_{x,y}^z+\eta_z-\eta_x-\eta_y$. The script `.ultramath/​smxtlhid8/​m3/​scripts/​07_​soft_​braided.sage` builds the resulting integer matrix $M$ and gauge matrix $D$ and computes their Smith forms; its rerun (`.ultramath/​smxttenm9/​m8/​work/​rerun_​m3_​07_​soft_​braided.out`) gives
  $$n_v=100,\qquad \operatorname{rank}M=91,\qquad\operatorname{nullity}=9,\qquad
    M\text{ has Smith form }\operatorname{diag}(1^{91})\ (\text{no torsion}),$$
  and the gauge image has rank $9/9$ and is integral in Smith coordinates. Hence the solution torus $\mathbb T^9$ equals the gauge image $\mathbb T^9$, so every soft braided autoequivalence of $Z(\mathrm{Ising})$ is naturally isomorphic to the identity. Combined with Step 2, $\operatorname{Aut}^{\mathrm{br}}(Z(\mathrm{Ising}_\nu))=1$ for all odd $\nu$ (the fusion tables and $F$-symbols are the same for all eight Ising-type categories; the twist values are distinct, so the same colour partition applies). The independent check `.ultramath/​smxttenm9/​m8/​work/​m8_​snf_​check.out` confirms the analogous tensor-coherence matrix dimensions ($100$ variables, rank $91$, nullity $9$).

  **4. Fibonacci: $\operatorname{Aut}^{\otimes}(\mathrm{Fib})=1$.** The only non-trivial fusion-ring permutation of $\mathrm{Fib}$ is the identity ($d^2$ takes distinct values $1,\varphi^2$). For a soft tensor autoequivalence the only free variables are $u=j_{\tau,\tau}^{\mathbf 1}$ and $v=j_{\tau,\tau}^{\tau}$; with
  $$F^{\tau\tau\tau}_\tau=\begin{pmatrix}\varphi^{-1}&\varphi^{-1/2}\\ \varphi^{-1/2}&-\varphi^{-1}\end{pmatrix}$$
  the monoidal coherence equation $\sum_bF^{xyz}_w[a,b]\,j_{y,z}^b j_{x,b}^w=j_{x,y}^a j_{a,z}^w\sum_bF[a,b]$ for $x=y=z=w=\tau$ reads, for the first row $a=\mathbf 1$,
  $$\varphi^{-1}u+\varphi^{-1/2}v^2=u(\varphi^{-1}+\varphi^{-1/2}),$$
  which is equivalent to $u=v^2$; the second row gives $\varphi^{-1/2}u-\varphi^{-1}v^2=u(\varphi^{-1/2}-\varphi^{-1})$, the same identity after $u=v^2$. Gauge transformations act by $(u,v)\mapsto(\eta^{-2}u,\eta^{-1}v)$ (with $\eta=\eta_\tau$), and every solution of $u=v^2$ is of this form (take $\eta=v$). Hence the solution group modulo gauge is trivial: $\operatorname{Aut}^{\otimes}(\mathrm{Fib})=1$ (and $H^2=1$). Note that `07_soft_braided.sage` only prints this symbolic conclusion; the derivation just given is the direct check.

  **5. Unique indecomposable module categories and conclusion.**
  An indecomposable module category over a UMTC $\mathcal C$ with simple objects $m_1,\dots,m_r$ has fusion matrices $M_a$ satisfying $M_aM_b=\sum_cN_{ab}^cM_c$ and $M_{a^*}=M_a^{\mathsf T}$; all simples of Ising and Fibonacci are self-dual, so the $M_a$ are symmetric.

  - *Ising.* $M_\psi$ is a permutation involution and $M_\sigma^2=I+M_\psi$. The diagonal entries of this identity show $M_\sigma$ is a $0$–$1$ matrix with row sum $2$ on fixed points of $\psi$ and $1$ on its $2$-cycles. If $\{i,j\}$ is a $2$-cycle, rows $i,j$ each have a unique $1$, and their common-neighbour count is $(M_\sigma^2)_{ij}=(M_\psi)_{ij}=1$, so they have the same unique neighbour $k$; then row $k$ contains $i$ and $j$, hence has row sum $2$ and is fixed by $\psi$, with row $\{i,j\}$. Thus each $2$-cycle together with its common neighbour is a $3$-vertex star. A fixed point $k$ not arising this way would have two distinct neighbours $j,l$; if one of them were non-fixed, the previous $2$-cycle argument would make $k$ its centre, a contradiction; so both are fixed, but then they share $k$ as a common neighbour, contradicting $(M_\sigma^2)_{jl}=(I+M_\psi)_{jl}=0$. Hence every connected component is the $3$-vertex star, i.e. the regular Ising module category. So Ising has a unique indecomposable module category.

  - *Fibonacci.* $M_\tau^2=I+M_\tau$ with $M_\tau$ symmetric nonnegative integral. The diagonal entries lie in $\{0,1\}$ (if $M_{\tau,ii}\ge2$ then $M_{\tau,ii}^2>1+M_{\tau,ii}=(M_\tau^2)_{ii}\ge M_{\tau,ii}^2$, impossible), and then $\sum_{j\ne i}M_{\tau,ij}^2=1$ gives that $M_\tau$ is $0$–$1$ with row sums $1+M_{\tau,ii}$; if $M_{\tau,ij}=1$ ($i\ne j$) then comparing the $(i,j)$ entry of $M_\tau^2=I+M_\tau$ gives $M_{\tau,ii}+M_{\tau,jj}\le1$. On a connected component with $v$ vertices and $\ell$ diagonal ones, the Perron–Frobenius eigenvalue is $\varphi$ (simple) and all other eigenvalues are $-1/\varphi$ (since $\lambda^2=1+\lambda$); the trace is $\ell=\varphi-(v-1)/\varphi=(\varphi+2-v)/\varphi$, so $(\ell-1)\varphi=2-v$, forcing $\ell=1$ and $v=2$ by irrationality of $\varphi$. Hence every component is the regular rank-$2$ Fibonacci block and Fibonacci has a unique indecomposable module category. The exhaustive rank-$\le6$ matrix check `.ultramath/​smxtlhid8/​m3/​scripts/​04_​module_​categories.py` (rerun: `rerun_​m3_​04_​module_​categories.out`) confirms: Ising has one indecomposable solution at rank $3$ and only decomposable sums at ranks $4,5,6$; Fibonacci has the rank-$2$ solution (two vertex orderings) and only decomposable sums at ranks $4,6$.
  Moreover $\operatorname{Aut}^{\otimes}(\mathrm{Ising})=1$: the script `03_aut_tensor.sage` (rerun: `rerun_​m3_​03_​aut_​tensor.out`) gives $\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{fusion})=1$ and coherence quotient $1$ for $\mathrm{Ising}$ (torus rank $3/3$, no torsion). Together with Step 4 this gives $\operatorname{Aut}^{\otimes}(\mathrm{Ising}_\nu)=\operatorname{Aut}^{\otimes}(\mathrm{Fib})=1$. By Step 1 and unique indecomposable module categories,
  $$\operatorname{BrPic}(\mathrm{Ising}_\nu)=1,\qquad \operatorname{BrPic}(\mathrm{Fib})=1.$$

  Consequently $\operatorname{Aut}^{\mathrm{br}}(Z(\mathcal C))=1$ for $\mathcal C=\mathrm{Ising}_\nu,\mathrm{Fib}$ (ENO), so every anti-braided autoequivalence of $Z(\mathcal C)$ is $h\tau_0=\tau_0$ up to natural isomorphism; every $\mathbb Z_2^T$ structure is swap-type, and coherences do not change signatures. The fixed simples of $\tau_0$ are the pairs $(a,a)$, so by the factor-swap formula (Theorem 3.1; §7 of the source) every fixed tuple has signature
  $$\operatorname{sig}(M)=\Bigl(\frac{M(M+1)}2,\frac{M(M-1)}2\Bigr),\qquad
    M=\dim\operatorname{Hom}_{\mathcal C}(\mathbf 1,a_1\otimes\cdots\otimes a_n).$$
  The complete multisets follow by counting $M$ over all $|\mathrm{Irr}(\mathcal C)|^n$ tuples; `.ultramath/​smxtlhid8/​m3/​scripts/​06_​signature_​tables.py` (rerun: `rerun_​m3_​06_​signature_​tables.out`) and the independent check `m8_​independent_​checks.out` give:

  - Ising: $M$-distribution $(n=1,\dots,6)$: $(2,1,0,\dots)$, $(6,3)$, $(17,10)$, $(48,32,1)$, $(137,96,10)$, $(396,272,60,1)$ for $M=0,1,2,4$; hence e.g.
    $$n=4:\quad 48\times(0,0),\quad32\times(1,0),\quad1\times(3,1);$$
    $$n=6:\quad 396\times(0,0),\quad272\times(1,0),\quad60\times(3,1),\quad1\times(10,6).$$

  - Fibonacci: at $n=10$ the $M$-distribution is
    $$\{0\!:\!10,\ 1\!:\!166,\ 2\!:\!210,\ 3\!:\!252,\ 5\!:\!210,\ 8\!:\!120,\ 13\!:\!45,\ 21\!:\!10,\ 34\!:\!1\},$$
    the largest signature being $\operatorname{sig}(34)=(595,561)$ (complete tables for $n\le10$ are in the report lines 335–353 and the rerun output).

**Theorem C (exotic non-pointed structures).** If $P=(A,q)$ is pointed with an exotic anti-involution $\sigma_P$ of $Z(P)$ and $\operatorname{BrPic}(D)=1$, then $\sigma=\sigma_P\boxtimes\tau_0^D$ is an exotic anti-braided involution on $Z(P\boxtimes D)$; the signature is $\bigl(M(M+1)/2,M(M-1)/2\bigr)$ when $\sum_i x_i=0$ and $(0,0)$ otherwise, where $x_i\in K=\operatorname{Fix}(\sigma_P)\subset A\times A$ and $M=\dim\operatorname{Hom}_D(\mathbf 1,a_1\otimes\cdots\otimes a_n)$. For $A=\mathbb Z_2^2$ the exotic $|K_P|=8$ structures give signature multisets distinct from the swap-type ones.

**Proof.** Let $P=(A,q)$ be a pointed UMTC with an exotic anti-involution $\sigma_P$ of $Z(P)=P\boxtimes P^{\mathrm{rev}}$, and let $D$ be a UMTC with $\operatorname{BrPic}(D)=1$. Put $\mathcal C=P\boxtimes D$.

  *Centre regrouping.* Using associativity and the braided swap of the middle factors (as in Theorem A),
  $$Z(\mathcal C)=\mathcal C\boxtimes\mathcal C^{\mathrm{rev}}
    =(P\boxtimes D)\boxtimes(P^{\mathrm{rev}}\boxtimes D^{\mathrm{rev}})
    \cong(P\boxtimes P^{\mathrm{rev}})\boxtimes(D\boxtimes D^{\mathrm{rev}})
    =Z(P)\boxtimes Z(D)$$
  as braided categories.

  *Construction and involution.* Define $\sigma=\sigma_P\boxtimes\tau_0^D$. An anti-braided functor on each factor is anti-braided on the product (the two inversions of the braiding multiply to an equality), and $\sigma_P^2\cong\mathrm{id}$, $(\tau_0^D)^2\cong\mathrm{id}$, so $\sigma$ is an anti-braided involution on $Z(\mathcal C)$.

  *Exoticness.* Under the regrouping identification, the factor subcategory $\mathcal C\boxtimes\mathbf 1$ corresponds to $(P\boxtimes\mathbf 1)\boxtimes(D\boxtimes\mathbf 1)$: indeed a simple object $((p,d),(1,1))$ of $(P\boxtimes D)\boxtimes(P^{\mathrm{rev}}\boxtimes D^{\mathrm{rev}})$ maps to $(p,1)\boxtimes(d,1)$ in $(P\boxtimes P^{\mathrm{rev}})\boxtimes(D\boxtimes D^{\mathrm{rev}})$. Its image under $\sigma$ is
  $$\sigma_P(P\boxtimes\mathbf 1)\boxtimes\tau_0^D(D\boxtimes\mathbf 1)
    =\sigma_P(P\boxtimes\mathbf 1)\boxtimes(\mathbf 1\boxtimes D).$$
  Since $\sigma_P$ is exotic, $\sigma_P(P\boxtimes\mathbf 1)$ is neither $P\boxtimes\mathbf 1$ nor $\mathbf 1\boxtimes P^{\mathrm{rev}}$; hence the image is neither
  $$\mathcal C\boxtimes\mathbf 1=(P\boxtimes\mathbf 1)\boxtimes(D\boxtimes\mathbf 1)
    \quad\text{nor}\quad
    \mathbf 1\boxtimes\mathcal C^{\mathrm{rev}}=(\mathbf 1\boxtimes P^{\mathrm{rev}})\boxtimes(\mathbf 1\boxtimes D^{\mathrm{rev}}).$$
  Thus $\sigma$ is not monomial, i.e. it is exotic.

  *Fixed simples and signatures.* In $Z(\mathcal C)\cong Z(P)\boxtimes Z(D)$, fixed simple objects of $\sigma=\sigma_P\boxtimes\tau_0^D$ are pairs $(x,(a,a))$ with $x\in K:=\operatorname{Fix}(\sigma_P)\subset A\times A$ and $a\in\mathrm{Irr}(D)$ (because $\tau_0^D(a,b)=(b,a)$ is fixed iff $a=b$). For a fixed tuple of length $n$,
  $$V\cong\operatorname{Hom}_{Z(P)}(\mathbf 1,\otimes_i x_i)\otimes\operatorname{Hom}_{Z(D)}(\mathbf 1,\otimes_i(a_i,a_i)),\qquad U=U_P\otimes U_D.$$
  By Theorem 5.2 (pointed centres), $U_P=+\mathrm{id}$ and $\dim\operatorname{Hom}_{Z(P)}(\mathbf 1,\otimes x_i)=1$ if $\sum_i x_i=0$, and $0$ otherwise. By the factor-swap theorem (Theorem 3.1; §7 of the source), on the second factor $\dim V_D=M^2$ and $\operatorname{Tr}U_D=M$, where
  $$M=\dim\operatorname{Hom}_D(\mathbf 1,a_1\otimes\cdots\otimes a_n).$$
  Therefore, if $\sum_i x_i=0$, then $\dim V=M^2$ and $\operatorname{Tr}U=M$, giving signature
  $$\Bigl(\frac{M^2+M}{2},\frac{M^2-M}{2}\Bigr)=\Bigl(\frac{M(M+1)}2,\frac{M(M-1)}2\Bigr);$$
  and if $\sum_i x_i\ne0$, then $V=0$ and the signature is $(0,0)$. This is the stated signature formula.

  *Counting.* $K$ is a subgroup of $A\times A$. For fixed $D$-tuple $(a_i)$ with $M=M(a_i)$, the homomorphism $K^n\to K$, $(x_i)\mapsto\sum_i x_i$, is surjective with kernel of size $|K|^{n-1}$. Hence there are $|K|^{n-1}$ $x$-tuples with zero sum, each contributing $\operatorname{sig}(M)$, and $|K|^n-|K|^{n-1}$ with nonzero sum, each contributing $(0,0)$. Summing over all $|\mathrm{Irr}(D)|^n$ tuples of $D$ gives the multiset formula of the report (with the convention $\operatorname{sig}(0)=(0,0)$):
  $$\Bigl\{\,|K|^{n-1}\text{ copies of }\operatorname{sig}(M(a_1,\dots,a_n))
    \text{ for each fixed }D\text{-tuple},\quad |K|^n-|K|^{n-1}\text{ copies of }(0,0)\,\Bigr\}.$$

  *Explicit $A=\mathbb Z_2^2$ input and distinctness.* For $A=\mathbb Z_2^2$ the exact enumeration `.ultramath/​smxtlhid8/​m3/​scripts/​05_​pointed_​exotic.py` (rerun: `.ultramath/​smxttenm9/​m8/​work/​rerun_​m3_​05_​pointed_​exotic.out`) gives $16$ exotic anti-involutions for $q_{\mathrm{hyp}}$ with profile $\{4\!:\!12,8\!:\!4\}$ (so $4$ of them have $|K|=8$) and $4$ exotic anti-involutions for $q_{\mathrm{ch}}$ with profile $\{4\!:\!3,8\!:\!1\}$ (so $1$ has $|K|=8$); this reproduces §20 Theorem C. An explicit exotic $|K|=8$ matrix for $q_{\mathrm{hyp}}$ is
  $$\begin{pmatrix}0&1&0&1\\1&0&0&1\\1&1&1&1\\0&0&0&1\end{pmatrix}.$$
  Taking $D=\mathrm{Ising}_1$, the script `06_​signature_​tables.py` (rerun: `.ultramath/​smxttenm9/​m8/​work/​rerun_​m3_​06_​signature_​tables.out`; independently reproduced in `m8_​independent_​checks.out`) gives for $\mathcal C=P\boxtimes\mathrm{Ising}$:
  $$n=1:\quad \{(0,0)\!:\!11,(1,0)\!:\!1\}\ (\text{swap }|K|=4),\quad
    \{(0,0)\!:\!23,(1,0)\!:\!1\}\ (\text{exotic }|K|=8),\quad
    \{(0,0)\!:\!47,(1,0)\!:\!1\}\ (\text{preserve }|K|=16);$$
  $$n=2:\quad \{(0,0)\!:\!132,(1,0)\!:\!12\},\quad
    \{(0,0)\!:\!552,(1,0)\!:\!24\},\quad
    \{(0,0)\!:\!2256,(1,0)\!:\!48\};$$
  $$n=3:\quad \{(0,0)\!:\!1568,(1,0)\!:\!160\},\quad
    \{(0,0)\!:\!13184,(1,0)\!:\!640\},\quad
    \{(0,0)\!:\!108032,(1,0)\!:\!2560\}.$$
  More generally, the number of fixed simples of $\sigma$ is $|K|\cdot|\mathrm{Irr}(D)|$, so the multisets at length $n$ have different cardinalities for $|K|=8$ and $|K|=4$; hence the exotic structures have signature multisets distinct from every swap-type structure (which has $|K_P|=|A|=4$). For $D=\mathrm{Fib}$ the same formula applies with the Fibonacci return multiplicities.

**Theorem D.** $|\operatorname{Aut}^\otimes(\mathrm{Ising}^{\boxtimes2})|=16$ (8 fusion-ring automorphisms, each with coherence quotient $\mathbb Z/2$), whose monomial subgroup (preserving or swapping the two Ising factors) has order $4$ and whose exotic part has order $12$ ($6$ exotic permutations $\times$ $2$ coherences); $16\le|\operatorname{BrPic}(\mathrm{Ising}^{\boxtimes2})|$. Permutation-symmetry census for the centres $Z(\cdot)$: $|\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{twist},\mathrm{fusion})|$ equals $1,1,32,16,1$ for $Z(\mathrm{Ising})$, $Z(\mathrm{Fib})$, $Z(\mathrm{Ising}^{\boxtimes2})$, $Z(\mathrm{semion}\boxtimes\mathrm{Ising})$, $Z(\mathrm{Fib}\boxtimes\mathrm{Ising})$ (semion taken as in the source report, the pointed category $(\mathbb Z_2,\tfrac12)$). The source value $64$ for $\mathrm{semion}^{\boxtimes2}\boxtimes\mathrm{Ising}$ is erroneous: the source script used the cyclic group $\mathbb Z_4$ with twist list $(0,\tfrac12,\tfrac12,0)$ instead of $\mathbb Z_2^2$. For the correct product $\mathbb Z_2^2$ the value is $172032$; with the standard semion $(\mathbb Z_2,\tfrac14)$ the two values are $4$ and $384$.

**Proof.** The assertions about $\operatorname{Aut}^{\otimes}(\mathrm{Ising}^{\boxtimes2})$ are finite exact linear algebra; the census is a finite graph-automorphism computation.

  **1. Tensor autoequivalences and the coherence system.** For a tensor autoequivalence with object permutation $\pi$ and tensorator $j_{x,y}^z$, monoidal coherence with the associator $F$ is
  $$F^{\pi x,\pi y,\pi z}_{\pi w}[\pi a,\pi b]\,U_b=F^{xyz}_w[a,b]\,V_a,
    \qquad U_b=j_{y,z}^b j_{x,b}^w,\quad V_a=j_{x,y}^a j_{a,z}^w$$
  for all admissible channels $a,b$. For $\mathrm{Ising}^{\boxtimes n}$ the $F$-blocks are Kronecker products of $1\times1$ signs and the Ising Hadamard matrix, so each equation is monomial; in additive notation $j=\exp(2\pi i t)$ the system becomes an integer linear system in $t$ modulo $1$, with gauge transformations $t_{x,y}^z\mapsto t_{x,y}^z+\eta_z-\eta_x-\eta_y$. The script `.ultramath/​smxtlhid8/​m3/​scripts/​03_​aut_​tensor.sage` builds this system for every permutation in $\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{fusion})$ and computes its Smith normal form and the image of the gauge map; its rerun is `.ultramath/​smxttenm9/​m8/​work/​rerun_​m3_​03_​aut_​tensor.out`.

  For $\mathrm{Ising}$ (rank $3$): $\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{fusion})=1$, the unique permutation is feasible, and $H^2$ has $1$ component, torus rank $3/3$, no torsion, so $|\operatorname{Aut}^{\otimes}(\mathrm{Ising})|=1$. (This also agrees with the soft computation in Theorem B.)

  For $\mathrm{Ising}^{\boxtimes2}$ (rank $9$): $\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{fusion})$ has order $8$; I also checked in `.ultramath/​smxttenm9/​m8/​work/​m8_​fusion_​aut_​check.out` that the fusion-only permutation group has order $8$, so these are exactly the $8$ fusion-ring automorphisms. All $8$ permutations are feasible. For each of them the coherence matrix has $n_v=100$ variables and rank $91$ (nullity $9$); its Smith normal form has nonzero diagonal entries $1^{90},2$ (one torsion $\mathbb Z/2$; this is the exact content of the script output `tors [2], rank 91`. I recomputed the full Smith diagonal in `.ultramath/​smxttenm9/​m8/​work/​m8_​snf_​check.out`: $90$ ones and one $2$). The solution space is therefore $\mathbb T^9\times\mathbb Z/2$. The gauge image has full rank $9$ on $\mathbb T^9$ (determinant $4$; recorded in `.ultramath/​smxtlhid8/​m3/​work/​check_​auttensor_​I2.out`, `detA 4 rankA 9`), so the quotient is $\mathbb Z/2$. Hence
  $$|\operatorname{Aut}^{\otimes}(\mathrm{Ising}^{\boxtimes2})|=8\cdot2=16.$$
  (The report writes "Smith form $\operatorname{diag}(1^{91},2)$"; since the rank is $91$, the literal Smith form is $\operatorname{diag}(1^{90},2,0^9)$ on the $1168\times100$ equation matrix; only the torsion entry $2$ matters.)

  Among the eight fusion-ring permutations one is the identity, one is the factor swap and six are exotic; each has two coherence classes, so the monomial subgroup (preserving or swapping the factors) has order $1\cdot2+1\cdot2=4$ and the exotic part has order $6\cdot2=12$. Since $\operatorname{Aut}^{\otimes}(\mathcal C)$ is contained in $\operatorname{BrPic}(\mathcal C)$ (tensor autoequivalences give invertible bimodule categories, i.e. elements of the Brauer–Picard group), this yields
  $$16\le |\operatorname{BrPic}(\mathrm{Ising}^{\boxtimes2})|.$$

  **2. Permutation-symmetry census.** The script `.ultramath/​smxtlhid8/​m3/​scripts/​02_​aut_​perm_​tables.sage` (rerun: `.ultramath/​smxttenm9/​m8/​work/​rerun_​m3_​02_​aut_​perm_​tables.out`) computes the automorphism group of the coloured graph with one vertex per simple object (coloured by $d^2$, and by twist in the twist-preserving column) and one vertex per ordered fusion triple $(i,j,k)$ joined to $i,j,k$ by edges labelled $1,2,3$. The values $|\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{twist},\mathrm{fusion})|$ (TW) and $|\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{fusion})|$ (NO) are:

  | $\mathcal C$ (centre) | rank | TW | NO |
  |---|---|---|---|
  | $Z(\mathrm{Ising})$ | 9 | 1 | 8 |
  | $Z(\mathrm{Fib})$ | 4 | 1 | 2 |
  | $Z(\mathrm{Ising}^{\boxtimes2})$ | 81 | 32 | 98304 |
  | $Z(\mathrm{semion}\boxtimes\mathrm{Ising})$ | 36 | 16 | 12288 |
  | $Z(\mathrm{Fib}\boxtimes\mathrm{Ising})$ | 36 | 1 | 16 |
  | $Z(\mathrm{semion}^{\boxtimes2}\boxtimes\mathrm{Ising})$ | 144 | **64 (erroneous)** | 196608 |

  **Correction of the last row.** The source script defines `S = pointed(2,[0,1/​2])` and `S2 = pointed(4,[0,1/​2,1/​2,0])`; the helper `pointed(n,qvals)` uses cyclic addition $(i+j)\bmod n$, so `S2` is the cyclic group $\mathbb Z_4$ with that twist list, not the Deligne product $\mathrm{semion}^{\boxtimes2}=(\mathbb Z_2\times\mathbb Z_2,q\oplus q)$ of two copies of $(\mathbb Z_2,1/2)$. Recomputing the coloured-graph automorphism group for the correct product group $\mathbb Z_2^2$ gives (`.ultramath/​smxttenm9/​m8/​work/​m8_​semion2_​check.out`)
  $$|\operatorname{Aut}_{\mathrm{perm}}(d^2,\mathrm{twist},\mathrm{fusion})|
    \bigl(Z(\mathrm{semion}^{\boxtimes2}\boxtimes\mathrm{Ising})\bigr)=172032,
    \qquad \text{NO}=10569646080,$$
  and the printed values $64$ and $196608$ are those of the cyclic $\mathbb Z_4$ object `pointed(4,[0,1/​2,1/​2,0])`. For comparison, if "semion" is taken as the standard UMTC $(\mathbb Z_2,1/4)$ (twist $i$) instead of the report's literal $(\mathbb Z_2,1/2)$, the corresponding values are TW $=4$ for $Z(\mathrm{semion}\boxtimes\mathrm{Ising})$ and TW $=384$ for $Z(\mathrm{semion}^{\boxtimes2}\boxtimes\mathrm{Ising})$ (with NO $=12288$ and $10569646080$ respectively); see `.ultramath/​smxttenm9/​m8/​work/​m8_​semion_​check2.out`. Under the literal convention of the report, the first semion row $16$ is correct; the last TW value $64$ is not. All other rows ($1,1,32,1$) and the NO values in the first five rows are reproduced by the rerun.

## 7. Open problems

1. Six-anyon sector: the $\mathrm{PSp}(4,\mathbb Z/N)$ and Lagrangian-orbit conjecture, multiplicities at composite $N$, mixed tuples $(\psi_+,\psi_+,\psi_-,\psi_-)$ (which need the full $4$-anyon Racah matrix), $n>6$ and other cuts; an exact diameter/girth formula for $\mathrm{PSL}(2,\mathbb Z/N)$; other categorical families.

2. Mixed-tuple chirality detection beyond fixed words; whether any Schmidt-spectral property is an orbit invariant separating $\mathcal C$ from $\mathcal C^{\mathrm{rev}}$.

3. Quantum-query lower bounds for the exact tasks beyond the gap-lemma family.

4. Exact $\operatorname{BrPic}$ of $\mathrm{Ising}^{\boxtimes2}$ (the $\theta$-action $h\mapsto\tau_0h\tau_0^{-1}$ on the $6$ exotic permutations / $12$ exotic elements); chirality detection for non-pointed pairs other than $\mathcal D\boxtimes\mathcal D$ vs $\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$; full signature multiset for arbitrary non-pointed centres; products with $\operatorname{BrPic}(D)\ne1$.

## 8. Conclusion

The two halves of this paper answer the same kind of question — which properties of a modular tensor category are visible to the invariants that braid-generated states and $\mathbb Z_2^T$ structures supply — and in both cases the answer separates sharply between what is complete and what is blind.

On the braid side, reversal invariance is gauge-free (Theorem 2.1): the braid orbit of a state and every length-filtered Schmidt-spectrum multiset over it agree for $\mathcal C$ and $\mathcal C^{\mathrm{rev}}$, and doubling is invisible (Theorem 2.3). Individual fixed words can still detect reversal asymmetry (Proposition 2.2), but no orbit-level spectral statistic does. The metaplectic family is exactly solvable: the generators have a Weil normal form (Theorem 2.4), the projective image is $PSL(2,\mathbb Z/N)$ (Theorem 2.5), the vacuum orbit is $\mathbb P^1(\mathbb Z/N)$, and the spectra take the values $1/Q$ and $2/Q$ on their support with quantised gap $1/N$ (Theorem 2.6), so an orbit-level statistic sees only the orbit type. The two extremes behave as expected: density for Fibonacci $B_4$ (Theorem 2.7) and Clifford quantisation for Ising (Theorem 2.8). The word-length geometry depends only on $N$ (Theorem 2.9), the shells of $\mathrm{PSL}(2,\mathbb Z)$ grow as $3\cdot2^d$ (Theorem 2.10), the finite quotients are censused through $N=120$ (Proposition 2.11), and the six-anyon sector exhibits the same flat spectra with explicit multiplicities (Theorem 2.12) and vacuum fidelity $1/N$ for type-$Q=N$ states (Proposition 2.13). On the algorithmic side, the gap lemma gives the $\Omega(2^{n/2})$ amplitude-estimation lower bound for the pointed family of §2.5, while a metaplectic word of length $L$ is evaluated exactly in $O(L)$ ring operations; what QSVD/QSVT cannot do is certify exact rank, order or cohomological data (§2.5).

On the categorical side, fixed-tuple signatures of $\mathbb Z_2^T$ structures form a hierarchy of computable invariants. Centre factor swaps give the closed form $(M(M+1)/2,M(M-1)/2)$ (Theorem 3.1), determined by the fusion multiplicity $M$ alone; coherence does not change the involution $U$. Kramers and weighted signatures refine the constant sign: the Kramers signature has $p-q=\sum_{a\in K}\theta_a\eta_a$ (Theorem 4.1), weight $d_a$ produces the Wang–Levin numerator, and weight $d_a^2$ is not the anomaly (Theorems 4.2–4.3); on the metaplectic family the Wang–Levin indicator is never $\pm1$ (Theorem 4.4). On centres of pointed categories the classification closes: through the $\operatorname{BrPic}$ torsor reduction (Proposition 5.1) the fixed-tuple signature multiset at length $n$ depends only on $|K_\sigma|$ (Theorem 5.2), odd order is blind to chirality (Theorem 5.3), and the $2$-primary census is exact (Theorem 5.4). The non-pointed sector departs from this rigidity: the centres of $\mathcal D\boxtimes\mathcal D$ and $\mathcal D\boxtimes\mathcal D^{\mathrm{rev}}$ are isomorphic, so centre signatures do not detect chirality (Theorem A); $\operatorname{BrPic}(\mathrm{Ising}_\nu)=\operatorname{BrPic}(\mathrm{Fib})=1$ (Theorem B); exotic non-pointed structures exist (Theorem C); and $|\operatorname{Aut}^\otimes(\mathrm{Ising}^{\boxtimes2})|=16$ (Theorem D).

Two caveats bound the picture. The metaplectic Weil normal form (Theorems 2.5–2.6) assumes the classical level-$N$ theta/Weil representation and the $2|2$ cut of $\psi_+^{\otimes4}$; only finite instances of the representation were verified. And the classification of $\mathbb Z_2^T$ structures on non-pointed centres is complete only in the pointed sector, with the addendum's rigidity and blindness results covering Ising, Fibonacci and their products. The concrete remaining questions — the six-anyon conjectures of §2.6, quantum-query lower bounds, the exact $\operatorname{BrPic}$ of $\mathrm{Ising}^{\boxtimes2}$ and chirality detection for general non-pointed pairs — are collected in §7.

## References

Source document: `results/​reality-quantum-connections.md` §§1–2, 7, 9.1, 12, 17, 20, 22, 25, 26; source results from `results/​tex/​reality.tex` §11 and Open Problem items 7–12. Member reports and certificates: `.ultramath/​smxt17dko/​m4/​`, `.ultramath/​smxskszle/​m6/​`, `.ultramath/​smxskszle/​m8/​`, `.ultramath/​smxshs6e8/​m7/​`, `.ultramath/​smxt17dko/​m8/​`, `.ultramath/​smxt17dko/​m7/​`, `.ultramath/​smxtlhid8/​m2/​`, `.ultramath/​smxtlhid8/​m3/​`, `.ultramath/​smxttenm9/​m5/​`, `.ultramath/​smxttenm9/​m8/​`.

*Note on references.* Labels of the form `prop:...`, `thm:...`, `cor:...`, `def:...`, `sec:...` are the LaTeX labels of `results/​tex/​reality.tex`. Where a proof cites “the report”, it means the member report of the source section named in the statement’s parenthetical (e.g. “§12 Theorem 7.1” refers to `.ultramath/​smxskszle/​m8/​report.md`).
