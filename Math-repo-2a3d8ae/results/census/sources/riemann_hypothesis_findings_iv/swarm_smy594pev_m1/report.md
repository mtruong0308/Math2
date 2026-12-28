# Exact complex-slope determinacy of complex affine-ray zero moments, with an algebraic-degree criterion for every shift

**Member:** m1, swarm `smy594pev`  
**Status:** self-contained unconditional theorem on the abstract class of reduced admissible zero multisets (A2)–(A3) of archived Part II. The Riemann Hypothesis is neither asserted nor disproved and is not used as a hypothesis. No constructed model is claimed to be the zero multiset of the Riemann $\xi$-function.

---

## 0. Setup and the precise open point

We use the definitions of archived `smy3fiw8o/m2` (Part II). Let
$$S:=\{z\in\mathbb C:0<\Re z<1\}.$$
A multiset $\mathcal Z\subset S$ is **admissible** in the sense of Part II if

- (A1) $\mathcal Z$ is invariant under $z\mapsto\bar z$ and under $z\mapsto1-z$;
- (A2) $\mathcal Z$ has no finite accumulation point and $\inf_{z\in\mathcal Z}|z|>0$;
- (A3) $N_{\mathcal Z}(R):=\#\{z\in\mathcal Z:|z|\le R\}=O(R\log R)$ as $R\to\infty$.

In this report we call a multiset **reduced-admissible** if it satisfies (A2)–(A3); no symmetry (A1) is needed for uniqueness. All multisets are counted with multiplicity, and the empty multiset is allowed.

For $\rho\in S$ we use the principal logarithm
$$\Log\rho=\log|\rho|+i\arg\rho,\qquad \arg\rho\in\left(-\frac\pi2,\frac\pi2\right),$$
and for $w\in\mathbb C$,
$$\rho^{-w}:=\exp(-w\Log\rho).$$
For $\Re w>1$ and reduced-admissible $\mathcal Z$ the **complex fractional moment**
$$F_{\mathcal Z}(w):=\sum_{\rho\in\mathcal Z}\rho^{-w}$$
converges absolutely and is holomorphic in $\{\Re w>1\}$ (archived Part II Theorem 2.1; see also (0.2) below).

Archived `smy58ipnt/m3` considered complex affine rays
$$w_n=b+an,\qquad n\ge N_0,\qquad a>0\ \text{real},\ b\in\mathbb C,\ \Re(b+aN_0)>1, \tag{0.1}$$
and proved that the ray moments $F_{\mathcal Z}(b+an)$ determine a reduced-admissible model uniquely for every real slope $0<a\le2$ and every complex shift $b$, while uniqueness fails for every real slope $a>2$ at the particular shift $b=a/2$. Its stated limitations leave open: complex slopes $a\in\mathbb C$, an exhaustive classification of the shifts $b$ when $a>2$, and the boundary case $\Re(b+aN_0)=1$.

Here all three points are settled completely for every slope $a$ with $\Re a>0$.

### 0.1 Elementary consequence of reduced admissibility

For every $s>1$,
$$\sum_{\rho\in\mathcal Z}|\rho|^{-s}<\infty. \tag{0.2}$$
Indeed, integrating by parts against $N_{\mathcal Z}$ (or using (A2) and (A3)),
$\sum_\rho|\rho|^{-s}=s\int_{r_0}^\infty R^{-s-1}N_{\mathcal Z}(R)\,dR<\infty$
with $r_0:=\inf_{\rho\in\mathcal Z}|\rho|>0$. Consequently, if $\Re w>1$, then
$|\rho^{-w}|=e^{-\Re w\log|\rho|+\Im w\arg\rho}\le e^{|\Im w|\pi/2}|\rho|^{-\Re w}$,
so the series $F_{\mathcal Z}(w)$ converges absolutely and locally uniformly on $\{\Re w>1\}$.

---

## 1. Main results

Throughout this section let $a\in\mathbb C$ satisfy
$$\alpha:=\Re a>0,\qquad \beta:=\Im a,$$
and define the real parameter
$$\rho(a):=\frac{|a|^2}{2\Re a}=\frac{\alpha^2+\beta^2}{2\alpha}>0. \tag{1.1}$$
Notice that
$$\rho(a)-1=\frac{|a-1|^2-1}{2\alpha},
\qquad\text{hence}\qquad
\rho(a)\le1\iff |a-1|\le1. \tag{1.2}$$
Put also
$$\Delta:=\frac{2\pi i}{a},\qquad
u:=\Im\Delta=\frac{2\pi\alpha}{|a|^2}=\frac{\pi}{\rho(a)}>0, \tag{1.3}$$
and, for $b\in\mathbb C$,
$$z=z(a,b):=\exp(-b\Delta)=\exp\!\left(-\frac{2\pi i b}{a}\right)\in\mathbb C^\times. \tag{1.4}$$
If $b$ has $\Re(b+aN_0)>1$ for some $N_0\in\mathbb Z_{\ge1}$, then all moments on the ray (0.1) are absolutely convergent because $\Re(b+an)=\Re(b+aN_0)+(n-N_0)\alpha>1$ for $n\ge N_0$.

### Theorem 1 (Complete complex affine-ray determinacy criterion)

Let $a\in\mathbb C$ with $\Re a>0$, let $b\in\mathbb C$, and let $N_0\in\mathbb Z_{\ge1}$ satisfy $\Re(b+aN_0)>1$. Define $\rho(a)$ and $z$ by (1.1) and (1.4). For the class of reduced-admissible multisets (A2)–(A3), the following are equivalent:

1. For every pair $\mathcal Z_1,\mathcal Z_2$ of reduced-admissible multisets,
   $$\bigl(\,\forall n\ge N_0:\ F_{\mathcal Z_1}(b+an)=F_{\mathcal Z_2}(b+an)\,\bigr)\quad\Longrightarrow\quad \mathcal Z_1=\mathcal Z_2 \ \text{as multisets}. \tag{1.5}$$
2. Either $z$ is transcendental over $\mathbb Q$, or $z$ is algebraic over $\mathbb Q$ with
   $$[\mathbb Q(z):\mathbb Q]\ge \rho(a). \tag{1.6}$$

Both directions are constructive: when (2) holds the residues at all power-map poles force equality of multiplicities; when (2) fails, Theorem 2 below produces explicit finite distinct models with identical moments on the whole ray.

### Theorem 2 (Explicit models when the criterion fails)

Let $a\in\mathbb C$ with $\Re a>0$, let $b\in\mathbb C$, $N_0\in\mathbb Z_{\ge1}$ with $\Re(b+aN_0)>1$, and suppose $z=e^{-2\pi ib/a}$ is algebraic over $\mathbb Q$ of degree
$$d:=[\mathbb Q(z):\mathbb Q]<\rho(a). \tag{1.7}$$
Let $P(X)=\sum_{m=0}^d c_mX^m\in\mathbb Z[X]$ be a primitive minimal polynomial of $z$ over $\mathbb Q$ (so $c_0c_d\ne0$). Put
$$\theta_0:=-\frac d2\,u,\qquad u=\Im\Delta=\frac{\pi}{\rho(a)}\in(0,\pi), \tag{1.8}$$
and choose $r_0>0$ small enough that
$$r_0\,e^{m\Re\Delta}\cos(\theta_0+mu)<1
\qquad\text{for every }m=0,\dots,d. \tag{1.9}$$
Define, for $m=0,\dots,d$,
$$\rho_m:=r_0e^{m\Re\Delta}e^{i(\theta_0+mu)}. \tag{1.10}$$
Then:

- every $\rho_m$ lies in $S$, the points $\rho_0,\dots,\rho_d$ are distinct, and
  $$\rho_m=\rho_0e^{m\Delta},\qquad \Log\rho_m=\Log\rho_0+m\Delta,\qquad \rho_m^{\,a}=\rho_0^{\,a}; \tag{1.11}$$
- with $n_m^+:=\max(c_m,0)$ and $n_m^-:=\max(-c_m,0)$, let $\mathcal Z_+$ (respectively $\mathcal Z_-$) be the finite multiset containing $n_m^+$ copies of $\rho_m$ (respectively $n_m^-$ copies of $\rho_m$), $m=0,\dots,d$. Then $\mathcal Z_+,\mathcal Z_-$ satisfy (A2)–(A3), are distinct, and
  $$F_{\mathcal Z_+}(b+an)=F_{\mathcal Z_-}(b+an)
  \qquad\text{for every }n\in\mathbb Z\text{ with }\Re(b+an)>1; \tag{1.12}$$
  in particular they agree for all $n\ge N_0$.

### Corollary 1.1 (The determinacy region is the closed disk $|a-1|\le1$)

For $a\in\mathbb C$ with $\Re a>0$, determinacy holds for **every** shift $b$ (with any admissible $N_0$ satisfying $\Re(b+aN_0)>1$) if and only if
$$|a-1|\le1.$$
If $|a-1|>1$, determinacy already fails at $b=0$ and at $b=a/2$.

### Corollary 1.2 (Real slopes and every shift $b$; exhaustion of the $a>2$ case)

Let $a>0$ be real, so $\rho(a)=a/2$ and $z=e^{-2\pi ib/a}$.

1. If $0<a\le2$, then determinacy holds for every $b\in\mathbb C$ and every $N_0$ with $\Re(b+aN_0)>1$. (This recovers Theorem 1 of archived `smy58ipnt/m3`.)
2. If $a>2$, then determinacy holds if and only if $z$ is transcendental or algebraic of degree $\ge a/2$. In particular, determinacy fails precisely on the countable set
   $$\left\{\,b\in\mathbb C:\ e^{-2\pi ib/a}\ \text{is algebraic of degree}<a/2\,\right\}, \tag{1.13}$$
   and holds for every other $b$; it fails at $b=0$ (two singleton models) and at $b=a/2$ (a symmetric two-point model against the empty model, which recovers Theorem 2 of `smy58ipnt/m3`). Failure is not confined to those two shifts: for example, at $a=5$ and $b=-5/3$ one has $z=e^{2\pi i/3}$, a root of $1+X+X^2$ of degree $2<5/2$, and for small $r>0$ the unweighted three-point model
   $$\{re^{-2\pi i/5},\ r,\ re^{2\pi i/5}\}$$
   has all ray moments equal to zero, hence agrees with the empty model on $w_n=-5/3+5n$ for every $n\ge1$.

Thus the unclassified shifts $b$ in the $a>2$ case left open by `smy58ipnt/m3` are completely classified, and failure is the exception rather than the rule for fixed real $a>2$.

### Corollary 1.3 (Boundary sample $\Re(b+aN_0)=1$)

Let $\Re a>0$, $b\in\mathbb C$, $N_0\in\mathbb Z_{\ge1}$ and suppose $\Re(b+aN_0)=1$. If two reduced-admissible models satisfy
$$F_{\mathcal Z_1}(b+an)=F_{\mathcal Z_2}(b+an)\qquad\text{for all }n\ge N_0+1, \tag{1.14}$$
and the algebraic condition (1.6) holds for the same $z=e^{-2\pi ib/a}$, then $\mathcal Z_1=\mathcal Z_2$. Indeed, $\Re(b+a(N_0+1))=1+\alpha>1$, so Theorem 1 applies to the tail starting at $N_0+1$. In particular the boundary does not create a new obstruction for an infinite ray; only the first sample can fail absolute convergence.

### Corollary 1.4 (Explicit elementary counterexamples)

- **(Singleton pair at $b=0$.)** For every $a\in\mathbb C$ with $\Re a>0$ and $|a-1|>1$, let $u=\Im\Delta\in(0,\pi)$ and choose $r>0$ so small that both
  $$\rho_0:=re^{-iu/2},\qquad \rho_1:=re^{\Re\Delta}e^{iu/2}$$
  belong to $S$. Then $\rho_1=\rho_0e^\Delta$, $\rho_0^a=\rho_1^a$, and the two singleton models $\{\rho_0\}$ and $\{\rho_1\}$ satisfy
  $$F_{\{\rho_0\}}(an)=F_{\{\rho_1\}}(an)=\rho_0^{-an}
  \qquad\text{whenever }n\alpha>1.$$
- **(Symmetric pair at $b=a/2$.)** For every $a\in\mathbb C$ with $\Re a>0$ and $|a-1|>1$, the models $\varnothing$ and $\{\rho_0,\rho_1\}$ with the same construction and $b=a/2$ satisfy $F_{\{\rho_0,\rho_1\}}(b+an)=0$ for all $n$ with $\Re(b+an)>1$. If $a>2$ is real and one chooses $r=1/(2\cos(\pi/a))$, then
  $$\rho_0=\frac12-\frac i2\tan\frac\pi a,\qquad \rho_1=\frac12+\frac i2\tan\frac\pi a,$$
  so this is exactly the fully admissible symmetric counterexample of `smy58ipnt/m3`.

---

## 2. Proofs

### 2.1 The generating function and its residues for complex $a$

**Lemma 2.1.** Let $a\in\mathbb C$ with $\alpha=\Re a>0$, $b\in\mathbb C$, $N_0\ge1$ with $\Re(b+aN_0)>1$, and let $\mathcal Z$ be reduced-admissible. Put $P_{\mathcal Z}:=\{\rho^a:\rho\in\mathcal Z\}$. Then:

1. For $\delta:=1/\bigl(2\sup_{\rho\in\mathcal Z}|\rho^{-a}|\bigr)>0$ and $|t|<\delta$, the series
   $$G_{\mathcal Z}(t):=\sum_{n=N_0}^\infty F_{\mathcal Z}(b+an)\,t^{\,n-N_0}
   =\sum_{\rho\in\mathcal Z}\frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}} \tag{2.1}$$
   converges absolutely, and $G_{\mathcal Z}$ is holomorphic on $|t|<\delta$.
2. The function
   $$H_{\mathcal Z}(t):=\sum_{\rho\in\mathcal Z}
   \frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}}\qquad(t\in\mathbb C\setminus P_{\mathcal Z}) \tag{2.2}$$
   converges locally uniformly on $\mathbb C\setminus P_{\mathcal Z}$ and is holomorphic there. The set $P_{\mathcal Z}$ is locally finite in $\mathbb C$ and contained in $\mathbb C^\times$.
3. For every $\rho_0\in\mathcal Z$, near $t_0=\rho_0^a$ one has
   $$\frac{\rho_0^{-(b+aN_0)}}{1-t\rho_0^{-a}}
   =-\frac{\rho_0^{-(b+a(N_0-1))}}{t-\rho_0^a}, \tag{2.3}$$
   and in general
   $$\operatorname*{Res}_{t=t_0}H_{\mathcal Z}(t)
   =-\sum_{\substack{\rho\in\mathcal Z\\ \rho^a=t_0}}
   \rho^{-(b+a(N_0-1))}. \tag{2.4}$$

*Proof.* Since $\rho^{-a}=\exp(-a\Log\rho)$, we have for all $k\ge0$
$$\rho^{-(b+a(N_0+k))}=\rho^{-(b+aN_0)}(\rho^{-a})^k.$$
Also
$$|\rho^{-a}|=\exp(-\alpha\log|\rho|+\beta\arg\rho)
=|\rho|^{-\alpha}e^{\beta\arg\rho}\le e^{|\beta|\pi/2}|\rho|^{-\alpha},$$
so $|\rho^{-a}|\to0$ uniformly as $|\rho|\to\infty$ and the supremum defining $\delta$ is finite by (A2). For $|t|<\delta$ we have $|t\rho^{-a}|\le1/2$ for all $\rho\in\mathcal Z$, so
$$\sum_{\rho\in\mathcal Z}\sum_{k\ge0}
\left|\rho^{-(b+aN_0)}\right|\,|t|^k|\rho^{-a}|^k
\le2\sum_{\rho\in\mathcal Z}\left|\rho^{-(b+aN_0)}\right|<\infty,$$
the last sum converging by (0.2) since $\Re(b+aN_0)>1$. Termwise summation and the geometric series give (2.1) and the first part.

For local uniform convergence of (2.2), let $K\subset\mathbb C\setminus P_{\mathcal Z}$ be compact and let $R=\max_{t\in K}|t|$. As $|\rho|\to\infty$, $|\rho^{-a}|\to0$, so only finitely many $\rho\in\mathcal Z$ satisfy $|\rho^{-a}|>1/(2R)$ (indeed $|\rho|$ is then bounded, and (A2) gives finiteness). For all remaining $\rho$ we have $|1-t\rho^{-a}|\ge1-|t||\rho^{-a}|\ge1/2$ and hence
$$\left|\frac{\rho^{-(b+aN_0)}}{1-t\rho^{-a}}\right|
\le2\left|\rho^{-(b+aN_0)}\right|,$$
which is summable by (0.2). The finitely many exceptional terms are continuous on $K$ because $K\cap P_{\mathcal Z}=\varnothing$. This gives holomorphy on $\mathbb C\setminus P_{\mathcal Z}$.

Finally, if $|t|\le R$ and $t=\rho^a$, then $|\rho|^\alpha e^{-\beta\arg\rho}\le R$, so $|\rho|\le(R e^{|\beta|\pi/2})^{1/\alpha}$ and only finitely many such $\rho$ exist by (A2). Also $\rho^a\ne0$. Formula (2.3) follows from
$$1-t\rho^{-a}=\frac{\rho^a-t}{\rho^a},$$
so that
$$$$\\frac{\\rho^{-(b+aN_0)}}{1-t\\rho^{-a}}
=\\frac{\\rho^{-(b+aN_0)}\\rho^a}{\\rho^a-t}
=-\\frac{\\rho^{-(b+aN_0)+a}}{t-\\rho^a}
=-\\frac{\\rho^{-(b+a(N_0-1))}}{t-\\rho^a};$$$$
summing the finitely many terms with $\rho^a=t_0$ gives (2.4). $\square$

### 2.2 Injectivity of $\rho\mapsto\rho^a$ on the strip

**Lemma 2.2.** Let $a\in\mathbb C$ with $\Re a>0$ and $\rho(a)=|a|^2/(2\Re a)$. The map $\rho\mapsto\rho^a=\exp(a\Log\rho)$ is injective on $S=\{0<\Re z<1\}$ if and only if $|a-1|\le1$. Equivalently, it is non-injective if and only if $\rho(a)>1$; when $\rho(a)>1$, every pair
$$\rho_0=re^{-iu/2},\qquad \rho_1=re^{\Re\Delta}e^{iu/2}
\quad(0<r\text{ small}) \tag{2.5}$$
with $u=\Im\Delta\in(0,\pi)$ lies in $S$ and satisfies $\rho_0^a=\rho_1^a$.

*Proof.* Suppose $\rho_1^a=\rho_2^a$ with $\rho_1,\rho_2\in S$. Then $\exp(a(\Log\rho_1-\Log\rho_2))=1$, so there exists $k\in\mathbb Z$ with
$$\Log\rho_1-\Log\rho_2=k\Delta,\qquad \Delta=\frac{2\pi i}{a}.$$
If $k=0$ then $\Log\rho_1=\Log\rho_2$, hence $\rho_1=\rho_2$. If $k\ne0$, taking imaginary parts gives
$$\Im(\Log\rho_1-\Log\rho_2)=k\,u,\qquad u=\Im\Delta=\frac{\pi}{\rho(a)}>0.$$
Since $\Log\rho_1,\Log\rho_2$ have imaginary parts in $(-\pi/2,\pi/2)$, their difference has imaginary part in $(-\pi,\pi)$. Hence $|k|u<\pi$. For $|k|\ge1$ this forces $u<\pi$, i.e. $\rho(a)>1$. Therefore if $\rho(a)\le1$ then $k=0$ and injectivity holds; by (1.2) this is exactly $|a-1|\le1$.

Conversely, if $\rho(a)>1$ then $0<u<\pi$. The points $\rho_0,\rho_1$ in (2.5) lie in $S$ for $r>0$ small enough because $|\arg\rho_j|\le u/2<\pi/2$ and their real parts are proportional to $r$. We have
$$\Log\rho_1-\Log\rho_0=\Re\Delta+i u=\Delta,$$
since $\Delta=\Re\Delta+iu$, so $\rho_1=\rho_0e^\Delta$ and
$$\rho_1^a=\exp(a(\Log\rho_0+\Delta))
=\exp(a\Log\rho_0+2\pi i)=\rho_0^a.$$
Also $\rho_1\ne\rho_0$ because $0<u<\pi<2\pi$. This proves non-injectivity and the explicit collision. $\square$

### 2.3 Proof of Theorem 1: uniqueness when (2) holds

Assume condition (2) of Theorem 1 and suppose $F_{\mathcal Z_1}(b+an)=F_{\mathcal Z_2}(b+an)$ for all $n\ge N_0$. By Lemma 2.1, the two generating functions $G_{\mathcal Z_1}$ and $G_{\mathcal Z_2}$ have the same Taylor expansion at $t=0$, so their meromorphic extensions $H_{\mathcal Z_1}$ and $H_{\mathcal Z_2}$ agree on a neighbourhood of $0$. The domain $\mathbb C\setminus(P_{\mathcal Z_1}\cup P_{\mathcal Z_2})$ is connected (the complement of a locally finite subset of $\mathbb C$), so the identity theorem gives
$$H_{\mathcal Z_1}=H_{\mathcal Z_2}
\qquad\text{on }\mathbb C\setminus(P_{\mathcal Z_1}\cup P_{\mathcal Z_2}). \tag{2.6}$$
In particular, at every $t\in P_{\mathcal Z_1}\cup P_{\mathcal Z_2}$ the residues of the two functions coincide.

Fix such a $t$, choose $\rho_0\in S$ with $\rho_0^a=t$, and write $\theta_0=\Im\Log\rho_0$. Any $\rho\in S$ with $\rho^a=t$ satisfies
$$\Log\rho=\Log\rho_0+m\Delta\qquad\text{for some }m\in\mathbb Z, \tag{2.7}$$
because $\exp(a(\Log\rho-\Log\rho_0))=1$. Conversely, if $m\in\mathbb Z$ is such that $\theta_0+mu\in(-\pi/2,\pi/2)$ and $0<\Re(\rho_0e^{m\Delta})<1$, then $\rho_0e^{m\Delta}\in S$ has principal logarithm $\Log\rho_0+m\Delta$ and satisfies $(\rho_0e^{m\Delta})^a=t$. Hence the preimages of $t$ in $S$ are exactly the points $\rho_0e^{m\Delta}$ with $m$ in the finite set
$$M_t:=\bigl\{m\in\mathbb Z:\ |\theta_0+mu|<\pi/2,\ \ 0<\Re(\rho_0e^{m\Delta})<1\bigr\},$$
each with principal logarithm $\Log\rho_0+m\Delta$. (These points are distinct: if $\rho_0e^{m\Delta}=\rho_0e^{m'\Delta}$ with $m\ne m'$, then $(m-m')u\in2\pi\mathbb Z$, impossible since $|m-m'|u<\pi$ below.) Moreover, if $m,m'\in M_t$, then
$$|m-m'|u=|\theta_0+mu-(\theta_0+m'u)|<\pi,
\quad\text{so}\quad
\max M_t-\min M_t<\frac{\pi}{u}=\rho(a). \tag{2.8}$$
Let $n^{(j)}_{t,m}$ denote the multiplicity of $\rho_0e^{m\Delta}$ in $\mathcal Z_j$ (zero if the point is absent). Then $n^{(j)}_{t,m}=0$ for $m\notin M_t$, and by (2.4) residue equality at $t$ reads
$$\sum_{m\in M_t}
\left(n^{(1)}_{t,m}-n^{(2)}_{t,m}\right)
(\rho_0e^{m\Delta})^{-(b+a(N_0-1))}=0. \tag{2.9}$$
For $m\in M_t$, using $\Log(\rho_0e^{m\Delta})=\Log\rho_0+m\Delta$,
$$(\rho_0e^{m\Delta})^{-(b+a(N_0-1))}
=\rho_0^{-(b+a(N_0-1))}
e^{-m(b+a(N_0-1))\Delta}
=\rho_0^{-(b+a(N_0-1))}z^m, \tag{2.10}$$
because $a\Delta=2\pi i$ implies $e^{-ma(N_0-1)\Delta}=e^{-2\pi im(N_0-1)}=1$, and $e^{-mb\Delta}=z^m$ by (1.4). Since $\rho_0^{-(b+a(N_0-1))}\ne0$, (2.9) becomes
$$Q_t(z)=0,\qquad
Q_t(X):=\sum_{m\in M_t}\left(n^{(1)}_{t,m}-n^{(2)}_{t,m}\right)X^m. \tag{2.11}$$

If $z$ is transcendental, (2.11) forces $Q_t\equiv0$. If $z$ is algebraic of degree $d=[\mathbb Q(z):\mathbb Q]\ge\rho(a)$ and $Q_t\not\equiv0$, divide $Q_t$ by its lowest power of $X$ to obtain a nonzero polynomial in $\mathbb Z[X]$ of degree equal to $\max M_t-\min M_t$ (when restricted to the support of its nonzero coefficients, which is contained in $M_t$), vanishing at $z$; its degree is therefore at least the degree $d$ of the minimal polynomial of $z$. On the other hand its degree is at most $\max M_t-\min M_t<\rho(a)\le d$ by (2.8), a contradiction. Hence again $Q_t\equiv0$.

Thus for every $t$ and every $m\in M_t$,
$n^{(1)}_{t,m}=n^{(2)}_{t,m}$.
Given any $\rho\in S$ appearing in either model, take $t=\rho^a$; then $\rho=\rho_0e^{m\Delta}$ for some $m\in M_t$ (with the chosen preimage $\rho_0$), so the multiplicities of $\rho$ in $\mathcal Z_1$ and $\mathcal Z_2$ are equal. Hence $\mathcal Z_1=\mathcal Z_2$ as multisets. This proves $(2)\Rightarrow(1)$ in Theorem 1. $\square$

### 2.4 Proof of Theorem 2: construction when (2) fails

Suppose $z$ is algebraic of degree $d<\rho(a)$. Since $d\ge1$, we have $\rho(a)>1$, so by (1.3)
$$0<u=\frac{\pi}{\rho(a)}<\pi.$$
Let $P(X)=\sum_{m=0}^d c_mX^m\in\mathbb Z[X]$ be a primitive minimal polynomial of $z$; since $z\ne0$, $c_0\ne0$, and $c_d\ne0$ by minimality.

Define $\theta_0=-du/2$ and $\theta_m=\theta_0+mu$ for $0\le m\le d$. Then
$$|\theta_m|=\left|m-\frac d2\right|u\le \frac d2u<\frac{\pi}{2}, \tag{2.12}$$
because $du=\pi d/\rho(a)<\pi$. In particular $\cos\theta_m>0$. Choose $r_0>0$ satisfying (1.9); this is possible because the set of inequalities is finite. Let $\rho_0=r_0e^{i\theta_0}$ and $\rho_m=r_0e^{m\Re\Delta}e^{i\theta_m}$ as in (1.10). Then
$$\rho_m=\rho_0e^{m\Delta},\qquad
\Log\rho_m=\log r_0+m\Re\Delta+i\theta_m=\Log\rho_0+m\Delta,$$
since $\theta_m\in(-\pi/2,\pi/2)$ is the principal argument of $\rho_m$. By (1.9), $0<\Re\rho_m=r_0e^{m\Re\Delta}\cos\theta_m<1$, so $\rho_m\in S$.

To see that the $\rho_m$ are distinct, suppose $\rho_m=\rho_{m'}$ with $m\ne m'$. Then $e^{(m-m')\Delta}=1$, so $(m-m')\Delta\in2\pi i\mathbb Z$, and taking imaginary parts gives $(m-m')u\in2\pi\mathbb Z$. But $0<|m-m'|\le d$ and $du<\pi<2\pi$, a contradiction. Finally, for $m=0,\dots,d$,
$$\rho_m^{\,a}=\exp(a(\Log\rho_0+m\Delta))
=\exp(a\Log\rho_0+2\pi im)=\rho_0^{\,a},$$
proving (1.11).

Now set $n_m^\pm=\max(\pm c_m,0)$, and let $\mathcal Z_\pm$ be the multisets from the statement. They are finite, hence satisfy (A2)–(A3). They are distinct because $P\not\equiv0$ implies at least one $c_m\ne0$ (indeed $c_0\ne0$). For any integer $n$ with $\Re(b+an)>1$, all moment series converge absolutely by (0.2), and termwise subtraction gives
$$F_{\mathcal Z_+}(b+an)-F_{\mathcal Z_-}(b+an)
=\sum_{m=0}^d c_m\,\rho_m^{-(b+an)}. \tag{2.13}$$
Using $\rho_m=\rho_0e^{m\Delta}$ and $\Log\rho_m=\Log\rho_0+m\Delta$,
$$\rho_m^{-(b+an)}
=\rho_0^{-(b+an)}e^{-m(b+an)\Delta}
=\rho_0^{-(b+an)}e^{-mb\Delta}e^{-man\Delta}.$$
Now $e^{-man\Delta}=e^{-2\pi imn}=1$, and $e^{-mb\Delta}=z^m$ by (1.4), so
$$F_{\mathcal Z_+}(b+an)-F_{\mathcal Z_-}(b+an)
=\rho_0^{-(b+an)}\sum_{m=0}^d c_m z^m
=\rho_0^{-(b+an)}P(z)=0. \tag{2.14}$$
This is (1.12) and completes the proof of Theorem 2, hence also of $(1)\Rightarrow(2)$ in Theorem 1 (contrapositively). $\square$

### 2.5 Proofs of the corollaries

**Corollary 1.1.** If $|a-1|\le1$, then by (1.2) $\rho(a)\le1$. Every algebraic $z\in\mathbb C^\times$ has degree $[\mathbb Q(z):\mathbb Q]\ge1\ge\rho(a)$, so condition (1.6) holds for every $b$; by Theorem 1 determinacy holds for every $b$. Conversely, if $|a-1|>1$, then $\rho(a)>1$. At $b=0$ we have $z=e^0=1$, which is rational of degree $1<\rho(a)$; hence Theorem 2 applies. At $b=a/2$ we have $z=e^{-(a/2)(2\pi i/a)}=e^{-\pi i}=-1$, again of degree $1<\rho(a)$; Theorem 2 applies. $\square$

**Corollary 1.2.** For real $a>0$, $\alpha=a$ and $\rho(a)=|a|^2/(2a)=a/2$. Part 1 is Corollary 1.1. For $a>2$, $\rho(a)>1$; Theorem 1 gives the stated necessary and sufficient condition. The failure set (1.13) is countable because there are countably many algebraic numbers of degree $<a/2$ (for each fixed degree $d<a/2$ the set of algebraic numbers of degree $d$ is countable, and there are finitely many integers $d<a/2$), and for each $z$ the equation $e^{-2\pi ib/a}=z$ has the countable family of solutions $b=\frac{ai}{2\pi}\Log z-ak$, $k\in\mathbb Z$. At $b=0$, $z=1$ has degree $1<a/2$, and (2.14) gives the singleton counterexample of Corollary 1.4. At $b=a/2$, $z=-1$ has degree $1<a/2$; applying Theorem 2 with $P(X)=1+X$ gives $\mathcal Z_+=\{\rho_0,\rho_1\}$, $\mathcal Z_-=\varnothing$, and taking $r_0=1/(2\cos(\pi/a))$ (allowed by $a>2$) gives real parts equal to $1/2$, hence the symmetric pair of `smy58ipnt/m3`. $\square$

**Corollary 1.3.** Since $\Re(b+a(N_0+1))=1+\alpha>1$, Theorem 1 applies with $N_0$ replaced by $N_0+1$ and the same $a,b$. The parameter $z=e^{-2\pi ib/a}$ and $\rho(a)$ are unchanged. $\square$

**Corollary 1.4.** The singleton pair is the case $P(X)=X-1$ of Theorem 2: $c_0=-1$, $c_1=1$, so $\mathcal Z_+=\{\rho_1\}$ and $\mathcal Z_-=\{\rho_0\}$; equality of moments is (1.12) at $b=0$. The symmetric pair is the case $P(X)=X+1$ at $b=a/2$: $c_0=c_1=1$, so $\mathcal Z_+=\{\rho_0,\rho_1\}$ and $\mathcal Z_-=\varnothing$. When $a>2$ is real, $\Delta=2\pi i/a$ is purely imaginary, so $\Re\Delta=0$, $u=2\pi/a$, $\theta_0=-\pi/a$, $\theta_1=\pi/a$; choosing $r=r_0=1/(2\cos(\pi/a))$ gives $\Re\rho_0=\Re\rho_1=1/2$ and $\rho_{0,1}=\frac12\mp\frac i2\tan(\pi/a)$, with $\rho_1=\bar\rho_0$ and $1-\rho_0=\rho_1$. The constant is admissible since $\cos(\pi/a)>0$ for $a>2$ and $\Re\rho_{0,1}=1/2<1$. $\square$

---

## 3. Relation to archived work, scope, and limitations

### 3.1 Relation to archived results

- Archived `smy3fiw8o/m2` (Part II) supplies the definitions (A1)–(A3), the principal-logarithm moments $F_{\mathcal Z}(w)$, absolute convergence on $\Re w>1$ (Theorem 2.1), and full-half-plane uniqueness (Theorem 4.5). Those are project inputs and are not claimed as new.
- Archived `smy578f5e/m3` Theorem 2 proves cofinite integer-moment determinacy (the case $a=1$, $b=0$, $N_0\ge2$ of the present framework).
- Archived `smy55x32g/m7` Theorem 1.1 proves finite complex-moment interpolation by finite off-line models; those are finite lists, whereas the present theorem classifies infinite affine rays.
- Archived `smy58ipnt/m3` proves determinacy for real $0<a\le2$ and all complex shifts $b$, and sharp failure for every real $a>2$ at $b=a/2$. Its Lemma 2.1 is the real specialization of Lemma 2.2 here; its scope explicitly states that complex steps are not classified and that for $a>2$ not every shift $b$ is classified. The present report resolves both points:
  - the slope parameter is allowed to be an arbitrary complex number with $\Re a>0$;
  - the shift classification is exact for every $b$ via the algebraic-degree criterion (1.6);
  - the boundary $\Re(b+aN_0)=1$ is reduced to the absolutely convergent tail (Corollary 1.3).
- For real slopes and shifts, the new content includes the exact failure criterion for $a>2$ (countable exceptional set of shifts), the elementary singleton counterexamples at $b=0$, and the higher-degree algebraic counterexamples of Theorem 2. At $b=a/2$ and real $a>2$, Theorem 2 reproduces the archived symmetric pair.

### 3.2 Scope and limitations

1. **Abstract reduced-admissible models only.** Nothing here asserts that any constructed model is the zero multiset of $\xi$ or of an Euler product; RH is untouched. Symmetry (A1) is not used in the uniqueness theorem, so the positive results hold a fortiori for the full admissible class of Part II. The general counterexamples of Theorem 2 are reduced-admissible; for real slopes $a>2$ at $b=a/2$ a fully symmetric (hence fully admissible) counterexample is recovered, but for non-real complex steps the constructed finite models are not claimed to satisfy (A1). Thus the exact negative boundary for the *symmetric* subclass at non-real complex slopes is not separately classified here.
2. **Slopes with $\Re a>0$ only.** For $\Re a<0$ the real parts $\Re(b+an)=\Re b+n\Re a$ tend to $-\infty$, so the ray moments eventually fail to converge absolutely. For $\Re a=0$ (purely imaginary nonzero steps) the angle argument of Lemma 2.2 disappears ($u=0$), the power map is non-injective along $\log|\rho|$ orbits, and the generating function can receive infinitely many preimages of one pole; that vertical-step regime is not addressed here. The slope $a=0$ is degenerate ($w_n\equiv b$) and is not treated.
3. **Affine rays only.** Nonlinear or otherwise incomplete exponent sets are not classified. The theorem concerns the exact affine ray $\{b+an:n\ge N_0\}$ with complex $a$, $\Re a>0$.
4. **Exact set-theoretic criterion, not quantitative.** The theorem does not provide a rate at which two models separate when their ray moments nearly agree.
5. **The criterion is algebraic in $b$.** For fixed $a$ outside the closed disk, failure is confined to a countable set of shifts $b$ (those with $z=e^{-2\pi ib/a}$ algebraic of degree $<\rho(a)$); for transcendental $z$ determinacy holds even though the power map $\rho\mapsto\rho^a$ is non-injective. This is a genuine phenomenon of the principal-logarithm power map and is proved in Section 2.3 via the width bound (2.8).
6. **No literature-priority claim.** The tools used—principal complex powers, geometric series, meromorphic continuation, residues, and the degree of the minimal polynomial of an algebraic number—are classical; the archived admissible-set framework is the project input; the complex-slope criterion and its consequences are derived here.

---

## 4. Deterministic verification

The script `verify.py` in this directory uses 80-digit `mpmath` arithmetic (with `sympy` for exact algebraic degrees) to check:

1. the identity $\rho(a)-1=(|a-1|^2-1)/(2\alpha)$ and the disk criterion $\rho(a)\le1\iff|a-1|\le1$ on sample slopes inside, on, and outside the disk;
2. the collision construction (2.5)/(1.10) for many complex slopes outside the disk: the points lie in $S$, satisfy $\rho_1=\rho_0e^\Delta$, $\Log\rho_1-\Log\rho_0=\Delta$, $\rho_0^a=\rho_1^a$, and the singleton models at $b=0$ have identical moments to 60+ digits;
3. the symmetric pair cancellation at $b=a/2$, including the real symmetric pair with real part $1/2$ and residue cancellation;
4. the generating-function identity (2.1) and the residue formula (2.4) for a complex slope inside the disk;
5. the higher-degree algebraic counterexamples of Theorem 2: at $a=5$ with $z$ a root of $1+z+2z^2$ (degree $2<2.5$, a three-point four-copy weighted model against the empty model), at $a=5$ with $z=\sqrt2$ (degree $2<2.5$, mixed-sign multiplicities), at $a=5$ with real shift $b=-5/3$ and $z=e^{2\pi i/3}$ (the unweighted three-point model against the empty model), and at $a=3$ with $z=2$ (degree $1<1.5$), including exact vanishing of $P(z)$ and of the moment differences;
6. the boundary reduction $\Re(b+a(N_0+1))=1+\alpha>1$ and sample algebraic-degree checks.

The saved output is `verify_output.txt` and ends with `ALL CHECKS PASSED`. The numerics corroborate the exact identities; all statements are proved analytically in Sections 2–3.
