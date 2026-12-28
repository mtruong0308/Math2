# p-adic interpolation of the prime-restricted KK tower: Volkenborn–Mellin average, first Newton slope, and audit

**Member m6, direction d2, swarm smxvenfuf.**  
Working directory: `.ultramath/smxvenfuf/m6/`.  
Scripts/outputs: `padic_audit.py`, `padic_audit.txt`, `audit_checks.py`, `audit_checks.txt`.

---

## 0. Summary

Fix a prime $\ell$ and write
$$
m_\ell=\begin{cases}\ell-1,&\ell\text{ odd},\\ 2,&\ell=2,\end{cases}
\qquad
d_\ell=\begin{cases}\ell,&\ell\text{ odd},\\ 4,&\ell=2.\end{cases}
$$
Let $B_m$ be the Bernoulli numbers with $B_1=-\tfrac12$.  The object studied here is
$$
H_\ell(s)\;:=\;1+\sum_{m\ge1}\binom{-s}{m}d_\ell^{\,m}B_m
\;=\;\int^{\mathrm{Volk}}_{\mathbb Z_\ell}(1+d_\ell b)^{-s}\,db ,
\tag{0.1}
$$
the Volkenborn integral (limit of finite averages) of the principal-unit KK weight.  For $s=m_\ell t$ write
$$
H_\ell(m_\ell t)=\sum_{n\ge0}a_nt^n,\qquad a_0=1.
\tag{0.2}
$$

**Results proved in this report.**

1. **Theorem A (first Newton slope; solves Question 2 of `results/padic_prime_zeta_note.md`).**
   Put
   $$\sigma_\ell:=\begin{cases}1-\dfrac1{\ell-1}=\dfrac{\ell-2}{\ell-1},&\ell\text{ odd},\\[2mm] 2,&\ell=2.\end{cases}$$
   For every prime $\ell$ and every $n\ge1$,
   $$v_\ell(a_n)\ge \sigma_\ell n.$$
   Equality holds for $n=(\ell-1)\ell^k$ ($k\ge0$, $\ell$ odd) and for $n=2^k$ ($k\ge0$, $\ell=2$).  Hence the Newton polygon of the full series is the single ray $\{(n,\sigma_\ell n): n\ge0\}$ (all points lie on or above it and infinitely many lie on it); the smallest $n$ with $v_\ell(a_n)=\sigma_\ell n$ is $\ell-1$ for odd $\ell$ and $1$ for $\ell=2$.  Apparent further slopes in finite truncations are truncation artifacts.  The Taylor series $H_\ell(m_\ell t)$ has radius of convergence exactly $\ell^{\sigma_\ell}$ in $\mathbb C_\ell$; $H_\ell(s)$ has radius $\ell^{\sigma_\ell}|m_\ell|_\ell$ (i.e. $\ell^{\sigma_\ell}$ for odd $\ell$, $2$ for $\ell=2$).  Moreover $H_\ell(s)\neq0$ on the whole disc $|s|_\ell<\ell^{\sigma_\ell}|m_\ell|_\ell$; all zeros in the disc of convergence lie on the boundary.
2. **Theorem B (Volkenborn vs. Haar correction).**  $H_\ell$ is the Volkenborn integral of $(1+d_\ell b)^{-s}$, not the integral against the translation-invariant Haar measure.  The difference is visible exactly: at $\ell=3,s=1$,
   $$H_3(1)\equiv 4\pmod{27},\qquad
   \text{the naive Haar change-of-variables value }\sum_{n\ge0}\frac{(-3)^nB_n}{n!}\equiv19\pmod{27}.$$
   The note's formula (0.1) and its convergence claim are correct as Volkenborn statements; calling the limit a Haar integral is not, and any evaluation by Haar change of variables is invalid.  We prove a convergence bound stronger than the note's $v_\ell(A_k-H_\ell)\ge k-1$: $v_\ell(A_k^{\mathrm{pr}}(s)-H_\ell(s))\ge k$ for odd $\ell$, and $\ge k-1+v_2(s)$ for $\ell=2$.
3. **Theorem C (negative integers and Kubota–Leopoldt obstruction).**  For every $n\ge1$,
   $$H_\ell(1-n)=d_\ell^{\,n-1}B_{n-1}\!\left(\frac1{d_\ell}\right),
   \qquad
   \sum_{a=0}^{d_\ell-1}d_\ell^{\,n-1}B_{n-1}\!\left(\frac a{d_\ell}\right)=d_\ell B_{n-1}.
   \tag{0.3}$$
   Thus $H_\ell$ is a single term of a $d_\ell$-term distribution relation; summing all residue classes recovers $d_\ell B_{n-1}$, not the Kubota–Leopoldt moments $-(1-\ell^{n-2})B_{n-1}/(n-1)$.  Moreover $H_\ell$ is analytic at $s=1$, whereas the Kubota–Leopoldt p-adic zeta function $\zeta_\ell$ has a simple pole at $s=1$; consequently $H_\ell$ cannot be a scalar multiple of $\zeta_\ell$ (nor of $\zeta_\ell$ times a nonvanishing analytic Euler factor).  The two functions are Mellin transforms of different distributions: the unbounded pushforward of the Volkenborn distribution under $b\mapsto1+d_\ell b$ versus the bounded Mazur–Mellin measure on $\mathbb Z_\ell^\times$.  The additive Volkenborn integral over the full unit group, $V_\ell(s)=\int^{\mathrm{Volk}}_{\mathbb Z_\ell^\times}x^{-s}dx$, does satisfy $V_\ell(-n)=(1-\ell^{n-1})B_n=-n\zeta_\ell(1-n)$ ($n\ge1$), so the Kubota–Leopoldt relation exists for $V_\ell$ but not for the Teichmüller-decomposed principal-unit average $H_\ell$; see Proposition 4.2.

The audit of the individual claims of the dossier note is in §6; the proved/computed/open ledger is in §7.

---

## 1. The p-adic KK object

### 1.1 Archimedean prime-restricted tower

For a circle of radius $R$ the massless scalar KK spectrum is $k^2/R^2$, $k\in\mathbb Z$, with spectral zeta $2R^{2s}\zeta_{\mathbb R}(2s)$.  Restricting to prime $|k|$ gives the prime-restricted tower
$$
Z_P(s)=2R^{2s}P(2s),\qquad
P(s)=\sum_{p\ \mathrm{prime}}p^{-s}\quad(\Re s>1),
\tag{1.1}
$$
whose local KK weight at a prime mode $p$ is $p^{-2s}$.  The dossier note `results/padic_prime_zeta_note.md` studies the $p$-adic interpolation of this local weight at a fixed prime $\ell$: for $p\neq\ell$ and $s\in\mathbb Z_\ell$, $p^{-s}\in\mathbb Z_\ell^\times$, so the direct sum over all primes diverges $\ell$-adically for every $s$.  The convergent regularisation of the average of the weights studied here is the principal-unit Volkenborn average; whether it is the only natural one is discussed in §7.

### 1.2 Definition of the p-adic KK Mellin object

Decompose $\mathbb Z_\ell^\times\simeq\mu_{m_\ell}\times(1+d_\ell\mathbb Z_\ell)$ and write $a=\zeta(1+d_\ell b)$.  At finite level $k$ the principal-unit KK average is
$$
A_k^{\mathrm{pr}}(s):=\frac1N\sum_{b=0}^{N-1}(1+d_\ell b)^{-s},
\qquad
N=\begin{cases}\ell^{k-1},&\ell\text{ odd},\\ 2^{k-2},&\ell=2,\end{cases}
\tag{1.2}
$$
with $k\ge2$ when $\ell=2$.  The $p$-adic KK object of this direction is the pair consisting of the limit
$$
H_\ell(s):=\lim_{k\to\infty}A_k^{\mathrm{pr}}(s)
=\int^{\mathrm{Volk}}_{\mathbb Z_\ell}(1+d_\ell b)^{-s}\,db
=1+\sum_{m\ge1}\binom{-s}{m}d_\ell^{\,m}B_m
\tag{1.3}
$$
and its Newton polygon / Taylor expansion (0.2).  The full unit-group Teichmüller average is
$$
\frac1{\varphi(\ell^k)}\sum_{a\in(\mathbb Z/\ell^k\mathbb Z)^\times}a^{-s}
=\mathbf 1_{m_\ell\mid s}\,A_k^{\mathrm{pr}}(s)
\;\longrightarrow\;\mathbf 1_{m_\ell\mid s}\,H_\ell(s),
\tag{1.4}
$$
where the sum is taken over the canonical Teichmüller lifts.  Thus the $p$-adic KK average sees only the residue class $s\equiv0\pmod{m_\ell}$; on the other residue classes it vanishes identically.

The object (1.3) is the local $p$-adic zeta/Mellin transform of the principal-unit KK weights; its Newton polygon controls the $\ell$-adic variation of the KK mode weights on the residue class $s=r+m_\ell t$ with $r=0$ (the only class surviving the full unit average).  It is not the spectral zeta of the Vladimirov Laplacian on $\mathbb Z_p$ (which is a different complex-analytic object); the two are related only through the common Mellin/Bernoulli formalism.

---

## 2. Volkenborn integral versus Haar measure

### 2.1 Two regularisations

Let $\mu$ be the Haar measure on $(\mathbb Z_\ell,+)$ normalised by $\mu(\mathbb Z_\ell)=1$, so $\mu(a+\ell^k\mathbb Z_\ell)=\ell^{-k}$.  For locally constant $f$ the integral $\int f\,d\mu$ is the finite sum over residues.  The measure is not bounded for the $\ell$-adic sup norm: $|\mu(a+\ell^k\mathbb Z_\ell)|_\ell=|\ell^{-k}|_\ell=\ell^k\to\infty$.  Therefore the Riemann sums $(1/N)\sum_{b=0}^{N-1}f(b)$ need not converge to $\int f\,d\mu$ for non-locally-constant $f$.

The **Volkenborn integral** of a locally analytic $f$ is
$$
\int^{\mathrm{Volk}}_{\mathbb Z_\ell}f(b)\,db
:=\lim_{k\to\infty}\frac1{\ell^k}\sum_{b=0}^{\ell^k-1}f(b)
\tag{2.1}
$$
when the limit exists.  It is linear, satisfies
$$
\int^{\mathrm{Volk}}_{\mathbb Z_\ell}b^m\,db=B_m\qquad(m\ge0),
\tag{2.2}
$$
and is **not translation-invariant**:
$$
\int^{\mathrm{Volk}}_{\mathbb Z_\ell}b\,db=-\frac12,
\qquad
\int^{\mathrm{Volk}}_{\mathbb Z_\ell}(b+1)\,db=+\frac12.
\tag{2.3}
$$
The identity (0.1) is the Volkenborn integral of $(1+d_\ell b)^{-s}$ obtained by expanding in powers of $b$ and using (2.2).  It is not the Haar integral of the same function.

### 2.2 Explicit counterexample to the Haar reading

Take $\ell=3$, $s=1$.  Then
$$
H_3(1)=\int^{\mathrm{Volk}}_{\mathbb Z_3}\frac{db}{1+3b}
=1+\sum_{m\ge1}(-1)^m3^mB_m
\equiv 706\pmod{3^6}
\equiv4\pmod{27}.
\tag{2.4}
$$
The finite Volkenborn averages (1.2) converge to this value:
$$
A_k^{\mathrm{pr}}(1)\equiv 1,\ 391,\ 652,\ 544,\ 220,\ 706\pmod{3^6}
\qquad(k=1,\dots,6).
\tag{2.5}
$$
If instead one treats (2.4) as a Haar integral and applies the change of variables $b\mapsto y=1+3b$, $z=\log y$, $z=3w$, then termwise integration against $B_m$ gives
$$
\sum_{n\ge0}\frac{(-3)^nB_n}{n!}
=\frac{-3}{e^{-3}-1}
\equiv 19\pmod{3^6}
\equiv19\pmod{27},
\tag{2.6}
$$
which differs from (2.4) by $15$ ($v_3=1$).  The discrepancy is a certificate that the Volkenborn integral is not the Haar integral and does not obey Haar change of variables; equivalently, termwise integration of a uniformly convergent series against the unbounded Haar measure is invalid.

### 2.3 Convergence of the finite averages

**Proposition 2.1.**  Let $s\in\mathbb Z_\ell$ and define $A_k^{\mathrm{pr}}(s)$ by (1.2), $H_\ell(s)$ by (1.3).  Then
$$
v_\ell\!\left(A_k^{\mathrm{pr}}(s)-H_\ell(s)\right)\ge
\begin{cases}
k,&\ell\ \text{odd},\ k\ge1,\\
k-1+v_2(s),&\ell=2,\ k\ge2
\end{cases}
\tag{2.7}
$$
(with $v_2(0)=+\infty$).  In particular the note's bound $v_\ell(A_k^{\mathrm{pr}}(s)-H_\ell(s))\ge k-1$ holds, and is sharp at $\ell=2,s$ odd, where equality holds.

*Proof.*  Expand $(1+d_\ell b)^{-s}=\sum_{m\ge0}\binom{-s}{m}d_\ell^mb^m$ and use Faulhaber's formula
$$
\frac1N\sum_{b=0}^{N-1}b^m=B_m+E_m(N),\qquad
E_m(N)=\sum_{j=2}^{m+1}\frac{\binom m{j-1}}{j}B_{m+1-j}N^{j-1}.
\tag{2.8}
$$
For $m\ge1$ and $s\in\mathbb Z_\ell$, $|\binom{-s}{m}|_\ell\le1$.  Von Staudt–Clausen gives $v_\ell(B_m)\ge-1$.  Also $v_\ell(\binom m{j-1}/j)\ge-v_\ell(j)\ge-\log_\ell m$.  For the $j=2$ term this gives $v_\ell(E_m(N))\ge v_\ell(N)-1$ (for $\ell$ odd) or $v_\ell(N)-2$ (for $\ell=2$, since $v_2(2)=1$); for $j\ge3$, $v_\ell(E_m(N))\ge (j-1)v_\ell(N)-1-\log_\ell m$.  Multiplying by $\binom{-s}{m}d_\ell^m$ (whose valuation is at least $m$ for odd $\ell$ and $2m$ for $\ell=2$), the minimum is attained at $m=1$, where $E_1(N)=N/2$; this gives valuation $k$ for odd $\ell$ and $k-1+v_2(s)$ for $\ell=2$.  For $\ell$ odd and $k=1$, the case is immediate from $A_1^{\mathrm{pr}}(s)=1$ and the direct series bound $|H_\ell(s)-1|_\ell\le\max_{m\ge1}|d_\ell^mB_m|_\ell\le\ell^{-1}$; for $k\ge2$ the displayed estimates show that all remaining terms ($m\ge2$, $j\ge3$) have at least the same valuation.  The series converges because $|d_\ell^mB_m|_\ell\le\ell^{1-m}$ (odd) or $2^{1-2m}$ ($\ell=2$). $\square$

**Remark 2.2 (arbitrary representatives).**  Averaging $a^{-s}$ over the integer representatives $1\le a<\ell^k$, $\ell\nmid a$, is not the same as the Teichmüller-decomposed average (1.4) at finite $k$: changing the lift of a residue class changes $a^{-s}$ by a term of valuation $k$, and after division by $\varphi(\ell^k)$ this produces an $O(\ell)$ bias.  For $\ell=5,s=4$ the arbitrary-representative averages equal $6451\bmod5^6$ for $k=3,4,5,6$, while the canonical principal-unit averages are $3761,5886,886,7136\bmod5^6$ and converge to $H_5(4)\equiv7136\bmod5^6$.  Thus the note's caution is correct.

---

## 3. First Newton slope of $H_\ell(m_\ell t)$

### 3.1 Statement

**Theorem 3.1.**  Let $\ell$ be prime and let $H_\ell(m_\ell t)=\sum_{n\ge0}a_nt^n$ with $a_0=1$.  Put $\sigma_\ell=1-\frac1{\ell-1}$ for odd $\ell$ and $\sigma_2=2$.  Then:
1. For every $n\ge1$, $v_\ell(a_n)\ge\sigma_\ell n$.
2. For $n=(\ell-1)\ell^k$ ($k\ge0$, $\ell$ odd) and for $n=2^k$ ($k\ge0$, $\ell=2$), $v_\ell(a_n)=\sigma_\ell n$.
3. The Newton polygon of the full series is the ray $\{(n,\sigma_\ell n):n\ge0\}$; the smallest $n$ with $v_\ell(a_n)=\sigma_\ell n$ is $\ell-1$ for odd $\ell$ and $1$ for $\ell=2$.
4. The Taylor series $H_\ell(m_\ell t)$ has radius of convergence exactly $\ell^{\sigma_\ell}$ in $\mathbb C_\ell$.
5. $H_\ell(m_\ell t)\neq0$ for every $t\in\mathbb C_\ell$ with $|t|_\ell<\ell^{\sigma_\ell}$ (equivalently $H_\ell(s)\neq0$ for $|s|_\ell<\ell^{\sigma_\ell}|m_\ell|_\ell$); all zeros of $H_\ell(m_\ell t)$ in its disc of convergence lie on the boundary $|t|_\ell=\ell^{\sigma_\ell}$.

### 3.2 Proof

For $n\ge1$, the coefficient of $t^n$ in $\binom{-m_\ell t}{m}$ is
$$
[t^n]\binom{-m_\ell t}{m}
=\frac{(-1)^m}{m!}m_\ell^{\,n}e_{m-n}(1,2,\dots,m-1),
\tag{3.1}
$$
where $e_j$ is the elementary symmetric polynomial ($e_0=1$).  This follows from
$\prod_{j=0}^{m-1}(m_\ell t+j)=\sum_{r=0}^m e_{m-r}(1,\dots,m-1)(m_\ell t)^r$ for $r\ge1$.
Hence
$$
a_n=\sum_{m=n}^{\infty}B_md_\ell^{\,m}\frac{(-1)^m}{m!}m_\ell^{\,n}e_{m-n}(1,\dots,m-1).
\tag{3.2}
$$
The series converges in the Tate algebra of the closed unit disc: on $|s|_\ell\le1$ the terms satisfy $|B_md_\ell^m\binom{-s}{m}|_\ell\le\ell^{1-m}$ (odd $\ell$) or $2^{1-2m}$ ($\ell=2$), uniformly.  Hence its sum is rigid-analytic on $|s|_\ell<1$ (and, by the estimate in the proof of Theorem 3.1, on a larger disc), and (3.2) is its Taylor coefficient.

Since $e_{m-n}(1,\dots,m-1)\in\mathbb Z$, its valuation is $\ge0$.  Also $v_\ell(m_\ell)=0$ for odd $\ell$ and $v_2(m_2)=1$, $v_\ell(d_\ell)=1$ for odd $\ell$ and $v_2(d_2)=2$, and $v_\ell(B_m)\ge-1$ by von Staudt–Clausen.

**Odd $\ell$.**  For $T_{m,n}$ denoting the $m$-th term of (3.2),
$$
v_\ell(T_{m,n})\ge v_\ell(B_m)+m-\frac{m-s_\ell(m)}{\ell-1},
\tag{3.3}
$$
where $s_\ell(m)$ is the sum of the base-$\ell$ digits of $m$.  If $\ell-1\nmid m$ or $m=1$, then $v_\ell(B_m)\ge0$ and (3.3) is
$\sigma_\ell m+s_\ell(m)/(\ell-1)\ge\sigma_\ell m\ge\sigma_\ell n$.
If $\ell-1\mid m$, then $m$ is even, $v_\ell(B_m)=-1$, and $s_\ell(m)\equiv m\equiv0\pmod{\ell-1}$ with $m>0$, so $s_\ell(m)\ge\ell-1$; hence (3.3) is
$\ge\sigma_\ell m-1+\frac{s_\ell(m)}{\ell-1}\ge\sigma_\ell m\ge\sigma_\ell n$.
This proves (1).

For $n=(\ell-1)\ell^k$ ($k\ge0$), $s_\ell(n)=\ell-1$ and $\ell-1\mid n$, so the $m=n$ term has
$v_\ell(T_{n,n})=\sigma_\ell n-1+1=\sigma_\ell n$.
For $m=n+r>n$,
$$
v_\ell(T_{m,n})\ge\sigma_\ell m-1+\frac{s_\ell(m)}{\ell-1}
=\sigma_\ell n+\sigma_\ell(r-1)+\left(\sigma_\ell-1+\frac1{\ell-1}\right)+\frac{s_\ell(m)-1}{\ell-1}
\ge\sigma_\ell n,
$$
with equality only possible if $r=1$ and $s_\ell(m)=1$.  For $k\ge1$, $n+1=(\ell-1)\ell^k+1\equiv1\pmod\ell$ and $n+1>1$, so $s_\ell(n+1)\ge2$; for $k=0$, $n=\ell-1$ and $n+1=\ell$ has $s_\ell(\ell)=1$, but $B_\ell=0$ because $\ell$ is odd and $\ge3$.  Thus all $m>n$ terms have strictly larger valuation, and $v_\ell(a_n)=\sigma_\ell n$.  This proves (2).

For $1\le n<\ell-1$, the $m=n$ term has valuation $\ge\sigma_\ell n+\frac{s_\ell(n)}{\ell-1}=\sigma_\ell n+\frac{n}{\ell-1}>\sigma_\ell n$ (as $n<\ell-1$), and for $m>n$ equality in the above bound would require $m=n+1$ with $s_\ell(m)=1$; since $2\le n+1\le\ell-1<\ell$, this is impossible.  Hence $v_\ell(a_n)>\sigma_\ell n$ for $1\le n<\ell-1$, while $v_\ell(a_{\ell-1})=\sigma_\ell(\ell-1)=\ell-2$.  This proves the claim about the smallest equality point; since equality also holds at $n=(\ell-1)\ell^k$ for every $k\ge0$, the lower convex hull of the full point set is the ray of slope $\sigma_\ell$.  This gives (3) for odd $\ell$.

**$\ell=2$.**  Here $m_2=2$, $d_2=4$, $v_2(d_2)=2$, $v_2(m_2)=1$, $v_2(B_m)\ge-1$, and $v_2(m!)=m-s_2(m)$.  Thus
$$
v_2(T_{m,n})\ge -1+2m-(m-s_2(m))+n=m+n+s_2(m)-1.
\tag{3.4}
$$
For $m=n$ this is $2n+s_2(n)-1\ge2n=\sigma_2n$; for $m>n$ it is $\ge (n+1)+n+1-1=2n+1>2n$.  This proves (1).  For $n=2^k$, $s_2(n)=1$, so $v_2(T_{n,n})=2n$ and all $m>n$ terms are strictly larger; hence $v_2(a_n)=2n=\sigma_2n$.  This proves (2), and the smallest equality point is $n=1$ (since $v_2(a_1)=2$); equality at all $n=2^k$ gives the ray of slope $2$, proving (3) for $\ell=2$.

**Radius of convergence.**  From (1), $|a_n|_\ell\le\ell^{-\sigma_\ell n}$, so the Taylor series converges on $|t|_\ell<\ell^{\sigma_\ell}$.  From (2), along $n=(\ell-1)\ell^k$ or $2^k$, $|a_n|_\ell^{1/n}=\ell^{-\sigma_\ell}$, so the radius is at most $\ell^{\sigma_\ell}$.  Hence the radius is exactly $\ell^{\sigma_\ell}$.  This proves (4).  (For $H_\ell(s)$ itself, $s=m_\ell t$, the radius is $\ell^{\sigma_\ell}|m_\ell|_\ell$, which equals $\ell^{\sigma_\ell}$ for odd $\ell$ and $2$ for $\ell=2$.)

**Zero-freeness in the disc of convergence.**  From (1), $|a_n|_\ell\le\ell^{-\sigma_\ell n}$.  If $|t|_\ell<\ell^{\sigma_\ell}$, write $|t|_\ell=\ell^{\sigma_\ell-\varepsilon}$ with $\varepsilon>0$; then for every $n\ge1$,
$$
|a_nt^n|_\ell\le \ell^{-\sigma_\ell n}\ell^{(\sigma_\ell-\varepsilon)n}=\ell^{-\varepsilon n}\le\ell^{-\varepsilon}<1.
$$
Since $a_0=1$ and the sum of terms of absolute value $\le\ell^{-\varepsilon}<1$ has absolute value $\le\ell^{-\varepsilon}<1$, the ultrametric inequality gives $|H_\ell(m_\ell t)|_\ell=1$.  Hence $H_\ell(m_\ell t)\neq0$ on $|t|_\ell<\ell^{\sigma_\ell}$, i.e. $H_\ell(s)\neq0$ on $|s|_\ell<\ell^{\sigma_\ell}|m_\ell|_\ell$.  (In particular $H_\ell\neq0$ on $\mathbb Z_\ell$; the same conclusion follows directly from $|H_\ell(s)-1|_\ell<1$.)  This proves (5). $\square$

**Corollary 3.2.**  $H_\ell$ is rigid-analytic on the disc $|s|_\ell<\ell^{\sigma_\ell}|m_\ell|_\ell$, which strictly contains $\mathbb Z_\ell$; the note's "analytic (Amice) on $\mathbb Z_\ell$" is correct but not sharp.

---

## 4. Negative integers and the Kubota–Leopoldt obstruction

### 4.1 Exact interpolation at negative integers

For $k\ge0$,
$$
H_\ell(-k)=\int^{\mathrm{Volk}}_{\mathbb Z_\ell}(1+d_\ell b)^k\,db
=\sum_{j=0}^k\binom kj d_\ell^jB_j
=d_\ell^{\,k}B_k\!\left(\frac1{d_\ell}\right),
\tag{4.1}
$$
using the Bernoulli-polynomial identity $B_k(x)=\sum_{j=0}^k\binom kjB_jx^{k-j}$.  Equivalently, for $n\ge1$,
$$
H_\ell(1-n)=d_\ell^{\,n-1}B_{n-1}\!\left(\frac1{d_\ell}\right).
\tag{4.2}
$$
The multiplication theorem for Bernoulli polynomials gives
$$
\sum_{a=0}^{d_\ell-1}B_k\!\left(\frac a{d_\ell}\right)=d_\ell^{\,1-k}B_k
\quad\Longrightarrow\quad
\sum_{a=0}^{d_\ell-1}d_\ell^{\,k}B_k\!\left(\frac a{d_\ell}\right)=d_\ell B_k.
\tag{4.3}
$$
Thus $H_\ell(-k)$ is one term ($a=1$) of a $d_\ell$-term distribution relation; summing over all $a\bmod d_\ell$ recovers $d_\ell B_k$.

### 4.2 Comparison with Kubota–Leopoldt

The Kubota–Leopoldt $p$-adic zeta function (for $\ell$ odd; analogous at $2$) is characterised by
$$
\zeta_\ell(1-n)=-(1-\ell^{n-1})\frac{B_n}{n}\qquad(n\ge1),
\tag{4.4}
$$
and has a simple pole at $s=1$.  Comparing (4.2) with (4.4) at the same negative integers:
$H_\ell(-k)$ involves $B_k(1/d_\ell)$, whereas $\zeta_\ell(-k)$ involves $B_{k+1}/(k+1)$ and an Euler factor $1-\ell^k$.  They are not proportional; (4.3) shows exactly what is missing to pass from $H_\ell$ to Bernoulli numbers.

More conceptually, $H_\ell$ is the Mellin transform of the pushforward of the Volkenborn distribution on $\mathbb Z_\ell$ under $b\mapsto1+d_\ell b$ (supported on $1+d_\ell\mathbb Z_\ell$).  The Volkenborn distribution is unbounded: the mass of a ball of radius $\ell^{-k}$ is $\ell^{-k}$ with $|\ell^{-k}|_\ell=\ell^k\to\infty$, and the pushforward inherits this unboundedness.  The Kubota–Leopoldt zeta function is the Mellin transform of the bounded Mazur–Mellin measure on $\mathbb Z_\ell^\times$.  Different distributions, different analytic domains and regularizations.  In particular:

**Proposition 4.1 (non-identification).**  There is no function $c(s)$ analytic and nonvanishing on a neighbourhood of $s=1$ such that $H_\ell(s)=c(s)\zeta_\ell(s)$ on a common domain.  Indeed, the left side is analytic at $s=1$ (Theorem 3.1(4): $|1|_\ell=1<\ell^{\sigma_\ell}|m_\ell|_\ell$), while the right side has a simple pole at $s=1$ unless $c$ has a zero there, which contradicts nonvanishing. $\square$

**Proposition 4.2 (full-unit Volkenborn Mellin transform).**  Let
$$
V_\ell(s):=\int^{\mathrm{Volk}}_{\mathbb Z_\ell^\times}x^{-s}\,dx
=\int^{\mathrm{Volk}}_{\mathbb Z_\ell}x^{-s}\,dx-\int^{\mathrm{Volk}}_{\ell\mathbb Z_\ell}x^{-s}\,dx .
$$
Then for every $n\ge0$,
$$
V_\ell(-n)=\int^{\mathrm{Volk}}_{\mathbb Z_\ell^\times}x^n\,dx
=B_n-\ell^{n-1}B_n=(1-\ell^{n-1})B_n,
\tag{4.5}
$$
with the convention at $n=0$ that $1-\ell^{-1}$ is the residue.  For $n\ge1$, (4.5) equals $-n\,\zeta_\ell(1-n)$ by (4.4); equivalently, the values of $V_\ell$ at $s=0,-1,-2,\dots$ are those of the $p$-adic analytic function $s\,\zeta_\ell(1+s)$ (which is regular at $s=0$ with value the residue $1-\ell^{-1}$).  Thus, at the level of all non-positive integer moments (hence on the component they interpolate), the full-unit Volkenborn Mellin transform is the Kubota–Leopoldt zeta function up to the elementary factor $s$ and shift $s\mapsto1+s$.

In contrast, $H_\ell$ is the pushforward of the Volkenborn distribution on $\mathbb Z_\ell$ under $b\mapsto1+d_\ell b$, i.e. the integral in the $b$-coordinate, not the additive Volkenborn integral over the ball $1+d_\ell\mathbb Z_\ell$ in the $x$-coordinate.  The Volkenborn distribution is not translation-invariant and not invariant under multiplication by units (Remark 2.2); consequently the Teichmüller-decomposed finite group average (1.4), which tends to $\mathbf 1_{m_\ell\mid s}H_\ell(s)$, is **not** the same regularization as the standard unit integral $V_\ell(s)$.  For example, at $\ell=5$, $k=4$:
$$
V_5(-4)=(1-5^3)B_4=\frac{62}{15},
\qquad
\frac{m_5}{d_5}H_5(-4)=\frac45\cdot\Bigl(-\frac{29}{6}\Bigr)=-\frac{58}{15},
$$
and the difference $8$ is a $5$-adic unit.  Thus $H_\ell$ is a *partial, coordinate-dependent* Mellin transform of the unit group: its negative-integer moments are the Bernoulli-polynomial values (4.2), whereas the additive unit Volkenborn integral $V_\ell$ has the Bernoulli moments (4.5) tied to Kubota–Leopoldt.  Extending the distribution identity (4.3) to a functional identity between $p$-adic analytic functions would require summing over all residue classes in a fixed regularization and is not established here; see §7.

---

## 5. Certified numerical checks

All computations are exact in $\mathbb Q$ and reduced modulo $\ell^M$; truncation errors are bounded by $|d_\ell^mB_m|_\ell\le\ell^{1-m}$ (odd $\ell$) or $2^{1-2m}$ ($\ell=2$) and were checked by increasing the truncation bound.  The scripts are `padic_audit.py` (output `padic_audit.txt`) and `audit_checks.py` (output `audit_checks.txt`).

### 5.1 Taylor coefficients

For $H_\ell(m_\ell t)=\sum a_nt^n$:

| $\ell$ | $\sigma_\ell$ | $v_\ell(a_n)$, $n=0,\dots,24$ | equality $v_\ell(a_n)=\sigma_\ell n$ |
|---|---|---|---|
| 2 | 2 | 0,2,4,8,8,12,13,17,16,20,21,25,25,29,30,34,32,36,37,41,41,45,46,50,49 | 1,2,4,8,16 |
| 3 | 1/2 | 0,2,1,3,2,4,3,5,5,7,5,7,6,8,8,10,9,11,9,11,11,13,12,14,13 | 2,4,6,10,12,18 |
| 5 | 3/4 | 0,1,2,3,3,6,5,6,6,10,9,9,9,12,12,13,12,15,15,16,15,18,18,19,19 | 4,8,12,16,20 |
| 7 | 5/6 | 0,1,2,4,4,5,5,8,7,9,9,10,10,14,13,14,14,15,15,18,18,20,19,20,20 | 6,12,18,24 |
| 11 | 9/10 | 0,1,2,4,4,6,6,8,8,9,9,12,11,13,13,15,15,17,17,18,18,22,21,22,22 | 10,20 |
| 13 | 11/12 | 0,1,2,4,4,6,6,8,8,10,10,11,11,14,13,15,15,17,17,19,19,21,21,22,22 | 12,24 |

In every case $v_\ell(a_n)\ge\sigma_\ell n$; equality occurs at $\ell-1$ for odd $\ell$ (and its multiples up to the table cutoff), and at powers of $2$ for $\ell=2$.  This confirms Theorem 3.1.  The finite-truncation hull endpoint is the largest equality point in the displayed range; it moves to $(\ell-1)\ell^k$ (or $(2^k,2^{k+1})$) as the cutoff grows, so finite-truncation "second slopes" have no limit.  For instance, `audit_checks.py` §F gives: $N=64$ at $\ell=2$ hull $(0,0)$--$(64,128)$; $N=60$ at $\ell=5$ hull $(0,0)$--$(60,45)$; $N=60$ at $\ell=7$ hull $(0,0)$--$(60,50)$; $N=60$ at $\ell=3$ hull $(0,0)$--$(54,27)$--$(60,31)$, but the guaranteed next equality point $(162,81)$ at $\ell=3$ removes the second segment for $N\ge162$ and the first segment then ends at $(162,81)$.

### 5.2 Mahler expansion

For completeness we record the Mahler expansion
$$
H_\ell(s)=\sum_{n\ge0}c_n\binom{s}{n},\qquad
c_0=1,\qquad
c_n=\sum_{m\ge n}(-1)^md_\ell^mB_m\binom{m-1}{n-1}\quad(n\ge1),
\tag{5.1}
$$
obtained from $\binom{-s}{m}=(-1)^m\binom{s+m-1}{m}$ and Vandermonde's identity.  The valuations $v_\ell(c_n)$ (exact, $n\le12$) are:

| $\ell$ | $v_\ell(c_n)$, $n=0,\dots,12$ |
|---|---|
| 2 | 0,1,3,7,7,11,11,15,15,19,19,23,23 |
| 3 | 0,1,1,4,3,5,5,7,7,11,9,11,11 |
| 5 | 0,1,2,3,3,7,6,7,7,11,11,11,11 |

Their linear growth confirms that $H_\ell$ is much more than continuous/Amice on $\mathbb Z_\ell$; it is rigid-analytic on the larger disc of Theorem 3.1(4).

### 5.3 Values and convergence

- $H_3(2)\equiv481\pmod{3^6}$ and $H_5(4)\equiv7136\pmod{5^6}$ (confirming the note).
- $H_3(1)\equiv706\pmod{3^6}$ (the Volkenborn value), while the naive Haar change-of-variables value is $19\pmod{3^6}$.
- Error valuations $v_\ell(A_k^{\mathrm{pr}}(s)-H_\ell(s))$:
  - $\ell=3,s=2$: $k=2,\dots,9$ gives $2,3,4,5,6,7,8,9$ (i.e. $v=k$).
  - $\ell=5,s=4$: $k=2,\dots,7$ gives $2,3,4,5,6,7$ (i.e. $v=k$).
  - $\ell=2,s=1$: $k=2,\dots,9$ gives $1,2,3,4,5,6,7,8$ (i.e. $v=k-1$).
  - $\ell=2,s=2$: $k=2,\dots,9$ gives $2,3,4,5,6,7,8,9$ (i.e. $v=k$).
  These match Proposition 2.1.
- Arbitrary representatives at $\ell=5,s=4$: $6451\bmod5^6$ for $k=3,4,5,6$; canonical principal-unit averages $3761,5886,886,7136\bmod5^6$; limit $H_5(4)\equiv7136\bmod5^6$.
- Negative integers: (4.1) verified exactly modulo $\ell^8$ for $\ell=2,3,5$ and $k=0,\dots,4$; the distribution sum (4.3) verified modulo $\ell^8$ for $\ell=3,5$, $k=1,\dots,4$.

---

## 6. Audit ledger of `results/padic_prime_zeta_note.md`

| Claim in the note | Verdict | Comment |
|---|---|---|
| For $p\ne\ell$, $p^{-s}\in\mathbb Z_\ell^\times$; $\sum_pp^{-s}$ diverges $\ell$-adically | **Correct** | Terms are units; no convergence. |
| No bounded analytic weight $f$ cures this | **Correct, argument needs repair** | Boundedness alone does not prevent $f(p)\to0$; the proof uses analyticity plus Dirichlet's theorem (primes in every unit class mod $\ell^k$) and density of $\mathbb Z_\ell^\times$. |
| Estermann natural boundary; $P(-n)$ does not exist | **Correct** | Standard for the complex prime zeta function; no Kubota–Leopoldt interpolation of $P$ directly. |
| Möbius series not $\ell$-adically summable | **Correct** | $|\mu(k)/k|_\ell=\ell^{v_\ell(k)}\not\to0$. |
| Teichmüller decomposition, $q_p=v_\ell(\log_\ell\langle p\rangle)=v_\ell(p^{\ell-1}-1)$ (odd) / $v_2(p^2-1)$ ($\ell=2$) | **Correct** | Verified; $c_p=-m_\ell L_p$, $v_\ell(c_p)=v_\ell(L_p)$ (odd) and $v_2(c_p)=1+v_2(L_p)=v_2(p^2-1)$. |
| Local Taylor valuations $nq_p-v_\ell(n!)$ and slope bound | **Correct** | Legendre's formula; $q_{\min}=1$ (odd), $3$ ($\ell=2$) by Dirichlet. |
| $P_X$ Newton polygons do not converge; bulk slope stable | **Correct** | $a_0$ and the $q_p=1$ partial sums fluctuate; the uniform bound $v_\ell(a_n)\ge n\sigma_\ell$ holds for each $X$. |
| Principal-unit averages $A_k^{\mathrm{pr}}(s)\to H_\ell(s)$, $v_\ell(A_k-H_\ell)\ge k-1$ | **Correct, sharpened** | Proposition 2.1 gives $v\ge k$ for odd $\ell$ and $v\ge k-1+v_2(s)$ for $\ell=2$; equality occurs. |
| "Haar/Mellin average" and "Haar integral" of $(1+d_\ell b)^{-s}$ | **Incorrect terminology** | The limit is the Volkenborn integral, not the Haar integral; the Haar measure is unbounded and the Volkenborn integral is not translation-invariant. Explicit counterexample: $H_3(1)\equiv4\pmod{27}$ versus the naive Haar value $19\pmod{27}$. |
| Full unit-group average $=\mathbf 1_{m_\ell\mid s}H_\ell(s)$ | **Correct with canonical Teichmüller lifts** | Arbitrary integer representatives give an $O(\ell)$ bias (e.g. $6451$ vs $7136\bmod5^6$ for $\ell=5,s=4$). |
| $H_\ell$ is analytic (Amice) on $\mathbb Z_\ell$ | **Correct, not sharp** | $H_\ell$ is rigid-analytic on $|s|_\ell<\ell^{\sigma_\ell}|m_\ell|_\ell$, strictly larger than $\mathbb Z_\ell$; $H_\ell\neq0$ on this whole disc. |
| Newton polygon table; first slope $=\sigma_\ell$ | **Correct; first slope now proved, higher finite slopes are artifacts** | Theorem 3.1 proves $v_\ell(a_n)\ge\sigma_\ell n$ and equality at $n=(\ell-1)\ell^k$ (odd) / $2^k$ ($\ell=2$); the full Newton polygon is the ray of slope $\sigma_\ell$ (smallest equality point $\ell-1$, resp. $1$), so the finite-truncation second slopes do not persist as the cutoff grows. |
| $H_3(2)\equiv481$, $H_5(4)\equiv7136\bmod\ell^6$ | **Correct** | Reproduced exactly. |
| Renormalisation proposals and open questions 1,3,4,5 | **1,3,4 open; 5 partially answered** | Question 2 is solved by Theorem 3.1. For Question 5, the full-unit Volkenborn integral $V_\ell$ has the exact Kubota–Leopoldt moments (Proposition 4.2), while $H_\ell$ is a different (coordinate-dependent) regularization; see §7. |

---

## 7. Proved / computed / open ledger

### Proved

- **Theorem A / 3.1:** first Newton slope $\sigma_\ell$; equality subsequence; exact smallest equality point; full Newton polygon is the ray of slope $\sigma_\ell$; exact radius of convergence; zero-freeness in the whole disc of convergence.
- **Theorem B / §2:** $H_\ell$ is the Volkenborn integral; Haar integral identification fails; explicit discrepancy at $\ell=3,s=1$; convergence bound Proposition 2.1.
- **Theorem C / §4:** exact negative-integer interpolation $H_\ell(1-n)=d_\ell^{n-1}B_{n-1}(1/d_\ell)$; distribution identity (4.3); the full-unit Volkenborn moment identity $V_\ell(-n)=(1-\ell^{n-1})B_n=-n\zeta_\ell(1-n)$ (Proposition 4.2); non-identification of $H_\ell$ with Kubota–Leopoldt by pole/domain and by measure/regularization comparison; explicit discrepancy $V_5(-4)=62/15$ vs $(m_5/d_5)H_5(-4)=-58/15$.
- **Audit:** corrected the "Haar" language and the bounded-weight argument; verified all numerical tables of the note; confirmed the arbitrary-representative bias example.

### Computed (exact p-adic arithmetic)

- Taylor coefficients and valuations for $\ell=2,3,5,7,11,13$, $n\le24$, with truncation bounds checked (e.g. $m_{\max}=80$ for $\ell\le7$; the general tail bound handles the rest).
- Volkenborn values $H_\ell(s)$ at selected integers; convergence errors up to $k=9$; Teichmüller vs. arbitrary-representative averages; negative-integer identities modulo $\ell^8$.

### Open

1. **Canonical renormalised p-adic prime zeta $P_\ell$.**  No canonical construction is known; the Volkenborn average sees only the principal-unit residue class $s\equiv0\pmod{m_\ell}$ and vanishes on the other classes.  The finite part at $s=1$, discrepancy/prime-race measures, and finite-sieve limits remain open.
2. **p-adic prime race.**  Convergence in $\mathbb Q_\ell$ of $\frac1{\pi(X)}\sum_{p\le X}p^{-s}$ as $X\to\infty$ would require $p$-adic equidistribution of primes in residue classes mod $\ell^k$ beyond archimedean PNT in APs; open.
3. **Zeros of $H_\ell$ and finite-truncation slopes.**  Theorem 3.1 determines the full Newton polygon (the ray of slope $\sigma_\ell$) and proves zero-freeness in the whole disc of convergence; all zeros lie on the boundary $|t|_\ell=\ell^{\sigma_\ell}$, but their distribution on that boundary is not analysed.  The "subsequent slopes" in the note's finite tables (e.g. $1.5$ at $\ell=5$, $1.0$ at $\ell=7$ for $N=10$) are truncation artifacts: at $\ell=3$ the point $(18,9)$ lies on the ray, at $\ell=5$ the point $(20,15)$ lies on the ray, etc.; no intrinsic second slope is proved or expected.
4. **Exact $p$-adic $L$-function relation for $H_\ell$.**  The all-moment relation for the full-unit Volkenborn integral $V_\ell$ is proved (Proposition 4.2), and the negative-integer distribution identity (4.3) for the translates of $H_\ell$ is proved.  An analytic identity between $H_\ell$ itself and Kubota–Leopoldt $\zeta_\ell$ (or its Iwasawa power series) is obstructed by the different distributions/regularizations; a precise relation via summing all $d_\ell$ residue classes in a fixed regularization remains to be formulated and proved.
5. **Primon gas / Hagedorn p-adic interpolation.**  The finite-product Newton polygons in $z$ and the $p$-adic analogue of the Hagedorn singularity at $\beta=1$ are not treated here.
6. **Relation to spectral zeta of p-adic spaces.**  $H_\ell$ is a Mellin transform of a Volkenborn distribution on principal units; its relation to spectral zeta functions of Vladimirov Laplacians on $\mathbb Z_p$ (a different, complex-analytic object) is not established.

---

## 8. Files and reproducibility

Run from this directory:
```
python3 padic_audit.py > padic_audit.txt
python3 audit_checks.py  > audit_checks.txt
```
- `padic_audit.py`: exact rational/p-adic arithmetic; Bernoulli numbers; coefficients $a_n$; Volkenborn averages; negative-integer checks.
- `audit_checks.py`: H values, convergence errors, arbitrary-representative bias, equality points and finite-truncation hulls, distribution sums, full-unit Volkenborn moment checks, Mahler coefficient valuations.
- The dossier's own `results/padic_prime_checks.py` was also re-run and reproduces `results/padic_prime_checks.txt` exactly (diff empty).

*All statements above are over $\mathbb Q$ or $\mathbb Q_\ell$ with the normalised valuation $v_\ell(\ell)=1$; Bernoulli numbers use $B_1=-\tfrac12$.*
