# Explicit linear-growth complementarity solutions of the one-dimensional fractional obstacle problem on a half-line for $s\in[1/2,1)$

**Member:** `m4` (swarm `smy53rnyl`, direction `d7`, target P1).  
**Files of this directory:** `report.md` (this file), `sources.md`, `verify.py`, `verify_output.txt`.

---

## 0. Scope and main result

The archived Part III (`results/fractional_pde_findings.tex`, Theorem 5.1 and Open point 4) proves a sharp no-go theorem for **decaying** complementarity solutions of the one-dimensional fractional obstacle problem when $1/2\le s<1$, and explicitly leaves open the **non-decaying growth classes**. The follow-up report `fractional_pde_findings_iii/swarm_smy52eqrp_m3` treats only decaying quartic obstacles and again excludes non-decaying growth classes and non-compact sources.

This note settles a concrete non-decaying edge of that open point. For every $s\in[1/2,1)$ and every prescribed slope $\lambda>0$, we construct an explicit $C^1(\mathbb R)$ function $u$ and an explicit nonnegative compactly supported density $\rho$ on $(0,\infty)$ such that

* $(-\Delta)^s u=\rho$ on $\mathbb R$ (in $\mathcal S'(\mathbb R)$);
* for a compactly supported nonnegative obstacle $\varphi$ lying strictly in $(0,\infty)$,
  $u\ge \varphi$ on $[0,\infty)$, with equality exactly on a compact contact interval;
* $\operatorname{supp}\rho$ is contained in the contact interval and is a single interval where $\rho>0$ in its interior;
* $u(x)/x\to\lambda>0$ as $x\to+\infty$, so $u$ has linear growth and is not decaying.

The homogeneous linear term is the mechanism which compensates the negative sign of the Riesz kernel for $s>1/2$ (and the negative logarithmic growth at $s=1/2$) **on the half-line**. On the whole line that linear term necessarily forces one end to $-\infty$, which is precisely why a halfline geometry is used.

No literature-priority claim is made.

---

## 1. Normalizations and archived inputs

Let $0<s<1$, with Fourier transform
$\widehat f(\xi)=\int_{\mathbb R}e^{-ix\xi}f(x)\,dx$. Then $(-\Delta)^s$ is the Fourier multiplier $|\xi|^{2s}$. We use the following archived facts (Part III, §1 and Lemma 2.1; Lemma 3.1).

### 1.1 Riesz kernel

For $s\ne 1/2$,
$$
G_s(x)=c_s|x|^{2s-1},\qquad
c_s=\frac{\Gamma(\frac{1-2s}{2})}{2^{2s}\sqrt{\pi}\,\Gamma(s)}.
\tag{1.1}
$$
Then $(-\Delta)^sG_s=\delta_0$ in $\mathcal S'(\mathbb R)$. Moreover
$$
c_s<0\quad\text{for }\frac12<s<1,
\qquad
G_{1/2}(x)=-\frac1\pi\log|x|,
\qquad
(-\Delta)^{1/2}G_{1/2}=\delta_0 .
\tag{1.2}
$$
We also recall that affine functions are $s$-harmonic:
$$
(-\Delta)^s(a x+b)=0\quad\text{in }\mathcal S'(\mathbb R)
\qquad(0<s<1).
\tag{1.3}
$$
For $s>1/2$ this follows immediately in Fourier space because $|\xi|^{2s}$ is $C^1$ at $0$ with value and first derivative zero; at $s=1/2$ it follows from the symmetric principal-value definition. In particular adding $ax+b$ does not change $(-\Delta)^s$.

### 1.2 One-dimensional Sonine moments

Put
$$
I_0:=\frac{\pi}{\sin(\pi s)}>0,\qquad D_s:=(1-s)(1-2s).
\tag{1.4}
$$
For every $a>0$ and $|x|<a$ (indeed for $|x|\le a$ by continuity), archived Lemma 3.1 gives
$$
\int_{-a}^{a}|x-y|^{2s-1}(a^2-y^2)^{-s}\,dy=I_0,
\tag{1.5}
$$
$$
\int_{-a}^{a}y^2|x-y|^{2s-1}(a^2-y^2)^{-s}\,dy
 =I_0\bigl(sa^2+D_sx^2\bigr).
\tag{1.6}
$$
This identity is valid for every $0<s<1$, hence in particular for $1/2\le s<1$. Define
$$
J_s(a):=\int_{-a}^{a}(a^2-y^2)^{1-s}\,dy
 =a^{3-2s}B\!\left(\frac12,2-s\right)>0 .
\tag{1.7}
$$
Writing $(a^2-y^2)^{1-s}=(a^2-y^2)(a^2-y^2)^{-s}$ and using (1.5)–(1.6) yields, for $|z|\le a$,
$$
V_{s,a}(z):=\int_{-a}^{a}|z-t|^{2s-1}(a^2-t^2)^{1-s}\,dt
 =I_0\bigl((1-s)a^2-D_sz^2\bigr).
\tag{1.8}
$$
Because $s>1/2$, here $D_s<0$.

### 1.3 The critical-order semicircle Hilbert transform

We shall also need the classical Stieltjes transform of the semicircle law.

**Lemma 1.1.** For $a>0$ and real $z$,
$$
S_a(z):=\operatorname{p.v.}\!\int_{-a}^{a}\frac{\sqrt{a^2-t^2}}{z-t}\,dt
=
\begin{cases}
\pi z, & |z|\le a,\\[1mm]
\pi\bigl(z-\sqrt{z^2-a^2}\bigr), & z>a,\\[1mm]
\pi\bigl(z+\sqrt{z^2-a^2}\bigr), & z<-a.
\end{cases}
\tag{1.9}
$$

*Proof.* Scale $a=1$. With $t=\cos\theta$, $\theta\in[0,\pi]$,
$$
\int_{-1}^{1}\frac{\sqrt{1-t^2}}{z-t}\,dt
=\int_0^\pi\frac{\sin^2\theta}{z-\cos\theta}\,d\theta .
$$
Using $\sin^2\theta=1-\cos^2\theta=(z-\cos\theta)(z+\cos\theta)+(1-z^2)$,
$$
\int_0^\pi\frac{\sin^2\theta}{z-\cos\theta}\,d\theta
=\pi z+(1-z^2)\operatorname{p.v.}\!\int_0^\pi\frac{d\theta}{z-\cos\theta}.
\tag{1.10}
$$
The standard elementary integral
$$
\operatorname{p.v.}\!\int_0^\pi\frac{d\theta}{z-\cos\theta}
=
\begin{cases}
0,&|z|<1,\\
\dfrac{\pi}{\sqrt{z^2-1}},&z>1,\\
-\dfrac{\pi}{\sqrt{z^2-1}},&z<-1
\end{cases}
\tag{1.11}
$$
(for instance by the Weierstrass substitution $w=\tan(\theta/2)$) inserted into (1.10) gives (1.9) for $a=1$; scaling $t=au$ gives general $a$. At $|z|=a$, the integral is an ordinary absolutely convergent improper integral because $\sqrt{a^2-t^2}/(a-t)=(1+t/a)^{1/2}(a-t)^{-1/2}$, and the value follows by continuity. $\square$

---

## 2. The normalized potential profile $p_s$

Fix once and for all $s\in[1/2,1)$ and $a>0$. We define a profile $p_s:\mathbb R\to\mathbb R$ separately in the two cases.

### 2.1 Case $1/2<s<1$

Set
$$
p_s(z):=-\frac{V_{s,a}(z)}{I_0(-D_s)},\qquad z\in\mathbb R,
\tag{2.1}
$$
where $V_{s,a}$ is as in (1.8). Define
$$
q_s:=-\frac{a^2}{2s-1}.
\tag{2.2}
$$

### 2.2 Case $s=1/2$

Set
$$
p_{1/2}(z):=-\frac{2}{\pi}\int_{-a}^{a}\log|z-t|\,\sqrt{a^2-t^2}\,dt,
\tag{2.3}
$$
and
$$
q_{1/2}:=a^2\left(\frac12-\log\frac a2\right).
\tag{2.4}
$$

**Lemma 2.1 (properties of $p_s$).** For every $s\in[1/2,1)$ and $a>0$:

1. $p_s$ is even and belongs to $C^1(\mathbb R)$.
2. For $|z|\le a$,
   $$
   p_s(z)=q_s-z^2,\qquad p_s'(z)=-2z.
   \tag{2.5}
   $$
3. For every $z\in\mathbb R$,
   $$
   |p_s'(z)|\le 2a.
   \tag{2.6}
   $$
4. For $|z|>a$,
   $$
   p_s''(z)>0\quad\text{(in the classical sense on }(a,\infty)\text{ and }(-\infty,-a)\text{)}.
   \tag{2.7}
   $$
5. As $z\to+\infty$,
   $$
   \frac{p_s(z)}{z}\longrightarrow0.
   \tag{2.8}
   $$
6. If $m>a$ (and additionally $m>a+1$ when $s=1/2$), then with
   $$
   C_s(m):=
   \begin{cases}
   \displaystyle
   \frac{J_s(a)(m+a)^{2s-1}}{I_0(-D_s)},& \frac12<s<1,\\[2mm]
   \displaystyle a^2\log(m+a),& s=\frac12,
   \end{cases}
   \tag{2.9}
   $$
   one has
   $$
   p_s(-m)\ge -C_s(m).
   \tag{2.10}
   $$

*Proof.*

**Case $1/2<s<1$.** Evenness is immediate from (1.8). For $|z|\le a$, (1.8) and the definition of $D_s$ give
$$
p_s(z)
=-\frac{I_0((1-s)a^2-D_sz^2)}{I_0(-D_s)}
=-\frac{a^2}{2s-1}-z^2=q_s-z^2,
$$
because $-D_s=(1-s)(2s-1)$. Hence $p_s'(z)=-2z$ for $|z|<a$, and by continuity at $|z|=a$.

For $|z|>a$, differentiation under the integral sign gives
$$
V_{s,a}'(z)
=(2s-1)\int_{-a}^{a}(z-t)^{2s-2}\operatorname{sgn}(z-t)\,
 (a^2-t^2)^{1-s}\,dt ,
\tag{2.11}
$$
which is continuous up to $z=\pm a$. At $z=a+$, using
$(a-t)^{2s-2}(a^2-t^2)^{1-s}
 =(a-t)^{s-1}(a+t)^{1-s}$ and the Archived/classical beta computation,
$$
\int_{-a}^{a}(a-t)^{s-1}(a+t)^{1-s}\,dt
 =2a(1-s)I_0.
\tag{2.12}
$$
Therefore
$$
V_{s,a}'(a+)=(2s-1)\,2a(1-s)I_0=-2aD_sI_0 .
\tag{2.13}
$$
Since $V_{s,a}'(a-)=-2aD_sI_0$ as well, $V_{s,a}\in C^1(\mathbb R)$, so $p_s\in C^1(\mathbb R)$.

For $|z|>a$, the kernel $(z-t)^{2s-3}$ in the second derivative has a fixed sign and
$$
V_{s,a}''(z)
=(2s-1)(2s-2)\int_{-a}^{a}|z-t|^{2s-3}(a^2-t^2)^{1-s}\,dt<0,
\tag{2.14}
$$
because $2s-1>0$ and $2s-2<0$. Hence
$p_s''(z)=-V_{s,a}''(z)/[I_0(-D_s)]>0$.

Moreover $V_{s,a}'(z)\to0$ as $z\to+\infty$, because
$|V_{s,a}'(z)|\le(2s-1)(z-a)^{2s-2}\int_{-a}^{a}(a^2-t^2)^{1-s}dt\to0$
since $2s-2<0$. As $p_s''>0$ on $(a,\infty)$, $p_s'$ increases from
$p_s'(a)=-2a$ to $0$; thus $-2a\le p_s'(z)\le0$ there. By evenness/oddness of $p_s,p_s'$, for $z<-a$ we have $0\le p_s'(z)\le2a$. Together with (2.5), this proves (2.6).

Also $V_{s,a}(z)\le\int_{-a}^a(z+a)^{2s-1}(a^2-t^2)^{1-s}dt=J_s(a)(z+a)^{2s-1}$ for $z>a$, so $p_s(z)=O(z^{2s-1})$, and $p_s(z)/z=O(z^{2s-2})\to0$, proving (2.8).

Finally, at $z=-m<-a$, $|-m-t|=m+t\le m+a$, so
$V_{s,a}(-m)\le J_s(a)(m+a)^{2s-1}$ and therefore
$p_s(-m)\ge-C_s(m)$ with $C_s$ as in (2.9).

**Case $s=1/2$.** Evenness follows from (2.3). Differentiating in the principal-value sense,
$$
p_{1/2}'(z)=-\frac{2}{\pi}\,S_a(z),
\tag{2.15}
$$
where $S_a$ is given by Lemma 1.1. Hence $p_{1/2}'$ is continuous on $\mathbb R$. By (1.9), for $|z|\le a$ we have $p_{1/2}'(z)=-2z$, so $p_{1/2}(z)=p_{1/2}(0)-z^2$. The value $p_{1/2}(0)$ is computed as follows: scaling $t=au$,
$$
\int_{-a}^{a}\log|t|\sqrt{a^2-t^2}\,dt
=a^2\left[\frac{\pi}{2}\log a-\frac{\pi}{2}\left(\log2+\frac12\right)\right]
=\frac{\pi a^2}{2}\left(\log\frac a2-\frac12\right),
\tag{2.16}
$$
where the classical value
$\int_{-1}^1\log|u|\sqrt{1-u^2}\,du=-\frac{\pi}{2}(\log2+\frac12)$
follows by differentiating
$B((\alpha+1)/2,3/2)$ at $\alpha=0$. Thus
$p_{1/2}(0)=a^2(\frac12-\log(a/2))=q_{1/2}$, proving (2.5).

For $z>a$, Lemma 1.1 gives
$p_{1/2}'(z)=-2(z-\sqrt{z^2-a^2})<0$, and
$$
p_{1/2}''(z)=-2\left(1-\frac{z}{\sqrt{z^2-a^2}}\right)>0.
\tag{2.17}
$$
For $z<-a$, evenness gives the corresponding properties. Also
$p_{1/2}'(z)\to0$ as $z\to+\infty$ and $|p_{1/2}'|\le2a$ as in the previous case, proving (2.6). From (2.3),
$|p_{1/2}(z)|=O(\log|z|)$ as $|z|\to\infty$, giving (2.8). Finally, for $m>a+1$ and $t\in[-a,a]$, $m+t>1$ and $\log(m+t)\le\log(m+a)$; hence
$$
-p_{1/2}(-m)
=\frac{2}{\pi}\int_{-a}^{a}\log(m+t)\sqrt{a^2-t^2}\,dt
\le\frac{2}{\pi}\log(m+a)\cdot\frac{\pi a^2}{2}
=a^2\log(m+a),
$$
which is (2.10). $\square$

---

## 3. Construction theorem

Fix $s\in[1/2,1)$, $a>0$, choose $z_v>a$, and fix any $\beta>0$. Define
$$
L_s(m):=2z_vm+C_s(m),\qquad
U_s(m):=m^2+2z_vm-q_s,\qquad
L_s^0:=2az_v+a^2-q_s.
\tag{3.1}
$$
Choose $m>a$ (and $m>a+1$ if $s=1/2$) so large that
$$
L_s(m)>L_s^0,\qquad C_s(m)<m^2-q_s.
\tag{3.2}
$$
Such $m$ exists: $C_s(m)=O((m+a)^{2s-1})=o(m^2)$ for $1/2<s<1$, and $C_{1/2}(m)=O(\log m)=o(m^2)$, while $L_s(m)=2z_vm+o(m)$ exceeds the fixed number $L_s^0$. Then $L_s(m)<U_s(m)$, so choose any
$$
L_s(m)<b<U_s(m).
\tag{3.3}
$$
Put
$$
R:=\sqrt{b+q_s+z_v^2}>0.
\tag{3.4}
$$

Now define, for $x\in\mathbb R$ and with $z:=x-m$,
$$
u(x):=\beta\bigl(p_s(z)+b+2z_vz\bigr),
\tag{3.5}
$$
and
$$
\varphi(x):=\beta\bigl(R^2-(x-m-z_v)^2\bigr)_+ .
\tag{3.6}
$$
The density is $\rho(x)=\rho_{s,a,\beta}(x-m)$, where
$$
\rho_{s,a,\beta}(t):=
\begin{cases}
\displaystyle
\frac{\beta}{(-c_s)I_0(-D_s)}\,(a^2-t^2)^{1-s},& |t|<a,\ \frac12<s<1,\\[2mm]
\displaystyle
2\beta\sqrt{a^2-t^2},& |t|<a,\ s=\frac12,\\[1mm]
0,& |t|\ge a.
\end{cases}
\tag{3.7}
$$
It is nonnegative, continuous, positive on $(-a,a)$, and supported in $[m-a,m+a]\subset(0,\infty)$.

**Theorem 3.1 (explicit linear-growth halfline complementarity solution).**
Under the above choices, let $\Omega=(0,\infty)$. Then:

1. $u\in C^1(\mathbb R)$ and $(-\Delta)^s u=\rho$ in $\mathcal S'(\mathbb R)$ (hence as a nonnegative compactly supported Radon measure).
2. $\operatorname{supp}\rho=[m-a,m+a]$ and
   $$
   \{x>0:u(x)=\varphi(x)\}=[m-a,m+a].
   \tag{3.8}
   $$
3. $u(x)\ge\varphi(x)$ for every $x\ge0$, with strict inequality outside $[m-a,m+a]$.
4. $u$ is strictly increasing on $\mathbb R$, $u(0)>0$, and
   $$
   \frac{u(x)}{x}\longrightarrow 2\beta z_v>0
   \qquad(x\to+\infty).
   \tag{3.9}
   $$
   In particular $u$ has linear growth at $+\infty$ and does not decay.
5. The obstacle $\varphi$ is nonnegative, compactly supported, and satisfies
   $\operatorname{supp}\varphi\subset(0,\infty)$ (equivalently its left endpoint is positive).
6. Consequently $u$ is a non-decaying complementarity solution of the one-sided fractional obstacle problem on $\Omega=(0,\infty)$:
   $$
   u\ge\varphi\quad\text{in }\Omega,\qquad
   \mu:=(-\Delta)^s u\ge0,\qquad
   \operatorname{supp}\mu\subset\{x\in\Omega:u(x)=\varphi(x)\}.
   $$

*Proof.*

**Support location of the obstacle.** By (3.3),
$b<U_s(m)=m^2+2z_vm-q_s$. Hence from (3.4)
$$
R^2=b+q_s+z_v^2<m^2+2z_vm+z_v^2=(m+z_v)^2,
$$
so $m+z_v-R>0$: the obstacle support is contained in $(0,\infty)$. Similarly,
$b>L_s(m)>L_s^0=2az_v+a^2-q_s$ gives
$$
R^2>a^2+2az_v+z_v^2=(z_v+a)^2,
\tag{3.10}
$$
so the entire contact candidate $|z|\le a$ lies inside the obstacle support.

**Matching on $|z|\le a$.** Using (2.5),
$$
p_s(z)+b+2z_vz=q_s-z^2+b+2z_vz.
$$
On the other hand,
$$
R^2-(z-z_v)^2
=b+q_s+z_v^2-(z^2-2z_vz+z_v^2)
=b+q_s-z^2+2z_vz.
$$
Thus $u$ equals $\beta(R^2-(z-z_v)^2)$ for $|z|\le a$. Moreover,
$u$ is strictly increasing (proved below) and $u(0)>0$, so $u(x)>0$ on $[0,\infty)$; in particular the bracket is positive on the contact interval. Hence
$$
u(x)=\varphi(x)\qquad(|x-m|\le a).
\tag{3.11}
$$

**Strict inequality outside the contact interval but inside the obstacle support.** Define
$$
E(z):=p_s(z)+z^2-q_s.
\tag{3.12}
$$
By (2.5), $E(z)=0$ for $|z|\le a$; by continuity, $E(\pm a)=0$. Also
$E'(z)=p_s'(z)+2z$, so $E'(\pm a)=0$. On $(a,\infty)$ and $(-\infty,-a)$,
$$
E''(z)=p_s''(z)>0
$$
by Lemma 2.1. Therefore, by convexity with a double zero at $z=\pm a$,
$$
E(z)>0\qquad(|z|>a).
\tag{3.13}
$$
If $|z|>a$ and $x$ lies in the obstacle support, then
$(R^2-(z-z_v)^2)_+=R^2-(z-z_v)^2$, and
$$
u(x)-\varphi(x)
=\beta\bigl[p_s(z)+b+2z_vz-(b+q_s-z^2+2z_vz)\bigr]
=\beta E(z)>0.
\tag{3.14}
$$

**Positivity and monotonicity.** By (2.6) and $z_v>a$,
$$
u'(x)=\beta\bigl(p_s'(z)+2z_v\bigr)
\ge \beta(2z_v-2a)>0
\qquad(x\in\mathbb R).
\tag{3.15}
$$
Thus $u$ is strictly increasing. At $x=0$ we have $z=-m$, so by (2.10),
$$
u(0)=\beta\bigl(p_s(-m)+b-2z_vm\bigr)
\ge\beta\bigl(b-2z_vm-C_s(m)\bigr)>0,
\tag{3.16}
$$
where the last inequality is $b>L_s(m)$. Hence $u(x)>0$ for every $x\ge0$.

If $x\ge0$ lies outside the obstacle support, then $\varphi(x)=0<u(x)$. Together with (3.11) and (3.14), this proves items 2 and 3 (the exact contact set is $[m-a,m+a]$, because outside it $u>\varphi$ in the support and $u>0=\varphi$ outside the support).

**The fractional equation.** Let $z=x-m$.

For $1/2<s<1$, put
$K=\beta/[(-c_s)I_0(-D_s)]$. From (1.1), (1.8), and the definition of $p_s$,
$$
\int_{\mathbb R}G_s(x-y)\rho(y)\,dy
=c_sK\int_{-a}^{a}|z-t|^{2s-1}(a^2-t^2)^{1-s}\,dt
=c_sK\,V_{s,a}(z)
=\beta p_s(z).
\tag{3.17}
$$
Indeed $c_sK=-\beta/[I_0(-D_s)]$. For $s=1/2$, using
$G_{1/2}(x)=-\pi^{-1}\log|x|$ and (3.7),
$$
\int_{\mathbb R}G_{1/2}(x-y)\rho(y)\,dy
=-\frac{2\beta}{\pi}\int_{-a}^{a}\log|z-t|\sqrt{a^2-t^2}\,dt
=\beta p_{1/2}(z).
\tag{3.18}
$$
Therefore in both cases
$$
u=\beta p_s(x-m)+\beta b+2\beta z_v(x-m)
=G_s*\rho+\text{affine function}.
$$
By (1.2)–(1.3), $(-\Delta)^s u=\rho$ in $\mathcal S'(\mathbb R)$. Its support is $[m-a,m+a]$ by (3.7), and it is positive in the interior. Item 1 follows.

**Growth at infinity.** For $z=x-m\to+\infty$, (2.8) gives $p_s(z)/z\to0$, hence
$$
\frac{u(x)}{x}
=\beta\left(\frac{p_s(x-m)}{x-m}\cdot\frac{x-m}{x}
+\frac{2z_v(x-m)}{x}+\frac b x\right)
\longrightarrow 2\beta z_v>0.
\tag{3.19}
$$
This is (3.9). The remaining assertions follow from the already established properties. $\square$

---

## 4. Comments on the role of the parameters and relation to the archive

1. **Why a halfline.** For $s\ge1/2$ the archived decaying no-go theorem uses the sign of the inverse kernel at infinity. At $s>1/2$, $G_s(x)=c_s|x|^{2s-1}$ is negative for large $|x|$; at $s=1/2$ it is $-\pi^{-1}\log|x|$. A nonzero positive compactly supported source therefore produces a potential tending to $-\infty$ at both ends. The linear $s$-harmonic function $2\beta z_v(x-m)$ dominates this slower negative growth at $+\infty$ (since $2s-1<1$ and $\log x=o(x)$) but necessarily forces $-\infty$ at the other end. On the halfline $(0,\infty)$ only the positive end is constrained, and placing the whole obstacle support and contact interval strictly inside $(0,\infty)$ gives the explicit solution above.
2. **Contact topology.** The contact set is one compact interval $[m-a,m+a]$, the density is strictly positive in its interior and vanishes at the endpoints with exponent $1-s$ (or square-root exponent at $s=1/2$), and the obstacle and solution meet with $C^1$ smooth fit. The curvature parameter $\beta$ and slope $2\beta z_v$ are prescribed freely; $a>0$ is the contact half-width.
3. **No claim of uniqueness.** The construction is explicit and gives at least one solution in the linear-growth class; uniqueness in that class is not claimed.
4. **Relation to archived results.** This does not reprove the archived decaying solution for $0<s<1/2$, the critical no-go theorem for decaying solutions, or the quartic-obstacle theorem. It supplies the non-decaying linear-growth construction explicitly absent from Part III Open point 4 and from the follow-up report `smy52eqrp/m3`.

---

## 5. Deterministic verification

The script `verify.py` uses fixed-precision `mpmath` arithmetic (no randomness) and checks, for $s=1/2,0.6,0.75,0.9$ (and a second value of $a$):

1. positivity of the density normalization and of $\int\rho$;
2. existence of $m$ satisfying (3.2) and a $b$ satisfying (3.3);
3. the identity $p_s(z)=q_s-z^2$ inside $|z|\le a$ by direct high-precision quadrature of (2.1)/(2.3);
4. the derivative bound (2.6) and positivity $p_s''>0$ outside $|z|>a$;
5. the exterior gap $E(z)=p_s(z)+z^2-q_s>0$ on grids in $|z|>a$;
6. the strict inequalities $u(0)>0$, $m+z_v-R>0$, $R>z_v+a$, and $u(x)>\varphi(x)$ on a grid of $x\ge0$ outside the contact interval, with equality inside;
7. the linear-growth ratio $u(x)/x$ approaching $2\beta z_v$ at large $x$.

The saved output ends in `ALL CHECKS PASSED`.
