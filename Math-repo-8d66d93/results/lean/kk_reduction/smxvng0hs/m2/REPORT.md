# Member m2 — direction d2: exact rational jet certificates for the KK Ricci identities

**Files of this directory**

- `KKRicciCertificates.lean` — self-contained Lean 4 file (only `import Mathlib`).
  Contains the jet algebra, the coordinate Christoffel/Ricci/Ricci-scalar
  computation, the `n = 1` and general-`n` KK metric jets, the residual
  formulas, the named universal `Prop`s, the normal-form seed lemmas, and the
  42 exact integer jet certificates with `#print axioms`.
- `MetricInvLemmas.lean` — self-contained Lean 4 file (only `import Mathlib`):
  generic jet algebra over an arbitrary commutative ring and a symbolic proof
  of the `.c` and `.l` coefficients of the inverse jet matrix
  `metricInv 2 eps G` for `d = 2, N = 3` (`KKFormula.metricInv_c`,
  `KKFormula.metricInv_l`), under `G(0) = diag(1,1,eps)`.
- `cert_output.txt` — verbatim output of the final `lean KKRicciCertificates.lean`.

**Rebuild**

```bash
cd .ultramath/smxvng0hs/m2
LEAN_PATH="$PWD:$LEAN_PATH" lean KKRicciCertificates.lean   # exit 0, ~75 s
LEAN_PATH="$PWD:$LEAN_PATH" lean MetricInvLemmas.lean        # exit 0, ~7 s
```

Both files compile standalone (no local imports).  No `sorry`, `admit`,
`native_decide` or `axiom` declarations occur in either file.

---

## 1. What is formalised

The file mirrors `results/kk_classical.py` sections [1], [2], [2b] and the
exact jet certificates of the companion note `kk-classical-reduction.md`
(Lemma 1.1, Theorem 1.2) in Lean 4.

### 1.1 Jet calculus (`KK.Jet`, section `Jet.lean` in `KKRicciCertificates.lean`)

```lean
@[ext] structure Jet (d : ℕ) where
  c : ℤ
  l : Fin d → ℤ
  q : Fin d → Fin d → ℤ
```

A `Jet d` represents the truncated degree-≤2 Taylor polynomial
`c + ∑ i, l i * x i + ∑ i j, q i j * x i * x j` at the origin.
`Jet.mul` truncates at total degree 2, `Jet.deriv i` differentiates
(`(deriv i a).c = a.l i`, `(deriv i a).l j = a.q i j + a.q j i`), and
`Jet.ofInt` is a constant jet.  All arithmetic is exact integer arithmetic.

The coordinate curvature quantities are defined by

```lean
def Jet.christoffel2 {N : ℕ} (d : ℕ) (G Ginv : Fin N → Fin N → Jet d) :
    Fin N → Fin N → Fin N → Jet d :=
  fun a b c =>
    sumFin N (fun e =>
      Ginv a e *
        (dBase d c (G e b) + dBase d b (G e c) - dBase d e (G b c)))

def Jet.ricci4 {N : ℕ} (d : ℕ) (G Ginv : Fin N → Fin N → Jet d) :
    Fin N → Fin N → Jet d :=
  fun b dd =>
    let Γ₂ := christoffel2 d G Ginv
    sumFin N (fun a =>
      (ofInt 2) * dBase d a (Γ₂ a b dd)
      - (ofInt 2) * dBase d dd (Γ₂ a a b)
      + sumFin N (fun e => Γ₂ a a e * Γ₂ e b dd - Γ₂ a dd e * Γ₂ e b a))

def Jet.ricciScalar4 {N : ℕ} (d : ℕ) (eps : ℤ) (G : Fin N → Fin N → Jet d) : ℤ :=
  let Ginv := metricInv d eps G
  sumFin N (fun b => sumFin N (fun dd => (Ginv b dd).c * (ricci4 d G Ginv b dd).c))
```

Here `christoffel2` computes `2 Γ^A_{BC}` (i.e. `Γ₂ = 2Γ`),
`ricci4` computes `4 R_{BD}` and `ricciScalar4` computes `4 R[G](0)`,
with `Ginv = C0 - C0 (G - C0) C0 + C0 (G - C0) C0 (G - C0) C0` the degree-2
inverse jet, where `C0 = diagInv d eps = diag(1,…,1,eps)` is the value of `G`
at the origin in normal form.  `dBase d i` is the derivative with respect to
base coordinate `i` (`0` for internal indices `i ≥ d`, since the metric jets
are independent of the internal coordinates).

### 1.2 The `n = 1` metric and residual (Lemma 2.1 / note Lemma 1.1)

```lean
def metricN1 (d : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (A : Fin d → Jet d) : Fin (d + 1) → Fin (d + 1) → Jet d
```
implements
`ĝ = g_{μν} dx^μ dx^ν + ε e^{2σ}(dz + A_μ dx^μ)²`
(`Jet.exp2 σ = 1 + 2σ + 2σ²` is the degree-2 truncation of `e^{2σ}`), and

```lean
def residualN1_4 (d : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d)
    (σ : Jet d) (A : Fin d → Jet d) : ℤ :=
  Jet.ricciScalar4 d eps (metricN1 d eps g σ A)
    - (Jet.ricciScalar4 d eps g
        - 8 * box0 d σ - 8 * grad20 d σ - eps * F20 d A)
```

This is exactly four times the residual of Lemma 2.1:
$$4\Big(\hat R - \big(R[g]-2\Box_g\sigma-2(\partial\sigma)_g^2-\tfrac{\epsilon}{4}F_{\mu\nu}F^{\mu\nu}\big)\Big),$$
because `box0 d σ = Σ_a ∂_a∂_a σ`, `grad20 d σ = Σ_a (∂_a σ)^2` and
`F20 d A = Σ_{μν} F_{μν} F_{μν}` with `F_{μν} = ∂_μ A_ν - ∂_ν A_μ`
(evaluated at the origin with `g(0) = 1`).

### 1.3 General `n` (Theorem 2.2 / note Theorem 1.2)

```lean
def metricGen (d n : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (gbar : Fin n → Fin n → Jet d) (A : Fin n → Fin d → Jet d) :
    Fin (d + n) → Fin (d + n) → Jet d
```
implements `ĝ = g_{μν}dx^μdx^ν + γ_{ab}(dy^a + A^a_μ dx^μ)(dy^b + A^b_ν dx^ν)`
with `γ_{ab} = ε e^{2σ} γ̄_{ab}`.  The trace and gauge terms are

```lean
def traceTerm0 (d n : ℕ) (gbar : Fin n → Fin n → Jet d) : ℤ :=
  sumFin d (fun μ => sumFin n (fun a => sumFin n (fun b =>
    (gbar a b).l μ * (gbar b a).l μ)))

def gaugeTerm0 (d n : ℕ) (gbar : Fin n → Fin n → Jet d)
    (A : Fin n → Fin d → Jet d) : ℤ :=
  sumFin n (fun a => sumFin n (fun b =>
    (gbar a b).c * sumFin d (fun μ => sumFin d (fun ν =>
      F0 (A a) μ ν * F0 (A b) μ ν))))

def residualGen_4 (d n : ℕ) (eps : ℤ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (gbar : Fin n → Fin n → Jet d) (A : Fin n → Fin d → Jet d) : ℤ :=
  Jet.ricciScalar4 d eps (metricGen d n eps g σ gbar A)
    - (Jet.ricciScalar4 d eps g
        - 8 * (n : ℤ) * box0 d σ - 4 * (n : ℤ) * ((n : ℤ) + 1) * grad20 d σ
        - traceTerm0 d n gbar - eps * gaugeTerm0 d n gbar A)
```

This is four times the residual of the note's Theorem 1.2:
$$\hat R=R[g]-2n\Box_g\sigma-n(n+1)(\partial\sigma)_g^2
-\tfrac14\mathrm{Tr}\!\big(\bar\gamma^{-1}\partial_\mu\bar\gamma\,\bar\gamma^{-1}\partial^\mu\bar\gamma\big)
-\tfrac{\epsilon}{4}e^{2\sigma}\bar\gamma_{ab}F^a_{\mu\nu}F^{b\mu\nu},$$
evaluated at the origin where `g(0) = 1`, `γ̄(0) = 1` (so `γ̄⁻¹(0) = 1` and
`e^{2σ(0)} = 1`).  The trace term is `Σ_μ Σ_{a,b} ∂_μ γ̄_{ab} ∂_μ γ̄_{ba}` at
`γ̄(0) = 1`.

**Discrepancy note.** The paper's displayed equation (2.4) in
`results/tex/kk-deep-dive-paper.tex` (Theorem 2.2) omits the moduli trace term
`−¼ Tr(γ̄⁻¹∂γ̄ γ̄⁻¹∂γ̄)`.  The companion note (Theorem 1.2) and
`results/kk_classical.py` include it, and it is required when `γ̄` depends on
`x`; our `residualGen_4` includes it (and reduces to the paper's display for
`n = 1`, where `γ̄ = 1` and the trace term vanishes).

### 1.4 Normal forms and named universal statements

```lean
def NormalFormN1 (d : ℕ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (A : Fin d → Jet d) : Prop :=
  (∀ μ ν, (g μ ν).c = if μ = ν then 1 else 0) ∧
  (∀ μ ν k, (g μ ν).l k = 0) ∧
  σ.c = 0 ∧ (∀ μ, (A μ).c = 0)

def NormalFormGen (d n : ℕ) (g : Fin d → Fin d → Jet d) (σ : Jet d)
    (gbar : Fin n → Fin n → Jet d) (A : Fin n → Fin d → Jet d) : Prop :=
  (∀ μ ν, (g μ ν).c = if μ = ν then 1 else 0) ∧
  (∀ μ ν k, (g μ ν).l k = 0) ∧
  σ.c = 0 ∧
  (∀ a b, (gbar a b).c = if a = b then 1 else 0) ∧
  (∀ a μ, (A a μ).c = 0)

def Lemma21JetIdentity : Prop :=
  ∀ (d : ℕ) (eps : ℤ), eps ^ 2 = 1 → ∀ g σ A,
    NormalFormN1 d g σ A → residualN1_4 d eps g σ A = 0

def Theorem22JetIdentity : Prop :=
  ∀ (d n : ℕ) (eps : ℤ), eps ^ 2 = 1 → ∀ g σ gbar A,
    NormalFormGen d n g σ gbar A → residualGen_4 d n eps g σ gbar A = 0
```

**Status of these two `Prop`s.** They are the exact universal jet forms of
Lemma 2.1 and Theorem 2.2 in normal form at the evaluation point.  Their
universal proofs are **not** formalised in this file: doing so would require
either formalising the normal-coordinate/naturality argument of the note in
Lean, or a verified symbolic polynomial-identity checker.  What is proved
instead is the exact rational jet certificate (the same certificate used in
the note and in `kk_classical.py`), namely 42 concrete instances below, plus
the normal-form facts for all seeds.  Note that the residual is a polynomial
of degree ≤ 2 in the jet coefficients (linear in the second derivatives of the
metric, quadratic in the first derivatives), which is why finitely many
generic rational jets give the Schwartz–Zippel certificate used in the note.

### 1.5 Normal-form seed lemmas (proved for all `d`, `seed`)

```lean
theorem KK.normalFormN1_seed (d seed : ℕ) :
    NormalFormN1 d (baseMetricJet d seed) (sigmaJet d (seed + 1))
      (AJet d (seed + 2))

theorem KK.normalFormN2_seed (d seed : ℕ) :
    NormalFormGen d 2 (baseMetricJet d seed) (sigmaJet d (seed + 1))
      (gbar2 d seed) (AGen d 2 (seed + 2))

theorem KK.normalFormN3_seed (d seed : ℕ) :
    NormalFormGen d 3 (baseMetricJet d seed) (sigmaJet d (seed + 1))
      (gbar3 d seed) (AGen d 3 (seed + 2))
```

The seeds are deterministic small-integer pseudo-random jets: `baseMetricJet`
has `g(0) = 1`, `∂g(0) = 0` and symmetric quadratic coefficients;
`sigmaJet` and `AJet` have zero constant term and arbitrary linear/quadratic
coefficients; `gbar2` is the unimodular parametrisation
`γ̄ = [[1+da, bb], [bb, (1+bb²)/(1+da)]]`; `gbar3 = L D Lᵀ` with unit lower
triangular `L` and `D = diag(1+D1, 1+D2, 1/((1+D1)(1+D2)))` (unimodular to
degree 2).

### 1.6 The 42 proved certificate theorems

All are proved by kernel evaluation (`by decide`) of the exact integer
residual, i.e. the statement is `testResidual... = 0`.

- `n = 1` (Lemma 2.1): `KKCert.n1_d{d}_eps{p,m}_s{s}` for
  `d ∈ {2,3,4}`, `eps ∈ {+1,-1}`, `s ∈ {0,1,2}` with seed
  `1234 + 17*d + eps*100 + s` — 18 theorems.
  ```lean
  theorem KKCert.n1_d2_epsp_s0 : testResidualN1 2 1 1234 = 0 := by decide
  -- ... (all 18 listed in the file)
  ```
- `n = 2` (Theorem 2.2 / note Theorem 1.2, including the trace term):
  `KKCert.n2_d{d}_eps{p,m}_s{s}` for `d ∈ {2,4}`, `eps ∈ {+1,-1}`,
  `s ∈ {0,1,2}` with seed `777 + 13*d + eps*50 + s` — 12 theorems.
  ```lean
  theorem KKCert.n2_d2_epsp_s0 : testResidualN2 2 1 777 = 0 := by decide
  ```
- `n = 3`: `KKCert.n3_d{d}_eps{p,m}_s{s}` for `d ∈ {2,3}`,
  `eps ∈ {+1,-1}`, `s ∈ {0,1,2}` with seed `900 + 11*d + eps*40 + s` —
  12 theorems.
  ```lean
  theorem KKCert.n3_d2_epsp_s0 : testResidualN3 2 1 900 = 0 := by decide
  ```

Here `testResidualN1 d eps seed = residualN1_4 d eps (baseMetricJet d seed)
(sigmaJet d (seed+1)) (AJet d (seed+2))`, and similarly `testResidualN2`,
`testResidualN3` use `gbar2`/`gbar3` and `AGen d 2`/`AGen d 3`.

## 2. Axiom transcript

All 42 theorems have axioms contained in `[propext, Quot.sound]`, hence in
`[propext, Classical.choice, Quot.sound]` (indeed no `Classical.choice` is
used; `n = 1` uses only `propext`, `n = 2,3` use `propext` and `Quot.sound`).
Verbatim output of `lean KKRicciCertificates.lean` (also in `cert_output.txt`):

```
'KKCert.n1_d2_epsp_s0' depends on axioms: [propext]
'KKCert.n1_d2_epsp_s1' depends on axioms: [propext]
'KKCert.n1_d2_epsp_s2' depends on axioms: [propext]
'KKCert.n1_d2_epsm_s0' depends on axioms: [propext]
'KKCert.n1_d2_epsm_s1' depends on axioms: [propext]
'KKCert.n1_d2_epsm_s2' depends on axioms: [propext]
'KKCert.n1_d3_epsp_s0' depends on axioms: [propext]
'KKCert.n1_d3_epsp_s1' depends on axioms: [propext]
'KKCert.n1_d3_epsp_s2' depends on axioms: [propext]
'KKCert.n1_d3_epsm_s0' depends on axioms: [propext]
'KKCert.n1_d3_epsm_s1' depends on axioms: [propext]
'KKCert.n1_d3_epsm_s2' depends on axioms: [propext]
'KKCert.n1_d4_epsp_s0' depends on axioms: [propext]
'KKCert.n1_d4_epsp_s1' depends on axioms: [propext]
'KKCert.n1_d4_epsp_s2' depends on axioms: [propext]
'KKCert.n1_d4_epsm_s0' depends on axioms: [propext]
'KKCert.n1_d4_epsm_s1' depends on axioms: [propext]
'KKCert.n1_d4_epsm_s2' depends on axioms: [propext]
'KKCert.n2_d2_epsp_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d2_epsp_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d2_epsp_s2' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d2_epsm_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d2_epsm_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d2_epsm_s2' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d4_epsp_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d4_epsp_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d4_epsp_s2' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d4_epsm_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d4_epsm_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n2_d4_epsm_s2' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d2_epsp_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d2_epsp_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d2_epsp_s2' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d2_epsm_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d2_epsm_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d2_epsm_s2' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d3_epsp_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d3_epsp_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d3_epsp_s2' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d3_epsm_s0' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d3_epsm_s1' depends on axioms: [propext, Quot.sound]
'KKCert.n3_d3_epsm_s2' depends on axioms: [propext, Quot.sound]
```

## 3. Supporting lemma in `MetricInvLemmas.lean`

For an arbitrary commutative ring `R` and `G : Fin 3 → Fin 3 → JetG 2 R`
with `(G i j).c = (diagInv 2 eps i j).c`:

```lean
theorem KKFormula.metricInv_c (eps : ℤ) (G : Fin 3 → Fin 3 → JetG 2 R)
    (hG : ∀ i j, (G i j).c = (JetG.diagInv 2 eps i j).c) :
    ∀ i j, (JetG.metricInv 2 eps G i j).c = (JetG.diagInv 2 eps i j).c

theorem KKFormula.metricInv_l (eps : ℤ) (G : Fin 3 → Fin 3 → JetG 2 R)
    (hG : ∀ i j, (G i j).c = (JetG.diagInv 2 eps i j).c) :
    ∀ (i j : Fin 3) (k : Fin 2),
      (JetG.metricInv 2 eps G i j).l k =
        - JetG.sumFin 3 (fun a => JetG.sumFin 3 (fun b =>
            (JetG.diagInv 2 eps i a).c * (G a b).l k *
              (JetG.diagInv 2 eps b j).c))
```

This is a genuine symbolic (non-certificate) computation: it shows that the
inverse metric jet modulo degree 2 depends only on the first derivatives of
`G` through `−C0 G' C0`.  It is a stepping stone towards a future universal
proof of Lemma 2.1/Theorem 2.2; it is not needed for the certificates.
