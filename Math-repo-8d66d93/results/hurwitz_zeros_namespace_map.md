# Namespace map for the Hurwitz zero-count formalisation

Every file is a standalone `import Mathlib` file, so names are not shared between them; the same
mathematical object appears under several names. This is the record, extracted by tracking the
namespace stack in each file rather than by reading prose.

## Where the window lives

| file | name | definition |
| --- | --- | --- |
| `hurwitz_zeros_conj_pairing.lean` | `HurwitzZerosAudit.W` | `{s \| s.re ∈ Icc (-25/2) (5/2) ∧ s.im ∈ Icc (-79/2) (79/2)}` |
| `hurwitz_zeros_trivial_zeros.lean` | `ZetaTrivialZeros.W` | identical |
| `hurwitz_zeros_zeta_decomposition.lean` | `HurwitzDecomp.W` | identical |
| `hurwitz_zeros_stability.lean` | `HurwitzZerosAudit.W` | identical |

All four are **definitionally equal** — `example : ZetaTrivialZeros.W = HurwitzZerosAudit.W := rfl`
elaborates — but they are distinct constants, so `rw` will not match one against the other without a
transport. This is the single cause of the glue failures below.

Critically, **`HurwitzConcrete` has no `W` of its own.** It does `open HurwitzZerosAudit`, so a bare
`W` inside `namespace HurwitzConcrete` denotes `HurwitzZerosAudit.W` — but only if no later `open` in
the same file brings another `W` into scope first. Writing the qualified name everywhere removes the
question.

## Where the counting functions live

| name | file | statement |
| --- | --- | --- |
| `HurwitzConcrete.ZetaA` | conj_pairing | `fun s => hurwitzZeta (a : UnitAddCircle) s` |
| `HurwitzConcrete.Z` | conj_pairing | `∑ᶠ z, (divisor (ZetaA a) W z).toNat` — the zero count at parameter `a` |
| `HurwitzConcrete.Zreal` | conj_pairing | `∑ᶠ z, (if z.im = 0 then (divisor riemannZeta W z).toNat else 0)` |
| `HurwitzConcrete.N` | conj_pairing | `∑ᶠ z, (if 0 < z.im ∧ z.im ≤ T then (divisor riemannZeta W z).toNat else 0)` |
| `HurwitzConcrete.trivialZeros` | conj_pairing | `{-2, -4, -6, -8, -10, -12}` |
| `HurwitzDecomp.Zf` | decomposition | the same count for a general meromorphic `f` |

`Zreal` and `N` are the two halves of the conjugation pairing:
`Z_one_eq_Zreal_add_two_mul_N : Z 1 = Zreal + 2 * N (79/2)`.

## Which `divisor` lemma takes which `W`

There are **two** `meromorphicOn_riemannZeta_W`:

| name | file | about |
| --- | --- | --- |
| `ZetaTrivialZeros.meromorphicOn_riemannZeta_W` | trivial_zeros | `ZetaTrivialZeros.W` |
| `HurwitzDecomp.meromorphicOn_riemannZeta_W` | decomposition | `HurwitzDecomp.W` |
| `HurwitzConcrete.meromorphicOn_riemannZeta` | conj_pairing | `HurwitzZerosAudit.W` — **use this one** for the glue |

and two `meromorphicOn_riemannZeta`/`meromorphicAt_riemannZeta` sets with the same problem.

## The key lemmas, by namespace

| name | file | content |
| --- | --- | --- |
| `HurwitzConcrete.Z_one_eq_Zreal_add_two_mul_N` | conj_pairing | the pairing |
| `HurwitzConcrete.Zreal_eq_six_of` | conj_pairing | `Zreal = 6` from `hsupp` and `hone` |
| `HurwitzConcrete.Z_one_eq_18'` | conj_pairing | `Z 1 = 18` from `Zreal = 6` and `N 39.5 = 6` |
| `ZetaTrivialZeros.riemannZeta_eq_zero_iff_of_re_nonpos` | trivial_zeros | every zero with `Re ≤ 0` is `-2k`, `k ≥ 1` |
| `ZetaTrivialZeros.divisor_riemannZeta_trivialZero` | trivial_zeros | divisor at `-2(k+1)` is `1` for `k ≤ 5`, in `ZetaTrivialZeros.W` |
| `ZetaTrivialZeros.sum_toNat_divisor_trivialZeros_eq_six` | trivial_zeros | the six contribute `6` |
| `HurwitzDecomp.zeta_eq_zero_of_pos_order` | decomposition | positive order forces the value to vanish — no window |
| `ZetaRealSign.riemannZeta_ofReal_ne_zero` | real_sign | `h01`: no zeros on `(0,1)` — no window |

## What the glue needs

`hsupp_trivial` and `hone_trivial` for `Zreal_eq_six_of`, both stated for `HurwitzZerosAudit.W`:

* `hsupp`: `z.im = 0 → (divisor riemannZeta W z).toNat ≠ 0 → z ∈ trivialZeros`. Proof route:
  `toNat ≠ 0` gives `divisor > 0`; on `W` the divisor is `(meromorphicOrderAt …).untop₀`, so the
  order is positive; `HurwitzDecomp.zeta_eq_zero_of_pos_order` then gives `ζ z = 0`; write
  `z = (z.re : ℂ)`, split `z.re ≤ 0` (use `riemannZeta_eq_zero_iff_of_re_nonpos`, then `k ≤ 6` from
  `z ∈ W`, then `interval_cases`) from `0 < z.re` (split at `1`: below, `h01`; above, Mathlib's
  nonvanishing).
* `hone`: each of the six has divisor `1` — `ZetaTrivialZeros.divisor_riemannZeta_trivialZero`,
  transported across the `rfl`-equal window.

## Status

`hsupp_trivial` reaches the `interval_cases` step and `hone_trivial` fails on the window transport.
The mathematical content is complete and proved elsewhere; what remains is the `rfl`-transport of
`ZetaTrivialZeros.divisor_riemannZeta_trivialZero` and of the six-element Finset membership, and
closing `interval_cases` against the concrete Finset. Both are mechanical.
