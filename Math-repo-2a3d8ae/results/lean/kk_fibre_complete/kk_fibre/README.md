# Partial Lean development towards the fibre identity (12.6)

From swarm `smxuzhrtx` (m1), verified by recompilation on 19 Dec 2026 with
`LEAN_PATH="$PWD:$LEAN_PATH" lean <file>.lean`:

Compile (exit 0): `Euclid.lean`, `HNF.lean`, `GenLat.lean`, `Bijection.lean`,
`Count.lean`, `TripleCount.lean`, `SigmaCount.lean`, `Arith.lean`.

Not compiling: `Legendre.lean` (the m1 file containing `rho_prime_eq`; 9 errors in the
`legendreSym`/`ZMod` simp steps — the statement is `(rho p : ℤ) = 1 + chi5 p` for
primes p ≠ 2, 5).

What the compiling chain proves (declarations in namespace `Fibre`):
* `fibreEquivTriple (N) : {d // Fund d ∧ Nform d = N} ≃ {t // GoodTriple t ∧ t.1*t.2.2 = N}`
* `tripleEquivData (N) : Triple ≃ TripleData N`, `dataEquivSigma (N, hN)`
* `card_tripleData_eq (N) (hN : 1 ≤ N) : Nat.card (TripleData N) = squareDivSum N`,
  where `squareDivSum N = ∑ u ∈ N.divisors, if IsSquare (N/u) then rho u else 0` and
  `rho u = Nat.card {v : ZMod u // v^2 − v − 1 = 0}`.

Still missing to finish (12.6): (i) `ρ(p) = 1 + χ5(p)` for odd p ≠ 5 (repair `Legendre.lean`),
`ρ(2) = 0` (proved there: `rho_two`), `ρ(p^a) = ρ(p)` for p ∤ 10 and
`ρ(5) = 1, ρ(5^a) = 0 (a ≥ 2)`; (ii) multiplicativity of `squareDivSum` and the comparison
`squareDivSum N = fibreCount N` prime-power by prime-power.
