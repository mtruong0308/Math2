# Theorem 5.2 (`thm:radial`) — audited partial of member m5 (swarm `smxp5ywq2`)

Source: `results/lean/twisted_open_radial.lean` (4432 lines, self-contained), from
`.ultramath/smxp5ywq2/m5/Radial.lean`. `lean` exit 0 (~14 s), no `sorry`, axioms
`[propext, choice, Quot.sound]`.

Proved: `TwistedOpen.thm_radial_official` (amplitude formula
`a_η(f∘Q_r) = (2/Δ) Σ A(k) k^{-3} f(k)` for bounded `f`, absolute convergence) together with
constancy on ladders (`g_radial_eq_zero`) and existence of ladder means (`c_radial_tendsto`,
`ladderMean_radial`). Not assembled: the Euler-product sentence at `D=2`; multiplicativity of
`a` and of the kernel `A` at `D=2` is proved in `m5/Arith6.lean` and `m5/Arith7.lean`.
