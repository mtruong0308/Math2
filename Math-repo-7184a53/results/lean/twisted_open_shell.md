# T2 — Corollary `cor:shell` and Remark `rem:shellmass`

## Files
- `T2_Shell.lean` — self-contained Lean 4 file (`import Mathlib` only), 4034 lines.
- `REPORT.md` — this report.

## Verification
- `lean T2_Shell.lean` (with the VM's preset `LEAN_PATH`) exits `0` (only benign linter warnings).
- No `sorry`, `admit`, or new `axiom` occurs in the file (`grep` empty).
- Axiom audit (`#print axioms`, run after compiling to `T2_Shell.olean`):
  `cor_shell`, `rem_shellmass`, `alphabet_eq`, `shell_partition`, `shell_mass`,
  `truncation_bound_bounded`, `mem_S_iff_gcesaro`, `amplitude_eq_of_tendsto_G`,
  `sharpness` all depend only on `[propext, Classical.choice, Quot.sound]`.

## Formalised statements (all in namespace `TwistedOpen.T2`)
The file contains the definitions from `results/lean/twisted_open_defs.lean` verbatim, the
round-1 §3 development (`TwistedOpen3.Setup`: the descent proof of the ladder decomposition,
reduced-direction summability, shell mass), and the following paper statements for an arbitrary
integer setup `S : TwistedOpen3.Setup`, i.e. `D ≥ 2`, `D` non-square, `u,v > 0`,
`u² − D v² = 1`, `r = √D`, `Δ = log(u + v√D)` (this is at least as general as the paper's
fundamental totally positive unit hypothesis).

- `Epaper S k` is the paper's shell
  `{m M^k d_O, m σ M^k d_O : m ≥ 1, O ∈ P}` using the shared `IsReduced`, `Mact`, `sigma`,
  `rayPoint`; `EpaperUV S k` is the same object with the Theorem 3.2 form `IsReducedUV`
  (`d₀ ≥ 1`, `u d₀ ≤ v d₄`, `gcd(d₄,d₀)=1`). `EpaperUV_eq_Epaper` proves the two agree.
- `shell_partition`: for every `n` in the chamber with `n₀ ≠ 0`, `∃! k, n ∈ Epaper S k`.
- `shell_disjoint`: the `Epaper S k` are pairwise disjoint.
- `shell_mass`: `∑_{n∈E_k} Q_r(n)^{-3} = C0 S` for every `k`, where
  `C0 S = 2 * zeta6 * S.W` (`C0_eq`), `zeta6 = Σ_{m≥1} m^{-6}` (`zeta6_eq_Z6`), and
  `W = ∑_O w_O` over all reduced directions (`W_eq_weighted`).
- `Gpaper S ε k` is the paper's `G_ε(k) = Σ_{n∈E_k} ε(n) Q_r(n)^{-3}`;
  `Gpaper_eq_weighted` proves `G_ε(k) = Σ_O w_O g_O(k)` with the shared `wO`, `gO`.
- `truncation_bound` / `truncation_bound_bounded`: for bounded `ε` and `T > 0`
  `|Φ_C(T;ε) − A_ε − Σ_{k<N} G_ε(k)| ≤ C0 · ‖ε‖∞` with `N = ⌊T/Δ⌋` (`S.Nshell T`),
  `A_ε = Σ_{n₄≥1} ε(n₄,0) n₄^{-6}` (`Aeps`, `axis_eq_Aeps`).
- `mem_S_iff_gcesaro`: for a bounded twist `ε ∈ S(r)` iff
  `K ↦ K^{-1} Σ_{k<K} G_ε(k)` converges (`Gcesaro`); `amplitude_eq_of_tendsto_G` and
  `hasAmplitude_iff_tendsto_G` give `a_η(ε) = Δ^{-1} lim_K K^{-1} Σ_{k<K} G_ε(k)`.
- `sharpness` / `rem_shellmass`: every `x : ℕ → ℝ` with `|x_k| ≤ M C0` is `G_ε(k)` for
  some twist with `|ε(n)| ≤ M` for all `n` (and hence bounded).
- `alphabet_eq`: for `{±1}`-valued twists the possible values of `G_ε(k)` equal the compact
  symmetric alphabet of Remark `rem:shellmass`, indexed by `(O,m≥1,±)` with coefficient
  `a_{O,m} = w_O m^{-6}`.
- `cor_shell` collects the conclusions of Corollary `cor:shell` in one conjunction.

## What remains unproved
Nothing from the T2 target is left unproved. No additional hypotheses, `sorry`, or axioms are
used; the only assumptions are the arithmetic setup `S` above and the hypotheses displayed in
the statements.
