#!/usr/bin/env python3
"""Curated strong-candidate shortlist for proofchecking, from the item-level census.

Writes results/census/strong_candidates.tsv and results/census/STRONG_CANDIDATES.md.
The tiers and 'why' lines are a judgement call grounded in the census data
(strong-new label, n_new, share of new, sharpness of the announced statements).
"""
import csv, re

ROOT = "results/census"

# (tier, report_id, why)
FLAGS = [
 (1, "B02-10", "13/13 new. Finite-level p-adic circles: finite-level zeta zeros all on the critical line; exact heat kernel, Weyl law, spectral zeta and Newton slopes."),
 (1, "B08-01", "11/11 new. Exact finite-lattice/continuum strain Ward identities for the DGR fractional Phi^4_3 measure and a proof that no local quadratic stress tensor exists."),
 (1, "B05-04", "11/15 new. Exact N=2 fractional worldline on the circle: Witten index 1, index rigidity under odd deformations, finite-cycle SUSY, no-go for fractional spin/statistics."),
 (1, "B03-31", "10/11 new. Fractional Laplacian on the circle: Jacobi theta kernels, fractional heat/Green kernels, fractional Lambert series, no-modular-weight obstruction."),
 (1, "B08-15", "9/9 new. Fractional point lens: exact extended-source magnification transport identity, exact ball formula, sharp order threshold s=1."),
 (1, "B03-30", "9/12 new. Fractional Weyl calculus on Lambert and Eisenstein series: Mellin-Barnes asymptotics, modular reciprocities, failure of finite modular termination."),
 (1, "B08-34", "8/8 new. Inertia dichotomy for signed distributed-order fractional Fourier multipliers on the torus, with an explicit oscillating counterexample."),
 (1, "B08-04", "8/9 new. Nonlinear anisotropic RG in fractional Phi^4_3: two-loop linearized self-energy for every even harmonic, eigenoperator tower, kinetic-quartic mixing."),
 (1, "B10-07", "7/7 new. Exact CP^2 zeta determinants for P_2, P_4 and A, multiplicative anomaly, Weyl scaling, fractional determinants."),
 (1, "B02-02", "7/7 new. p-adic Kaluza-Klein on the compact p-adic circle: exact spectrum, heat trace, log-periodic Weyl law, spectral zeta, sharp interpolation obstruction."),
 (1, "B01-05", "7/7 new. Polynomial-dispersion adelic KK: exact zeta/L-value identities for monomial, quadratic and cusp densities, physical half-plane obstruction."),
 (1, "B03-17", "7/8 new. Isotropic alpha-stable Levy noise in fractional TT gravitational waves: sharp almost-sure energy threshold, heavy-tail index, non-causality."),
 (2, "B09-06", "7/9 new. All-order no-go for local stress tensors built from Wick composites; unique nonlocal canonical tensor; fractional Maxwell Ward no-go."),
 (2, "B05-17", "6/6 new. Complete classification of when Riemann-Liouville fractional integrals/derivatives of algebraic functions on P^1 stay algebraic."),
 (2, "B12-04", "6/6 new. Sharp d>=2 no-go for finite-variance O(d)-invariant reflection-positive Gaussian fields with explicit cusp counterexample and d=1 classification."),
 (2, "B02-13", "6/6 new. Random symmetric matrices over Z_p: exact determinant generating functions, rank-2 Newton/Hodge dichotomy, large-n p-adic spectral collapse."),
 (2, "B02-11", "6/6 new. Newton polygon of the p-adic circle zeta H_l is a single ray; non-convergence of normalised prime sums; failure of naive Euler product."),
 (2, "B04-13", "5/5 new. Spectral fractional Laplacian and Green resistance on a compact quantum star graph: exact kernel, junction constants, sharp metricity range."),
 (2, "B07-07", "6/6 new. Nonlocal BRST for fractional gauge theories: gauge-invariance rigidity (K=cI), BRST cohomology, no local-gauge BRST for fractional Yang-Mills."),
 (2, "B11-05", "6/6 new. Exact fractional Steklov spectra and zeta determinants on a flat Mobius band and a round annulus."),
 (2, "B03-32", "6/7 new. Conformal fractional GJMS on round spheres: exact heat trace, zeta determinants, Green kernel, fractional Weyl law."),
 (2, "B09-07", "6/9 new. Haar O(3)-symmetrization destroys reflection positivity of DGR fractional limits; sharp moment and orientational-uniformity theorems."),
 (2, "B07-03", "5/5 new. Sharp invariant-theoretic obstructions to O(3) rotation invariance: B_3 maximal in O(3), harmonic ladder, finite-jet invisibility."),
 (2, "B07-02", "5/5 new. Constant-mode criteria for fractional Phi^4: zero-mode inequality, sharp Brascamp-Lieb bound, exact Curie-Weiss double-well phase transition."),
 (2, "B12-13", "5/5 new. Borel structure of fractional Weyl-Lambert series: non-Borel-summability no-go, exact Borel-Laplace resummation, sharp remainder bounds."),
 (2, "B12-15", "5/5 new. Fractional GJMS determinants on round spheres for general order: exact zeta poles, zeta(0), determinant formula, scaling anomaly."),
 (2, "B11-04", "5/5 new. Fractional Maxwell on S^2: sharp flux trichotomy, BGW completion with theta-vacuum, exact determinant at sigma=1/2."),
 (2, "B11-10", "5/5 new. Exact zeta determinant, constant-Weyl anomaly and determinant-level mismatch of P_{1/2} on S^2."),
 (2, "B05-07", "5/5 new. Fractional KK thermal cosmology: exact all-temperature bounds, equation of state w_s = s/(3s+1), sharp cosmological thresholds."),
 (2, "B05-18", "6/6 new. Fractional Laplacians on weighted projective lines: spectrum depends only on a+b; fractional isospectrality iff a+b=c+d."),
 (3, "B01-07", "6/6 new. Number-field additive adelic Laplacians: product-formula obstruction, trace-class property, counting and weighted criteria."),
 (3, "B03-04", "6/6 new. Fractional Li positivity on unbounded order sequences: lacunary no-go and arithmetic-progression sufficiency."),
 (3, "B08-26", "6/6 new. Nonlinear compositions of fractional kernels: bidegree law, (0,0) restoration, play/stop obstruction, dissipativity no-go."),
 (3, "B05-14", "5/5 new. Caputo time-fractional KK tower: exact two-ended asymptotics, sharp gamma>1 trace-convergence threshold, survival-probability loss."),
 (3, "B05-15", "5/5 new. Fractional calculus on tropical curves (metric graphs): fractional period determinants, spectral zeta, sharp positivity threshold s=1."),
 (3, "B07-10", "5/5 new. Sharp linearized dynamics of plane waves for the cubic fractional NLS on the torus: exact H^s norm, growth, gauge-hyperplane bound."),
 (3, "B07-16", "5/5 new. Spectral fractional Laplacian of order 1/2 on a flat torus is an Eisenstein series: exact SL_2(Z) modular law and anomaly."),
 (3, "B08-16", "5/5 new. The H>=1 frontier of the fractional Gaussian-noise GW model: positivity obstruction, degenerate endpoint, discontinuous UV threshold."),
 (3, "B12-25", "5/5 new. Sharp threshold alpha*p>m for non-degeneracy of the intrinsic Gagliardo energy on [0,1]^m, with sharp Morrey exponent."),
 (3, "B04-21", "5/5 new. Global causal horizons of the exact Caputo-FLRW dust model: unique event-horizon maximum, horizon crossings, sharp alpha=3/4 crossover."),
]

KW = re.compile(r"sharp|classif|no-go|obstruction|dichotomy|threshold|complete|exact|iff|unique|counterexample|rigidity|collapse|anomaly", re.I)

def key_items(items, k=4):
    scored = []
    for i, it in enumerate(items):
        t = it["title"] + " " + it["statement"][:200]
        s = len(KW.findall(it["title"])) * 2 + len(KW.findall(t))
        scored.append((s, i, it))
    scored.sort(key=lambda x: (-x[0], x[1]))
    pick = [it for s, i, it in scored[:k]]
    pick.sort(key=lambda it: (it["idx"], it["item_label"]))
    return "; ".join(f"{it['item_label']} ({it['title'][:70]})" for it in pick)

def main():
    out = ["priority\treport_id\tbatch\tidx\tvolume\tswarm_dir\ttitle\tn_items\tn_new\tn_ext\tn_cls\tn_unc\tlabel\theadline\tkey_items\twhy"]
    md = []
    md.append("# Strongest candidates for proofchecking — shortlist from the item-level census")
    md.append("")
    md.append("**Date:** 27 December 2026. **Source:** `results/census/Bxx_items.tsv` (1,688 items), `Bxx_index.tsv`.")
    md.append("")
    md.append("From the 160 reports labelled `strong-new` (and 165 `modest-new`) this flags 40 reports as")
    md.append("proofcheck candidates in three tiers, chosen by: number of candidate-new items and their share of")
    md.append("the report's headline items; sharpness and self-containedness of the announced statements (thresholds,")
    md.append("classifications, no-gos, exact values, counterexamples); topic diversity across volumes; and the")
    md.append("slice screeners' own 'strongest candidate-new' notes where present. It is a screening-level flag — no proof was")
    md.append("read here, and every labelled result remains unverified.")
    md.append("")
    md.append("- **Tier 1 — proofcheck first (12):** highest-value, sharply stated theorem packages.")
    md.append("- **Tier 2 — strong (18):** next wave.")
    md.append("- **Tier 3 — also strong (10):** worth a look if capacity allows.")
    md.append("")
    md.append("The complete candidate-new item text for each flag is in `results/census/ALL_CANDIDATE_NEW_ITEMS.pdf`")
    md.append("under the report id (e.g. `B02-10`).")
    md.append("")
    tier_names = {1: "Tier 1 — proofcheck first (12)", 2: "Tier 2 — strong (18)", 3: "Tier 3 — also strong (10)"}
    idx_cache = {}
    for tier in (1, 2, 3):
        md.append(f"## {tier_names[tier]}")
        md.append("")
        md.append("| id | report (volume / swarm_dir) | new / items | title | why flagged |")
        md.append("|---|---|---:|---|---|")
        for t, rid, why in FLAGS:
            if t != tier: continue
            b, i = rid.split("-"); k = str(int(i))
            if b not in idx_cache:
                idx_cache[b] = ({x["idx"]: x for x in csv.DictReader(open(f"{ROOT}/{b}_index.tsv"), delimiter="\t", quoting=csv.QUOTE_NONE)},
                                list(csv.DictReader(open(f"{ROOT}/{b}_items.tsv"), delimiter="\t")))
            ii, items = idx_cache[b]
            r = ii[k]; its = [x for x in items if x["idx"] == k and x["class"] == "new"]
            ki = key_items(its)
            md.append(f"| {rid} | {r['volume']}/{r['swarm_dir']} | {r['n_new']}/{r['n_items']} | {r['title']} | {why} |")
            out.append("\t".join([str(tier), rid, b, k, r["volume"], r["swarm_dir"], r["title"], r["n_items"], r["n_new"], r["n_ext"], r["n_cls"], r["n_unc"], r["label"], r["headline"], ki, why]))
        md.append("")
    md.append("## What to do with the flags")
    md.append("")
    md.append("- Proofcheck in tier order; the flags do not modify the census counts (`CENSUS.md`).")
    md.append("- A proofcheck of one report should cover its candidate-new items listed in `Bxx_items.tsv` (and the")
    md.append("  report's own `verify.py` if it ships one); items classed `ext`/`cls` are not claimed new.")
    md.append("- Verification is not a formality: the two earlier funnels, run on 15 other reports, found one false")
    md.append("  theorem (FUJITA Theorem A) and one false corollary (RELMECH2 Cor. 3.2).")
    md.append("")
    open(f"{ROOT}/strong_candidates.tsv", "w").write("\n".join(out) + "\n")
    open(f"{ROOT}/STRONG_CANDIDATES.md", "w").write("\n".join(md) + "\n")
    print("wrote", f"{ROOT}/strong_candidates.tsv", "and STRONG_CANDIDATES.md;", len(FLAGS), "flags")

if __name__ == "__main__":
    main()
