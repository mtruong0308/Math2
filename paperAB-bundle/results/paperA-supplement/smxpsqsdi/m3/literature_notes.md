# Literature extracts used in report.md §8

Public sources fetched 2026-12-16 (local copies of text extracts kept alongside; PDFs deleted):

- Kirschmer, *Definite quadratic and hermitian forms with small class number* (Habilitation, RWTH Aachen, 2016),
  https://math.uni-paderborn.de/fileadmin-eim/mathematik/AG-Computeralgebra/Publications-kirschmer/Definite_quadratic_and_hermitian_forms_with_small_class_number.pdf
  - §3.3.3 "The hermitian, ramified dyadic case": `D^{-1} := {α ∈ E ; T(αO) ⊆ o}`, `D = π^e O` with `e ≥ 2`,
    `T(π^i O) = p^{floor((i+e)/2)}`. For Q_2(i)/Q_2: π=1+i, e=2, p=2, so T(O)=2Z_2.
  - Theorem 3.3.3: every O-lattice admits a Jordan decomposition; unique Jordan type.
  - Theorem 3.3.18 ([Jac62, Theorem 11.4]): classification of Hermitian O-lattices at dyadic ramified places
    by Jordan type, determinant mod norms, norm ideals, and congruence conditions.
  - Theorem 3.2.3 / Corollary 3.2.4: Hermitian spaces over a nonarchimedean local field classified by
    dimension and determinant class in F^×/N(E^×) ≅ {±1}.
  - Local text extract: `kirschmer.txt`, `k_layout.txt` (layout extraction).

- TauCetiRoadmap, `TauCetiRoadmap/RiemannHypothesisForDirichletLFunctions/HermitianFormsAndLattices/README.md`,
  https://raw.githubusercontent.com/TauCetiProject/TauCetiRoadmap/main/TauCetiRoadmap/RiemannHypothesisForDirichletLFunctions/HermitianFormsAndLattices/README.md
  - Checks to §4.0: "Over Q_2(i)/Q_2 (ramified, dyadic), the hyperbolic plane Oe ⊕ Of has scale O_E and
    norm Tr(O_E) = 2Z_2, strictly smaller than s(L) ∩ Q_2 = Z_2; over the unramified Q_2(√−3)/Q_2 the norm is Z_2."
  - Checks to §4.0: "Tr(O_E) = O_F when 2 is a unit or E/F is unramified."
  - §2.1: over any nonarchimedean local field, Hermitian spaces are isometric iff same dimension and same
    determinant class; over Q_2(i), 3 is not a norm and <1>, <3> are the two classes in dimension one.
  - §1.3 (Jacobson): for E=F(√d), orthogonal basis h(x_i,x_i)=a_i gives
    q_h ≅ <1,-d> ⊗ <a_1,...,a_n>; for d=-1 this is ⊥ <a_i,a_i>.
  - Local text extract: `tauceti_herm.md`.

- Wood, *Witt's extension theorem for mod four valued quadratic forms*, Trans. Amer. Math. Soc. 336 (1993)
  445–461, https://webhomes.maths.ed.ac.uk/~v1ranick/papers/woodj.pdf (DOI 10.2307/2154354).
  - §2, Theorem (Brown [3, Theorem 1.20]): unique σ from nonsingular Z/4-valued quadratic forms to Z/8 with
    (1)–(11), including (4) σ(γ)=1, (6) σ(Q) ≡ dim V mod 2, (8) σ(Q) = signature(θ) mod 8 for unimodular
    symmetric integral θ, (11) Σ_{u∈V} i^{Q(u)} = √(2^{dim V}) e^{2πiσ(Q)/8}.
  - §3 Theorem: a nonsingular Z/4-valued quadratic form Q is determined up to isomorphism by σ(Q) and by
    whether its associated bilinear form B is alternating or not.
  - Local text extract: `woodj.txt`.

- Brown, *Generalizations of the Kervaire invariant*, Ann. of Math. (2) 95 (1972) 368–383 (cited through Wood's
  verbatim statement of Theorem 1.20 above; PDF at https://www.sas.rochester.edu/mth/sites/doug-ravenel/AKpapers/otherpapers/brown.pdf
  is a scan and was not machine-readable here).

- Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. 84 (1962) 441–465 (Theorem 11.4 quoted in
  Kirschmer Theorem 3.3.18).
- Johnson, *Integral representations of hermitian forms over local fields*, J. Reine Angew. Math. 229 (1968)
  57–80 (Proposition 6.1 quoted in Kirschmer Lemma 3.3.16).
- Milgram, *Surgery with coefficients*, Ann. of Math. 100 (1974) 194–248; Nikulin, *Integral symmetric bilinear
  forms and some of their applications*, Math. USSR-Izv. 14 (1980) 103–167, Thm 1.10.1; Wall, *Quadratic forms on
  finite groups II*, Bull. London Math. Soc. 4 (1972) 156–160.
- Scharlau, *Quadratic and Hermitian Forms*, Grundlehren 270, Springer 1985.
- Bayer-Fluckiger–Fainsilber, *Non unimodular Hermitian forms*, Invent. Math. 123 (1996) 233–240.
