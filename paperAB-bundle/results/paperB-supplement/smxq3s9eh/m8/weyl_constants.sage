# Certify the Weyl group constants used in section-count formulae.
# Run: sage weyl_constants.sage
for typ in [["E",6],["E",7],["E",8]]:
    W=WeylGroup(typ,prefix="s")
    reps=W.conjugacy_classes_representatives()
    invreps=[g for g in reps if g^2==W.one()]
    invcount=sum(len(W.conjugacy_class(g)) for g in invreps)
    print(f"{typ[0]}{typ[1]}: |W|={W.order()} classes={len(reps)} involution_classes={len(invreps)} involutions_incl_1={invcount}")
    if typ[1]==8:
        irr=W.irreducible_characters()
        print(f"  irreducible_characters={len(irr)} sum_degrees={sum(ch.degree() for ch in irr)}")
