# Q5 final findings (m7)

Full report: `.ultramath/smxpui859/m7/report.md`.

1. Nondegenerate splitting A=B⊕C: an anti-isometry φ of B extends iff C=B^⊥ is real; independent of φ. If B is characteristic and A real, C is real, so no failure.
2. reality.tex prop:wittmetric is FALSE: B=C1(1)⊕C2(7) real, C=C1(1)⊕C3(3) chiral (metabolic, c=0), C≇−C, yet B⊕C≅B⊕(−C). Explicit maps in report and q5_cert_small.py.
3. Minimal nondegenerate failure order = 128. Exhaustive exact search of all 351 2-primary classes ≤128 gives exactly 4 ordered pairs at 128: B∈{C1(1)⊕C2(3) (c=4), C1(1)⊕C2(7) (c=0)}, C∈{C1(1)⊕C3(3), C1(3)⊕C3(1)=−C}; ambient A_+=C1(1)^2⊕C2(1)⊕C3(1) (c=4) and A_-=C1(1)^2⊕C2(5)⊕C3(1) (c=0, known prop:antiext example). All complements have c=0 and are metabolic; obstruction finer than c=0 vs c=4.
4. Lagrangian extension: general cocycle criterion (5.2)-(5.3) in report. Cyclic odd (Z/m², u x²/m²): φ_a extends iff a²≡−1 mod m; identity never extends for m>1 (Z25 rem:lagherm). Minimal Lagrangian failure is order 16: E2=((Z/4)^2,xy/4), characteristic Lagrangian L0=2E2≅(Z/2)^2, |Anti(E2)|=4 restrictions give only 2 of |Aut(L0)|=6.
5. Lattice lifting: in indefinite stable range anti-isometry of A lifts to L→−L iff sig(L)=0 (forces c(A)=0); c(A)=4 lifts none. Nondegenerate splittings lift to orthogonal lattice splittings in high rank; even overlattices = isotropic condensation, not nondegenerate splitting.
