Reference implementation of the Krein machine of
  results/tex/krein-rules.tex   (Definition 2.1)
and of the catalogue in its Appendix B.

  krein.py      the model: Gaussian-rational matrices over fractions.Fraction,
                the audit of the machine axioms, the two branch weights, and
                the evaluation of each decision rule
  entries.py    the catalogue of nine machines
  catalogue.py  helpers for the catalogue
  probe.py      small probes used by verify.py
  verify.py     three verification layers; it imports the four modules above,
                so all five are needed even though only three are interesting

Run from this directory:

  python3 verify.py

It prints, for every catalogue entry, the weight pair and the verdict of each
rule, and checks exactly, with no floating point anywhere, that

  W_acc - W_post = - sum_{a not in Acc} w_a            (additivity)
  every machine satisfies eta^* = eta, eta^2 = 1, a negative eigenvalue,
  <psi_0, psi_0>_eta = 1, U^* eta U = eta for each gate, and
  sum_a M_a^* eta M_a = eta with projectivity and eta-orthogonality.

Outputs of the last run are in verify_out.txt and entries_out.txt.

One check is deliberately negative: the family M_1 = [[1,1],[0,0]],
M_2 = [[1,1/2],[1,3/2]] is complete but not eta-orthogonal, and the operator
value 9/2 differs from the leaf sum 3/4 -- which is why the answer law of the
companion paper carries eta-orthogonality as an explicit hypothesis.
