for name in ["W(E6)","W(E7)","W(A8)","W(A2)"] do
  ct := CharacterTable(name);
  Print(name, " size ", Size(ct), " classes ", NrConjugacyClasses(ct), "\n");
  Print("orders ", OrdersClassRepresentatives(ct), "\n");
  Print("sizes ", SizesConjugacyClasses(ct), "\n");
od;
QUIT;
