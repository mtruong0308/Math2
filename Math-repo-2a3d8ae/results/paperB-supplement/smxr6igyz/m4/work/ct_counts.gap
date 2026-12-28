for name in ["W(E6)","W(E7)","W(A8)","W(A2)"] do
  if name = "W(A8)" then ct := CharacterTable("S9"); fi;
  if name = "W(A2)" then ct := CharacterTable("S3"); fi;
  if name <> "W(A8)" and name <> "W(A2)" then ct := CharacterTable(name); fi;
  irr := Irr(ct);
  ind := Indicator(ct, 2);
  n := Sum([1..Length(irr)], i -> irr[i][1] * ind[i]);
  orders := OrdersClassRepresentatives(ct);
  sizes := SizesConjugacyClasses(ct);
  invclasses := Filtered([1..Length(orders)], i -> orders[i] = 2);
  Print(name, " size=", Size(ct), " involutions_incl_id=", n, " order2_classes=", Length(invclasses), "\n");
  Print("  order2 sizes: ", List(invclasses, i -> sizes[i]), "\n");
od;
QUIT;
