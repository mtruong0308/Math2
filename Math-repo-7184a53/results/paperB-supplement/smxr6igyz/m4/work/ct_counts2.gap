names := ["W(E6)","W(E7)","S9","S3"];
for name in names do
  ct := CharacterTable(name);
  irr := Irr(ct);
  ind := Indicator(ct, 2);
  n := Sum([1..Length(irr)], i -> irr[i][1] * ind[i]);
  orders := OrdersClassRepresentatives(ct);
  sizes := SizesConjugacyClasses(ct);
  invclasses := Filtered([1..Length(orders)], i -> orders[i] = 2);
  Print(name, " size=", Size(ct), " involutions_incl_id=", n, " order2_classes=", Length(invclasses), "\n");
od;
QUIT;
