for name in ["W(D7)","D7","W(D7)","2.D7","W(D6)","W(D8)"] do
  Print(name, " -> ");
  ct := CharacterTable(name);
  if ct = fail then Print("fail\n"); else Print(Size(ct), "\n"); fi;
od;
QUIT;
