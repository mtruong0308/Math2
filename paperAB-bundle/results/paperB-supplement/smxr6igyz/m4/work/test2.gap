LoadPackage("chevie");;
W := WeylGroup(["E",6], [1,2,3,4,5,6]);;
Print(W, " size ", Size(W), "\n");
Print("IsPermGroup ", IsPermGroup(W), " IsMatrixGroup ", IsMatrixGroup(W), "\n");
QUIT;
