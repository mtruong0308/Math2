from sage.all import WeylGroup
from sage.libs.gap.libgap import libgap
W = WeylGroup(["E",8], prefix="s")
Worder=W.order()
reps = W.conjugacy_classes_representatives()
inv_reps=[r for r in reps if r.order() in (1,2)]
ord4_reps=[r for r in reps if r.order()==4]
print("|W|",Worder,"classes",len(reps),"inv classes",len(inv_reps),"ord4 classes",len(ord4_reps),flush=True)

# total involutions in W: sum class sizes over involution classes
total_inv=0
for a in inv_reps:
    Ca=W.centralizer(a).order()
    total_inv += Worder//Ca
print("total involutions incl 1 in W:",total_inv,flush=True)

def inv_count_in_C(C):
    # C = centralizer in W; count elements of order dividing 2 in C using conjugacy classes of C
    if C.order()==Worder:
        return total_inv
    cc=C.conjugacy_classes()
    n=0
    for cl in cc:
        r=cl.representative()
        if r.order() in (1,2):
            n += C.order()//C.centralizer(r).order()
    return n

pair_le2=0
orbits_le2=0
for i,a in enumerate(inv_reps):
    C=W.centralizer(a); Corder=C.order()
    sizeA=Worder//Corder
    if Corder==Worder:
        cnt=total_inv
        nclasses=len(inv_reps)
    else:
        cc=C.conjugacy_classes()
        cnt=0; nclasses=0
        for cl in cc:
            r=cl.representative()
            if r.order() in (1,2):
                nclasses+=1
                cnt += Corder//C.centralizer(r).order()
    pair_le2 += sizeA*cnt
    orbits_le2 += nclasses
    print("inv class",i,"|C|",Corder,"sizeA",sizeA,"inv in C",cnt,"C-classes",nclasses,flush=True)
print("r order<=2: hom count",pair_le2,"orbits",orbits_le2,flush=True)

gap_code='''orbits_coset := function(C,h)
 local A,x,a,unvis,orbs,orb;
 A:=[];
 for x in Elements(C) do
   a:=x*h;
   if a*a=One(C) then Add(A,a); fi;
 od;
 unvis:=ShallowCopy(A);
 orbs:=[];
 while Length(unvis)>0 do
   a:=unvis[1];
   orb:=Orbit(C,a,OnPoints);
   unvis:=Filtered(unvis,z->not z in orb);
   Add(orbs,Length(orb));
 od;
 return [Length(A),Length(orbs),orbs];
end;'''
libgap.eval(gap_code)
fn=libgap.eval("orbits_coset")
G=W._libgap_()
pair4=0; orbits4=0
for idx,a in enumerate(ord4_reps):
    C=W.centralizer(a); Corder=C.order(); sizeA=Worder//Corder
    ga=libgap(a)
    # find h in W with h a h^-1 = a^-1? RepresentativeAction(G, ga, ga**-1) returns g with ga^g = ga^-1 depending OnPoints convention.
    h=libgap.RepresentativeAction(G, ga, ga**-1, libgap.OnPoints)
    # verify h^-1 * ga * h == ga^-1 maybe check both
    ok1=(h**-1*ga*h == ga**-1)
    ok2=(h*ga*h**-1 == ga**-1)
    if not (ok1 or ok2):
        print('ERR no inversion',idx); continue
    res=fn(C._libgap_(), h)
    cnt=int(res[0]); nb=int(res[1]); orbs=list(res[2])
    pair4 += sizeA*cnt
    orbits4 += nb
    print("ord4 class",idx,"|C|",Corder,"sizeA",sizeA,"valid B",cnt,"C-orbits",nb,"orbs",orbs,"ok1/2",ok1,ok2,flush=True)
print("r order4: hom count",pair4,"orbits",orbits4,flush=True)
total_hom=pair_le2+pair4
total_orbits=orbits_le2+orbits4
print("TOTAL |Hom(D8,W(E8))| =",total_hom)
print("TOTAL W(E8)-conjugacy classes =",total_orbits)
print("A2+A2+E8 sections =",60*total_hom)
print("A2+A2+E8 classes =",4*total_orbits)
