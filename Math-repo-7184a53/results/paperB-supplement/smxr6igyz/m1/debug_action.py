import json, itertools
cl=json.load(open("classes.json"))
rec=[r for r in cl if r["type"]=="V4" and r["rep"]==[1,2,3]][0]
GL=matrix(ZZ,rec["GL"]); L=IntegralLattice(GL); A=L.automorphisms(); gens=[matrix(ZZ,g) for g in A.gens()]
D,U,V=GL.smith_form(); dall=[ZZ(D[i][i]) for i in range(8)]; idx=[i for i in range(8) if dall[i]>1]; d=[dall[i] for i in idx]; k=len(d)
M=gens[1]
def xvec(w):
    wf=vector(QQ,[sum((w[j]/d[j] if idx[j]==i else 0) for j in range(k)) for i in range(8)])
    return V*wf
w=vector(QQ,[0,0,1,0])
x=xvec(w); print("x",x)
print("x GL", (x*GL))
xp=M.transpose()*x; print("M^T x",xp)
a=GL*x; print("a",a, all(y.denominator()==1 for y in a))
w_of_x=U*a; print("w_of_x",w_of_x)
T=U*GL*M.transpose()*GL.inverse()*U.inverse()
wp=T*w; print("T w",wp)
ap=GL*xp; wp2=U*ap; print("w_of_xp",wp2, [wp2[i] % d[i] for i in range(k)])
# also compare with M x
x2=M*x; xp2=x2
ap2=GL*xp2; print("M x in dual?",all(y.denominator()==1 for y in ap2), U*ap2)
# check x GL integrality
print("x GL integral", all(y.denominator()==1 for y in x*GL))
print("q(x)", (x*GL*x)/2, "q(xp)", (xp*GL*xp)/2)
