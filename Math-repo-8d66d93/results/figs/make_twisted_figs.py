import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np, math, mpmath as mp
r=math.sqrt(2); D=2; u,v=3,2; Delta=math.log(u+v*math.sqrt(D)); z6=float(mp.zeta(6))
dirs=[]
for d0 in range(1,500):
    for d4 in range(int(math.ceil(1.5*d0)), 1200):
        if math.gcd(d4,d0)!=1: continue
        Q=d4*d4-D*d0*d0
        if Q<=0: continue
        w=Q**-3
        if w<1e-12: break
        th=math.atanh(r*d0/d4)
        if th>Delta+1e-12: continue
        dirs.append((Q,w,th))
W=sum(w for _,w,_ in dirs); a_eta=2*z6*W/Delta
print("ladders:",len(dirs),"  W=",round(W,10),"  a_eta=",round(a_eta,8))
Ts=np.linspace(0.05,60,3000)
P1=np.array([z6+2*z6*sum(w*max(0,math.ceil((T-th)/Delta)) for Q,w,th in dirs) for T in Ts])
# the note's twist: the Pell ladder is d=(3,2) (Q=1, vartheta=Delta); b_k=(-1)^floor(log2(k+1))
def dev(T):
    K=max(0,math.ceil((T-Delta)/Delta))
    return 2*sum(((-1.0)**math.floor(math.log2(k+1)))-1.0 for k in range(K))
Pe=P1+np.array([dev(T) for T in Ts])
fig,ax=plt.subplots(figsize=(5.6,3.2))
ax.plot(Ts,P1/Ts,color="C0",lw=0.9,label="untwisted")
ax.plot(Ts,Pe/Ts,color="C3",lw=0.9,label="the note's twist")
ax.axhline(a_eta,color="C0",ls=":",lw=0.8)
ax.axhline(a_eta-8/(3*Delta),color="C3",ls=":",lw=0.8)
ax.axhline(a_eta-4/(3*Delta),color="C3",ls=":",lw=0.8)
ax.text(30.5,a_eta+0.07,r"$a_\eta=1.3071$",fontsize=8,color="C0")
ax.text(21,a_eta-8/(3*Delta)-0.25,r"$a_\eta-8/(3\Delta)$",fontsize=8,color="C3")
ax.text(21,a_eta-4/(3*Delta)+0.07,r"$a_\eta-4/(3\Delta)$",fontsize=8,color="C3")
ax.set_xlabel(r"$T$"); ax.set_ylabel("normalised staircase")
ax.set_ylim(-0.6,2.4); ax.legend(fontsize=7,frameon=False,loc="upper right")
fig.tight_layout(); fig.savefig("twisted-staircase.pdf")
print("figure written")
