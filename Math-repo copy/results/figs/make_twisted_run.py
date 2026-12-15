import matplotlib; matplotlib.use("Agg")
import matplotlib.pyplot as plt, numpy as np
K=400000
k=np.arange(K)
b=(-1.0)**np.floor(np.log2(k+2))
p=np.empty(K); sign=1.0; start=0; L=1; j=1
while start<K:
    end=min(K,start+L); p[start:end]=sign
    sign=-sign; start=end; j+=1; L=L*(j+1)
def rm(x): return np.cumsum(x)/np.arange(1,len(x)+1)
mb=rm(b); mp=rm(p)
fig,ax=plt.subplots(figsize=(5.6,3.2))
ax.semilogx(np.arange(1,K+1),mb,lw=0.8,color="C3",label="the note's profile")
ax.semilogx(np.arange(1,K+1),mp,lw=0.8,color="C0",label="blocks growing like $j!$")
for y,c in ((1/3,"C3"),(-1/3,"C3"),(1.0,"C0"),(-1.0,"C0")): ax.axhline(y,color=c,lw=0.6,ls=":")
ax.set_xlabel(r"$K$"); ax.set_ylabel(r"$(1/K)\sum_{k<K}p_k$"); ax.set_ylim(-1.15,1.15)
ax.legend(fontsize=7,frameon=False,loc="lower right")
fig.tight_layout(); fig.savefig("twisted-running-means.pdf")
print("ok")
