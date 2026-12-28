"""Regenerate the four figures of results/rapidity.pdf (no in-figure titles: the
LaTeX caption carries the caption)."""
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import numpy as np, matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import mpmath as mp
from math import gcd
mp.mp.dps=60
phi=(1+mp.sqrt(5))/2

# ---------- Fig 1 ----------
fig,ax=plt.subplots(figsize=(5.2,4.2))
x=np.linspace(-6,6,400); r=float(phi); k=2.2
ax.plot(x, r*x,'k-',lw=1.2); ax.plot(x,-r*x,'k-',lw=1.2)
ax.fill_between(x, k*np.abs(x), 6.3, color='0.85', zorder=0)
ax.plot(x, k*np.abs(x),'k--',lw=1.0)
ax.axhline(0,color='0.6',lw=0.6); ax.axvline(0,color='0.6',lw=0.6)
F=[0,1]
while F[-1]<10**7: F.append(F[-1]+F[-2])
for m in range(1,8):
    q,p=F[2*m],F[2*m+1]
    if p<6.2: ax.plot(q,p,'o',ms=4,color='C3'); ax.plot(-q,p,'o',ms=4,color='C3')
ax.annotate(r'null rays $n_4=\pm r\,n_0$',xy=(2.6,r*2.6),xytext=(2.9,2.2),fontsize=8)
ax.annotate(r'cutoff $n_4=k|n_0|$',xy=(2.4,k*2.4),xytext=(1.9,5.4),fontsize=8)
ax.annotate(r'$\eta=\eta_{\max}$',xy=(1.2,k*1.2),xytext=(0.2,3.6),fontsize=9)
ax.annotate(r'$\eta=0$',xy=(2.0,0.15),xytext=(2.6,0.35),fontsize=9)
ax.annotate(r'$Q=0$',xy=(-1.4,r*1.4),xytext=(-2.6,2.6),fontsize=9)
ax.set_xlim(-6,6); ax.set_ylim(0,6.3); ax.set_xlabel(r'$n_0$'); ax.set_ylabel(r'$n_4$')
fig.tight_layout(); fig.savefig(HERE + '/cone.pdf'); plt.close(fig)

# ---------- Fig 2 ----------
z6=1.0173430619844491
def S_jump(k,r,Q=220,P=900):
    tot=0.0
    for q in range(1,Q+1):
        p0=int(np.floor(k*q))+1
        p=np.arange(p0,p0+P); Qv=p*p-r*r*q*q
        Qv=Qv[Qv>0]
        if Qv.size==0: continue
        g=np.array([gcd(int(pp),q)==1 for pp in p[Qv>0]])
        tot+=np.sum((Qv**-3.0)[g])
    return z6+2*z6*tot
r2=np.sqrt(2); aeta=1.3070823293
etas=np.linspace(1.0,6.5,56)
vals=[S_jump(r2/np.tanh(e),r2) for e in etas]
fig,ax=plt.subplots(figsize=(5.6,3.4))
ax.plot(etas,vals,'-',lw=1.0,color='C0',label=r'$S(k)$, exact jumps')
off=np.median(np.array(vals)-aeta*np.array(etas))
ax.plot(etas,aeta*np.array(etas)+off,'k--',lw=0.9,label=r'envelope $a_\eta\eta_{\max}+c$, $a_\eta=1.30708$')
ax.set_xlabel(r'$\eta_{\max}(k)=\mathrm{artanh}(r/k)$',fontsize=9); ax.set_ylabel(r'$S(k)$',fontsize=9)
ax.legend(fontsize=7,loc='upper left'); ax.tick_params(labelsize=8)
fig.tight_layout(); fig.savefig(HERE + '/staircase.pdf'); plt.close(fig)

# ---------- Fig 3 ----------
Fm=[mp.mpf(0),mp.mpf(1)]
while Fm[-1]<mp.mpf(10)**12: Fm.append(Fm[-1]+Fm[-2])
ms=list(range(1,13))
err=[abs(Fm[2*m+1]**2-phi**2*Fm[2*m]**2-2*phi/mp.sqrt(5)) for m in ms]
fig,ax=plt.subplots(figsize=(5.2,3.4))
ax.semilogy(ms,[float(e) for e in err],'o',ms=4,label=r'$|q_{2m}-2\varphi/\sqrt{5}|$')
ax.semilogy(ms,[float(phi**(-4*m)/mp.sqrt(5)) for m in ms],'k--',lw=0.9,label=r'$\varphi^{-4m}/\sqrt{5}$ (exact)')
ax.semilogy(ms,[float(phi**(-4*m)) for m in ms],'r:',lw=0.9,label=r'bound $\varphi^{-4m}$')
ax.set_xlabel(r'$m$',fontsize=9); ax.tick_params(labelsize=8); ax.legend(fontsize=7)
fig.tight_layout(); fig.savefig(HERE + '/error.pdf'); plt.close(fig)

# ---------- Fig 4 ----------
phi_f=float(phi); F2=[0,1]
while F2[-1]<10**7: F2.append(F2[-1]+F2[-2])
eta=lambda m: 0.5*np.log((F2[2*m+1]+phi_f*F2[2*m])/(F2[2*m+1]-phi_f*F2[2*m]))
fig,ax=plt.subplots(figsize=(5.2,3.4))
ax.plot(ms[:-1],[eta(m+1)-eta(m) for m in ms[:-1]],'o',ms=4,label=r'$\eta_{m+1}-\eta_m$')
ax.axhline(2*np.log(phi_f),color='k',ls='--',lw=0.9,label=r'$2\log\varphi=0.9624236$')
ax.set_xlabel(r'$m$',fontsize=9); ax.tick_params(labelsize=8); ax.legend(fontsize=7)
fig.tight_layout(); fig.savefig(HERE + '/spacing.pdf'); plt.close(fig)
print("all four figures regenerated, no in-figure titles")
