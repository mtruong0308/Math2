import mpmath as mp
mp.mp.dps = 30
NB = 400
mu = [0]*(NB+1); mu[1] = 1
pr = []; comp = [False]*(NB+1)
for i in range(2, NB+1):
    if not comp[i]:
        pr.append(i); mu[i] = -1
    for q in pr:
        if i*q > NB: break
        comp[i*q] = True
        if i % q == 0:
            mu[i*q] = 0; break
        mu[i*q] = -mu[i]

def P_mob(s, K=NB):
    s = mp.mpc(s)
    out = []
    for k in range(1, K+1):
        z = mp.zeta(k*s)
        out.append(mp.mpf(mu[k])/k * (mp.log(abs(z)) if mp.im(k*s) == 0 else mp.log(z)))
    return mp.fsum(out)

cases = [('1.5', mp.mpf('1.5')), ('1.2', mp.mpf('1.2')), ('2', mp.mpf(2)),
         ('0.65+12i', mp.mpc('0.65', '12'))]
for name, s in cases:
    v = P_mob(s)
    print(name, mp.nstr(v, 22))
