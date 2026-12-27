import mpmath as mp
mp.mp.dps = 30
pi = mp.pi

def F_over_A(beta, L, Nsum=50, Kmax=2000):
    b = mp.mpf(beta); L = mp.mpf(L)
    tot = pi/2*2*mp.zeta(3)/L**3   # n=0 Poisson term (without 1/beta)
    for n in range(1, Nsum):
        w = 2*pi*n/b
        s = mp.fsum([2*(pi/(2*(k*L)**3))*(1+(k*L)*w)*mp.e**(-(k*L)*w) for k in range(1, Kmax)])
        tot += 2*s
    tot = tot/b + 2*mp.zeta(4)/b**4
    return -L/(2*pi**2)*tot

print("beta>>L first exponentially small correction")
for beta in (mp.mpf('1.5'), mp.mpf('2.0'), mp.mpf('2.5'), mp.mpf('3.0'), mp.mpf('4.0')):
    L = mp.mpf(1); T = 1/beta
    val = F_over_A(beta, L, 40)
    base = -pi**2/(90*L**3) - mp.zeta(3)*T**3/(2*pi)
    corr = val - base
    e = mp.e**(-2*pi*beta/L)
    pred_note = -e*(1/(pi*beta**3) + 2/(beta**2*L))
    pred_mine = -e*(1/(2*pi*beta**3) + 1/(beta**2*L))
    print(f"  beta={mp.nstr(beta,3)}: F/A={mp.nstr(val,14)} corr={mp.nstr(corr,7)} note={mp.nstr(pred_note,7)} ratio={mp.nstr(corr/pred_note,5)} mine={mp.nstr(pred_mine,7)} ratio={mp.nstr(corr/pred_mine,5)}")
print("  beta=L=1: F/A =", mp.nstr(F_over_A(1,1,30),16), " exact -G/3 =", mp.nstr(-mp.catalan/3,16))
for L in (10,20,40):
    v = F_over_A(1, mp.mpf(L), 40)
    print(f"  beta=1, L={L}: F/A={mp.nstr(v,14)}  vs -pi^2 L/90 - zeta3/(2pi L^2) = {mp.nstr(-pi**2*L/90 - mp.zeta(3)/(2*pi*L**2),14)}")
