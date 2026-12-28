import pickle, mpmath as mp
from fractions import Fraction
mp.mp.dps = 110

def cholesky(A):
    n = A.rows
    L = mp.matrix(n, n)
    for i in range(n):
        for j in range(i+1):
            s = A[i, j] - mp.fsum(L[i, k] * L[j, k] for k in range(j))
            if i == j:
                if s <= 0:
                    raise ValueError(f"not pos def at {i}: {s}")
                L[i, j] = mp.sqrt(s)
            else:
                L[i, j] = s / L[j, j]
    return L

def round_frac(x, D):
    # nearest rational with denominator 10^D
    n = int(mp.nint(x * (10**D)))
    return Fraction(n, 10**D)

data = pickle.load(open('matrices_100dps.pkl','rb'))
for Lstr, c_str, D in [('0.5', '1e-8', 12), ('0.8', '2e-16', 20)]:
    A = mp.matrix([[mp.mpf(x) for x in row] for row in data[Lstr]])
    c = mp.mpf(c_str)
    M = A.copy()
    for i in range(16):
        M[i, i] -= c
    L = cholesky(M)
    maxL = max(abs(L[i,j]) for i in range(16) for j in range(16))
    Lf = [[round_frac(L[i,j], D) if j <= i else Fraction(0) for j in range(16)] for i in range(16)]
    # compute B = L L^T + c I in float high precision from exact fractions
    def to_mp(fr): return mp.mpf(fr.numerator) / mp.mpf(fr.denominator)
    eta_actual = mp.mpf(0)
    Bf = [[Fraction(0) for _ in range(16)] for _ in range(16)]
    for i in range(16):
        for j in range(16):
            s = Fraction(0)
            for k in range(16):
                s += Lf[i][k] * Lf[j][k]
            if i == j: s += Fraction(c_str)
            Bf[i][j] = s
            err = abs(A[i,j] - to_mp(s))
            if err > eta_actual: eta_actual = err
    print('L=',Lstr,'c=',c_str,'D=',D,'maxL',mp.nstr(maxL,10))
    print('  eta_actual', mp.nstr(eta_actual,12), '16*eta', mp.nstr(16*eta_actual,12), 'c', c_str)
    # choose eta = 10^{-k} just above eta_actual
    for k in range(1, D+10):
        eta = mp.mpf(10)**(-k)
        if eta > eta_actual * 2 and 16*eta < c:
            pass
    # find simple eta: round up eta_actual to 2 significant digits
    import math
    e = mp.floor(mp.log10(eta_actual))
    eta0 = mp.mpf(10)**(e+1)
    print('  eta0', mp.nstr(eta0,10), '16*eta0<c?', 16*eta0 < c)
    # save data to python file with fractions as strings
    with open(f'cert_{Lstr.replace(".","_")}.txt','w') as f:
        f.write(f'# L={Lstr} c={c_str} eta={mp.nstr(eta0,10)} D={D}\n')
        for i in range(16):
            row = [f'{Lf[i][j].numerator}/{Lf[i][j].denominator}' for j in range(16)]
            f.write(' '.join(row)+'\n')
    # also save json-ish
    pickle.dump({'L':Lf,'c':Fraction(c_str),'eta':Fraction(mp.nstr(eta0,20)) if False else eta0,'D':D}, open(f'cert_{Lstr.replace(".","_")}.pkl','wb'))
