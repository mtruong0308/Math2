"""Independent numerical check of the normalisation of the rectangle argument principle.

bdry(logDeriv f) over the rectangle [z, w] should equal 2*pi*i*(zeros - poles) inside,
with bdry = (int_bottom - int_top) + i*(int_right - int_left) and logDeriv = f'/f.
Derivatives are symbolic (sympy), not hand-written.
"""
import numpy as np, sympy as sp

z0, w0 = complex(-1.5, -1.2), complex(1.7, 0.9)

def bdry(g, z=z0, w=w0, n=200001):
    x1, x2, y1, y2 = z.real, w.real, z.imag, w.imag
    xs = np.linspace(x1, x2, n); ys = np.linspace(y1, y2, n)
    bot = np.trapezoid(g(xs + 1j*y1), xs)
    top = np.trapezoid(g(xs + 1j*y2), xs)
    rig = np.trapezoid(g(x2 + 1j*ys), ys)
    lef = np.trapezoid(g(x1 + 1j*ys), ys)
    return (bot - top) + 1j*(rig - lef)

def inside(p, z=z0, w=w0):
    return z.real < p.real < w.real and z.imag < p.imag < w.imag

t = sp.symbols('t')
cases = [
    ("(t-1/2)^3 (t-i/5)/(t+1)^2", (t-sp.Rational(1,2))**3*(t-sp.I/5)/(t+1)**2,
     [1/2, 1/2, 1/2, 1j/5], [-1, -1]),
    ("1/((t-3/10)^2 (t-2i/5))", 1/((t-sp.Rational(3,10))**2*(t-2*sp.I/5)),
     [], [3/10, 3/10, 2j/5]),
    ("(t+2)(t-1)^2", (t+2)*(t-1)**2, [-2, 1, 1], []),
    ("exp(t)/((t-a)(t-b)) with a,b inside", sp.exp(t)/((t-sp.Rational(1,4))*(t-sp.I/3)),
     [], [1/4, 1j/3]),
    ("(t^2+1)/(t^3 - 1/8)", (t**2+1)/(t**3-sp.Rational(1,8)),
     [1j, -1j], [1/2, sp.Rational(-1,4)+sp.I*sp.sqrt(3)/4, sp.Rational(-1,4)-sp.I*sp.sqrt(3)/4]),
]
print(f"{'f':44s} {'numeric':>22s} {'predicted':>22s}  err")
worst = 0.0
for name, expr, zs, ps in cases:
    fn = sp.lambdify(t, expr, 'numpy')
    dfn = sp.lambdify(t, sp.diff(expr, t), 'numpy')
    val = bdry(lambda s: dfn(s)/fn(s))
    Z = sum(inside(complex(p)) for p in zs)
    P = sum(inside(complex(p)) for p in ps)
    pred = 2*np.pi*1j*(Z-P)
    err = abs(val-pred); worst = max(worst, err)
    print(f"{name:44s} {val.real:+.6f}{val.imag:+.6f}i {pred.real:+.6f}{pred.imag:+.6f}i  {err:.2e}")
print(f"\nworst error over {len(cases)} cases: {worst:.2e}")
