#!/usr/bin/env python3
"""
Acceleration profiles of the moving zeros: A(a) = d^2 s/da^2 along every branch.

With v(s,a) = ds/da = s*zeta(s+1,a)/zeta'(s,a) and s = s(a),

        d^2s/da^2 = (d/ds) v(s,a) * v(s,a) + (d/da) v(s,a),

both partial derivatives taken at fixed s and evaluated by symmetric differences
(h = 1e-6, v itself is analytic).  Writes hurwitz_zeros_acceleration.csv and the
figure hurwitz_zeros_acceleration.png.  Checks the result against a second
difference of Newton-continued zeros at h = 1e-4, away from close encounters.

Usage: python3 hurwitz_zeros_acceleration.py
"""
import csv, os, sys
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import hurwitz_zeros as H

mp.mp.dps = 25
Hh = mp.mpf('1e-6')

def V(s, a):
    f, d = H.hurwitz(s, a, deriv=True)
    return s*H.hurwitz(s+1, a)/d

def accel(s, a):
    v0 = V(s, a)
    dsv = (V(s + Hh, a) - V(s - Hh, a))/(2*Hh)
    dav = (V(s, a + Hh) - V(s, a - Hh))/(2*Hh)
    return dsv*v0 + dav, v0

def load(fn):
    tr = {}
    with open(fn) as fh:
        for r in csv.DictReader(fh):
            tr.setdefault(int(r["track"]), []).append(
                (int(r["frame"]), float(r["a"]), float(r["Re s"]), float(r["Im s"])))
    for i in tr: tr[i].sort()
    return tr

def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--cache", action="store_true", help="reuse hurwitz_zeros_acceleration.csv")
    args = ap.parse_args()
    tr = load(os.path.join(HERE, "hurwitz_zeros_tower.csv"))
    branches = sorted(tr)
    # clearance, to know where the trajectory is unambiguous
    clear = {}
    for k in range(len(tr[branches[0]])):
        pts = {i: complex(tr[i][k][2], tr[i][k][3]) for i in branches if k < len(tr[i])}
        ids = sorted(pts)
        for i in ids:
            clear[(i, k)] = min((abs(pts[i]-pts[j]) for j in ids if j != i), default=9.0)

    rows = []
    acccsv = os.path.join(HERE, "hurwitz_zeros_acceleration.csv")
    if args.cache and os.path.exists(acccsv):
        print("[info] accelerations loaded from hurwitz_zeros_acceleration.csv")
        with open(acccsv) as fh:
            for r in csv.DictReader(fh):
                rows.append((int(r["track"]), int(r["frame"]), float(r["a"]), float(r["Re s"]),
                             float(r["Im s"]), float(r["Re A"]), float(r["Im A"]),
                             float(r["|A|"]), float(r["|v|"]), float(r["clearance"])))
    else:
        for i in branches:
            for (k, a, re, im) in tr[i]:
                A, v = accel(mp.mpc(re, im), mp.mpf(a))
                rows.append((i, k, a, re, im, float(mp.re(A)), float(mp.im(A)), float(abs(A)),
                             float(abs(v)), clear.get((i, k), 0.0)))
    print("[info] acceleration at %d points" % len(rows))

    # check: second difference of Newton-continued zeros at h=1e-4, clearance > 1
    if not args.cache:
        rng = np.random.default_rng(1)
        cand = [j for j, r in enumerate(rows) if r[9] > 1.0]
        pick = rng.choice(len(cand), size=60, replace=False)
        worst, med = 0.0, []
        h = mp.mpf('1e-4')
        for j in pick:
            i, k, a, re, im = rows[cand[j]][0:5]
            s0 = mp.mpc(re, im); a0 = mp.mpf(a)
            sp = H.polish(s0, a0+h); sm = H.polish(s0, a0-h)
            if sp is None or sm is None: continue
            fd = (sp - 2*s0 + sm)/h**2
            ana = mp.mpc(rows[cand[j]][5], rows[cand[j]][6])
            if abs(ana) > 0:
                e = float(abs(fd-ana)/abs(ana)); med.append(e); worst = max(worst, e)
        print("[check] acceleration vs second difference at h=1e-4 (60 zeros, clearance > 1):"
              " median %.1e, worst %.1e" % (float(np.median(med)), worst))
    if not (args.cache and os.path.exists(acccsv)):
      with open(acccsv, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["track", "frame", "a", "Re s", "Im s", "Re A", "Im A", "|A|", "|v|", "clearance"])
        w.writerows(rows)

    R = np.array([[r[2], r[3], r[4], r[5], r[6], r[7], r[8], r[9]] for r in rows])
    print("[info] |A| range: %.2f .. %.1f, median %.2f"
          % (R[:, 5].min(), R[:, 5].max(), float(np.median(R[:, 5]))))
    o = np.argsort(R[:, 5])[::-1]
    print("[info] largest accelerations:")
    for j in o[:4]:
        print("    s = %+8.4f %+9.4f i  a = %.5f   A = %+10.2f %+10.2f i   |A| = %.0f  (clearance %.2f)"
              % (R[j, 1], R[j, 2], R[j, 0], R[j, 3], R[j, 4], R[j, 5], R[j, 7]))

    fig, axs = plt.subplots(2, 2, figsize=(9.2, 12.6), dpi=110)
    ks = [0.50, 0.65, 0.80, 0.95, 1.00]
    cmap = plt.cm.viridis(np.linspace(0.05, 0.90, len(ks)))
    for j, a0 in enumerate(ks):
        sel = np.abs(R[:, 0]-a0) < 1e-6
        if not sel.any(): continue
        S = R[sel][np.argsort(R[sel, 2])]
        axs[0, 0].plot(S[:, 5], S[:, 2], 'o', ms=3.0, color=cmap[j], label=r"$a=%.2f$" % a0)
    axs[0, 0].set_xscale('log'); axs[0, 0].set_xlabel(r"$|\mathrm{d}^2s/\mathrm{d}a^2|$")
    axs[0, 0].set_ylabel(r"$\mathrm{Im}\,s$"); axs[0, 0].set_title("acceleration against height", fontsize=9)
    axs[0, 0].legend(fontsize=7, frameon=False, loc="upper left")
    branch6 = [i for i in branches if len(tr[i]) == 81][:6]
    for j, i in enumerate(branch6):
        p = np.array([[r[2], r[7]] for r in rows if r[0] == i])
        axs[0, 1].plot(p[:, 0], p[:, 1], lw=1.3, color=plt.cm.turbo(j/7.0))
    axs[0, 1].set_xlabel(r"$a$"); axs[0, 1].set_ylabel(r"$|\mathrm{d}^2s/\mathrm{d}a^2|$")
    axs[0, 1].set_title("per-branch acceleration, the six lowest zeros", fontsize=9)
    for j, i in enumerate(branch6):
        p = np.array([[r[2], r[6]] for r in rows if r[0] == i])
        axs[1, 0].plot(p[:, 0], p[:, 1], lw=1.2, color=plt.cm.turbo(j/7.0))
    axs[1, 0].axhline(0, color='0.6', lw=0.7)
    axs[1, 0].set_xlabel(r"$a$"); axs[1, 0].set_ylabel(r"$\mathrm{d}^2\,\mathrm{Im}\,s/\mathrm{d}a^2$")
    axs[1, 0].set_title("vertical acceleration of the same six", fontsize=9)
    axq = axs[1, 1]
    o = np.argsort(R[:, 5])
    sc = axq.scatter(R[o, 1], R[o, 2], c=np.log10(R[o, 5]+1e-3), s=5, cmap='turbo', linewidths=0)
    cb = fig.colorbar(sc, ax=axq, pad=0.02); cb.set_label(r"$\log_{10}|\mathrm{d}^2s/\mathrm{d}a^2|$", fontsize=8)
    cb.ax.tick_params(labelsize=7)
    axq.set_ylim(0, 205); axq.set_xlim(-1.2, 1.2)
    axq.set_xlabel(r"$\mathrm{Re}\,s$"); axq.set_ylabel(r"$\mathrm{Im}\,s$")
    axq.set_title("every zero at every $a$, coloured by acceleration", fontsize=9)
    fig.subplots_adjust(left=0.075, right=0.985, top=0.945, bottom=0.065, wspace=0.27, hspace=0.30)
    fig.savefig(os.path.join(HERE, "hurwitz_zeros_acceleration.png"))
    print("[info] wrote hurwitz_zeros_acceleration.png and .csv")
    for a0 in (0.5, 1.0):
        sel = np.abs(R[:, 0]-a0) < 1e-6
        print("  a=%.2f: median |A| = %.1f, max |A| = %.0f" % (a0, float(np.median(R[sel, 5])), float(R[sel, 5].max())))

if __name__ == "__main__":
    main()
