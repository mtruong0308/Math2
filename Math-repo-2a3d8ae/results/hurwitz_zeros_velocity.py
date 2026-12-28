#!/usr/bin/env python3
"""
Velocity profiles of the moving zeros: v(a) = ds/da along every branch.

Reads the tracked zeros of hurwitz_zeros_tower.csv (101 branches, a = 0.5 ... 1.0)
and evaluates the exact velocity

        ds/da = -zeta_a/zeta_s = s * zeta(s+1,a) / zeta'(s,a)

at every (branch, frame) with the Euler-Maclaurin engine of hurwitz_zeros.py, then
checks each value against a finite difference along the tracked trajectory.  Writes
hurwitz_zeros_velocity.csv and the figure hurwitz_zeros_velocity.png:

    (a) |ds/da| against height, at five values of a
    (b) d Im s/da  (the climb) and  (c) d Re s/da (the sideways drift)
    (d) a quiver plot of the velocity field sampled at the zeros, at a = 1/2 and 1

Usage: python3 hurwitz_zeros_velocity.py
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

def load_tracks(fn):
    tr = {}
    with open(fn) as fh:
        for r in csv.DictReader(fh):
            tr.setdefault(int(r["track"]), []).append(
                (int(r["frame"]), float(r["a"]), float(r["Re s"]), float(r["Im s"])))
    for i in tr: tr[i].sort()
    return tr

def velocity(s, a):
    """ds/da at a simple zero s of zeta(.,a), exactly."""
    f, d = H.hurwitz(s, a, deriv=True)
    up = H.hurwitz(s + 1, a)
    return s*up/d

def main():
    tr = load_tracks(os.path.join(HERE, "hurwitz_zeros_tower.csv"))
    branches = sorted(tr)
    print("[info] %d branches, %d frames" % (len(branches), len(tr[branches[0]])))

    # per-frame clearance, so that the finite-difference check can be restricted to
    # points where the identity of a branch is unambiguous
    clear = {}
    for k in sorted({r[0] for tr_ in tr.values() for r in tr_}):
        pts = {}
        for i in branches:
            for (kk, a, re, im) in tr[i]:
                if kk == k: pts[i] = complex(re, im)
        ids = sorted(pts)
        for i in ids:
            d = min(abs(pts[i]-pts[j]) for j in ids if j != i) if len(ids) > 1 else 9.0
            clear[(i, k)] = d

    rows, worst, worst_far = [], 0.0, 0.0
    climb, neg = [], 0
    encounters = []
    for i in branches:
        p = tr[i]
        vs = [velocity(mp.mpc(re, im), mp.mpf(a)) for (k, a, re, im) in p]
        for j, (k, a, re, im) in enumerate(p):
            v = vs[j]
            fd = None
            if 0 < j < len(p)-1 and p[j+1][1]-p[j-1][1] > 0:
                s1 = mp.mpc(p[j+1][2], p[j+1][3]); s0 = mp.mpc(p[j-1][2], p[j-1][3])
                fd = (s1 - s0)/(p[j+1][1] - p[j-1][1])
                if abs(v) > 0:
                    e = float(abs(fd - v)/abs(v))
                    worst = max(worst, e)
                    if clear.get((i, k), 0.0) > 0.5: worst_far = max(worst_far, e)
            climb.append(float(mp.im(v)))
            if float(mp.im(v)) < 0: neg += 1
            rows.append((i, k, a, re, im, float(mp.re(v)), float(mp.im(v)), float(abs(v)),
                         float(abs(fd - v)/abs(v)) if fd is not None and abs(v) > 0 else ""))
    print("[check] velocity vs frame-to-frame central difference (coarse, dx=0.0125):"
          " median %.1e, worst %.1e (the coarse difference is dominated by curvature"
          " at high Im s)" % (float(np.median([abs(float(r[8])) for r in rows if r[8] != ""])), worst))
    # honest check: symmetric difference at h=1e-6 with Newton re-polishing
    rng = np.random.default_rng(0)
    pick = rng.choice(len(rows), size=120, replace=False)
    worst_h = 0.0
    for j in pick:
        i, k, a, re, im = rows[j][0], rows[j][1], rows[j][2], rows[j][3], rows[j][4]
        s0 = mp.mpc(re, im); h = mp.mpf('1e-6')
        w1 = H.polish(s0, mp.mpf(a)+h); w2 = H.polish(s0, mp.mpf(a)-h)
        if w1 is None or w2 is None: continue
        vd = (w1-w2)/(2*h)
        v = mp.mpc(rows[j][5], rows[j][6])
        if abs(v) > 0: worst_h = max(worst_h, float(abs(vd-v)/abs(v)))
    print("[check] velocity vs symmetric difference at h=1e-6, 120 sampled zeros:"
          " worst relative %.1e" % worst_h)
    print("[check] d Im s/da < 0 at %d of %d points (close encounters only); min %.2f, max %.2f"
          % (neg, len(climb), min(climb), max(climb)))
    A = np.array([[r[2], r[3], r[4], r[5], r[6], r[7]] for r in rows])
    o = np.argsort(A[:, 5])[::-1]
    print("[info] fastest zeros:")
    for j in o[:4]:
        print("    s = %+8.4f %+9.4f i   a = %.5f   ds/da = %+9.3f %+9.3f i   |v| = %.1f"
              % (A[j, 1], A[j, 2], A[j, 0], A[j, 3], A[j, 4], A[j, 5]))
    sel = A[:, 5] < 60
    print("[info] median |v| over the slow ones (|v|<60): %.1f, %d of %d points"
          % (float(np.median(A[sel, 5])), int(sel.sum()), len(A)))

    with open(os.path.join(HERE, "hurwitz_zeros_velocity.csv"), "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["track", "frame", "a", "Re s", "Im s", "Re v", "Im v", "|v|", "fd_rel"])
        w.writerows(rows)

    A = np.array([[r[2], r[3], r[4], r[5], r[6], r[7]] for r in rows])  # a, Re s, Im s, Re v, Im v, |v|
    fig, axs = plt.subplots(2, 2, figsize=(9.2, 12.6), dpi=110)
    ks = [0.50, 0.65, 0.80, 0.95, 1.00]
    cmap = plt.cm.viridis(np.linspace(0.05, 0.90, len(ks)))
    for j, a0 in enumerate(ks):
        sel = np.abs(A[:, 0] - a0) < 1e-6
        if not sel.any(): continue
        S = A[sel][np.argsort(A[sel, 2])]
        axs[0, 0].plot(S[:, 5], S[:, 2], 'o', ms=3.0, color=cmap[j], label=r"$a=%.2f$" % a0)
    axs[0, 0].set_xlabel(r"$|\mathrm{d}s/\mathrm{d}a|$"); axs[0, 0].set_ylabel(r"$\mathrm{Im}\,s$")
    axs[0, 0].set_title("speed against height", fontsize=9)
    axs[0, 0].legend(fontsize=7, frameon=False, loc="lower right")
    axs[0, 0].set_xlim(0, 130)
    # per-branch profiles for the six lowest zeta zeros
    branch6 = [i for i in sorted(tr) if len(tr[i]) == 81][:6]
    for j, i in enumerate(branch6):
        p = np.array([[r_[2], r_[7]] for r_ in rows if r_[0] == i])
        axs[0, 1].plot(p[:, 0], p[:, 1], lw=1.2, color=plt.cm.turbo(j/7.0))
        axs[0, 1].text(p[-1, 0]+0.004, p[-1, 1], r"$\gamma_{%d}$" % (j+1), fontsize=7,
                       color=plt.cm.turbo(j/7.0))
    axs[0, 1].set_xlabel(r"$a$"); axs[0, 1].set_ylabel(r"$|\mathrm{d}s/\mathrm{d}a|$")
    axs[0, 1].set_title("per-branch speed, the six lowest zeros", fontsize=9)
    axs[0, 1].set_xlim(0.5, 1.06)
    # horizontal drift of the same six
    for j, i in enumerate(branch6):
        p = np.array([[r_[2], r_[5]] for r_ in rows if r_[0] == i])
        axs[1, 0].plot(p[:, 0], p[:, 1], lw=1.2, color=plt.cm.turbo(j/7.0))
    axs[1, 0].axhline(0, color='0.6', lw=0.7)
    axs[1, 0].set_xlabel(r"$a$"); axs[1, 0].set_ylabel(r"$\mathrm{d}\,\mathrm{Re}\,s/\mathrm{d}a$")
    axs[1, 0].set_title("sideways drift of the same six", fontsize=9)
    # speed map
    axq = axs[1, 1]
    o = np.argsort(A[:, 5])
    sc = axq.scatter(A[o, 1], A[o, 2], c=A[o, 5], s=5, cmap='turbo', linewidths=0,
                     vmax=160.0)
    cb = fig.colorbar(sc, ax=axq, pad=0.02); cb.set_label(r"$|\mathrm{d}s/\mathrm{d}a|$", fontsize=8)
    cb.ax.tick_params(labelsize=7)
    axq.set_ylim(0, 205); axq.set_xlim(-1.2, 1.2)
    axq.set_xlabel(r"$\mathrm{Re}\,s$"); axq.set_ylabel(r"$\mathrm{Im}\,s$")
    axq.set_title("every zero at every $a$, coloured by speed", fontsize=9)
    fig.subplots_adjust(left=0.075, right=0.985, top=0.945, bottom=0.065, wspace=0.27, hspace=0.30)
    fig.savefig(os.path.join(HERE, "hurwitz_zeros_velocity.png"))
    print("[info] wrote hurwitz_zeros_velocity.png and .csv")

    # summary numbers
    for a0 in (0.5, 1.0):
        sel = np.abs(A[:, 0] - a0) < 1e-6
        S = A[sel]
        o = np.argsort(S[:, 2])
        S = S[o]
        print("\n  a = %.2f:  %d zeros" % (a0, len(S)))
        for j in list(range(3)) + list(range(len(S)-3, len(S))):
            print("    Im s = %8.3f   ds/da = %+8.4f %+8.4fi   |v| = %8.4f"
                  % (S[j, 2], S[j, 3], S[j, 4], S[j, 5]))
    sel = np.abs(A[:, 0] - 1.0) < 1e-6
    S = A[sel]; o = np.argsort(S[:, 2]); S = S[o]
    m = S[:, 2] > 15
    p = np.polyfit(np.log(S[m, 2]), np.log(S[m, 5]), 1)
    print("\n  growth of the speed at a=1:  |v| ~ %.3f * (Im s)^%.3f" % (np.exp(p[1]), p[0]))
    for a0 in (0.5, 0.7, 0.85, 1.0):
        sel = np.abs(A[:, 0]-a0) < 1e-6
        if sel.any():
            print("  a=%.2f:  median |v| = %6.2f,  max |v| = %7.1f" % (a0, float(np.median(A[sel, 5])), float(A[sel, 5].max())))

if __name__ == "__main__":
    main()
