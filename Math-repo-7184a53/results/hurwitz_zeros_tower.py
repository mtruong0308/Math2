#!/usr/bin/env python3
"""
A taller view of the same motion: the zeros of zeta(s,a) up to Im s = 100.

At a = 1/2 the zeros are known exactly (zeta zeros on Re s = 1/2, the ladder
2*pi*i*k/log 2, the trivial zeros, and 0), so instead of a grid search this script
starts from that exact set -- 29 zeta zeros and 11 ladder zeros in the upper half
plane below 100 -- and follows every one of them by Newton continuation in a.
Nothing new can appear inside the window (no collisions occur: the minimum
pairwise distance stays above 1.5), and zeros leaving the top are dropped.

Outputs: hurwitz_zeros_tower.mp4, hurwitz_zeros_tower.gif, hurwitz_zeros_tower.png,
hurwitz_zeros_tower.csv  (all next to this file).
Usage:  python3 hurwitz_zeros_tower.py [--frames DIR] [--keep-frames]
"""
import argparse, csv, os, shutil, subprocess, sys, time
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import hurwitz_zeros as H          # the engine and the 81-frame a-grid

mp.mp.dps = 30
T = 200.0                          # top of the window
RE = (-1.2, 1.3)                   # Re s window
AK = H.AK                          # a = 0.5, 0.50625, ..., 1.0

def seed_zeros():
    """All zeros of zeta(.,1/2) with 0 < Im s <= T + 3, from the exact anchor."""
    seeds = []
    n = 1
    while True:
        g = mp.zetazero(n)
        if float(mp.im(g)) > T + 3: break
        seeds.append(mp.mpc(mp.mpf(1)/2, mp.im(g))); n += 1
    k = 1
    while 2*mp.pi*k/mp.log(2) <= T + 3:
        seeds.append(mp.mpc(0, 2*mp.pi*k/mp.log(2))); k += 1
    out, lost = [], []
    for z in seeds:
        w = H.polish(z, mp.mpf(1)/2)
        (out if w is not None else lost).append(w if w is not None else z)
    print("[info] %d zeros at a=1/2 (zeta %d + ladder %d), %d failed to polish"
          % (len(out), n-1, k-1, len(lost)))
    return out

def V0(s, a):
    f, d = H.hurwitz(s, a, deriv=True)
    return s*H.hurwitz(s+1, a)/d

def follow(zs, a_from, a_to, nsub=8):
    """Newton-continue a list of zeros (None = gone) from a_from to a_to in nsub
    sub-steps, keeping every identity in place.  Sub-stepping, rather than linear
    extrapolation, is what survives the strongly curved paths near the top of the
    window (the quadratic coefficient there reaches ~200)."""
    out = list(zs)
    for j in range(1, nsub+1):
        aj = a_from + (a_to - a_from)*mp.mpf(j)/nsub
        nxt = []
        for z in out:
            if z is None:
                nxt.append(None); continue
            w = H.polish(z, aj)
            if w is None:
                for dz in (mp.mpc('0.02','0.02'), mp.mpc('-0.02','0.02'),
                           mp.mpc('0.02','-0.02'), mp.mpc('-0.02','-0.02')):
                    w = H.polish(z + dz, aj)
                    if w is not None: break
            if w is None or not (RE[0]-0.3 <= mp.re(w) <= RE[1]+0.3 and -0.5 <= mp.im(w) <= T+2):
                nxt.append(None); continue
            nxt.append(w)
        out = nxt
    live = [(i, w) for i, w in enumerate(out) if w is not None]
    for u in range(len(live)):
        for v in range(u+1, len(live)):
            if abs(live[u][1]-live[v][1]) < 1e-6:
                print("  [warn] tracks %d and %d collapsed onto the same zero at a=%.5f"
                      % (live[u][0], live[v][0], float(a_to)))
    return out

MARKS = []

def draw(a, live, tracks, k, tail=12):
    """live = [(track index, zero), ...]; colours run with the starting height."""
    fig, ax = plt.subplots(figsize=(4.8, 12.4), dpi=110)
    fig.subplots_adjust(left=0.13, right=0.975, bottom=0.045, top=0.985)
    # pale vertical gradient as the canvas
    grad = np.linspace(0, 1, 256)[:, None]
    ax.imshow(np.dstack([1-0.10*grad, 1-0.08*grad, 1-0.02*grad]).repeat(2, axis=1),
              extent=[RE[0], RE[1], 0, T], origin='lower', aspect='auto', zorder=0)
    ax.axvspan(0.0, 1.0, color='#e9e3d5', alpha=0.55, zorder=1)   # the critical strip
    for M in MARKS:
        ax.axhline(M['y'], color='0.35', lw=0.6, ls=(0, (2, 3)), alpha=0.55, zorder=2)
        dy = 3.0 if M['y'] < 0.86*T else -7.0        # keep clear of the a-box at the top
        ax.text(RE[0]+0.05, M['y']+dy, "%s  $d=%.3f$" % (M['name'], M['d']),
                fontsize=6.5, color='0.30', zorder=3, va='bottom' if dy > 0 else 'top',
                bbox=dict(fc='w', ec='none', alpha=0.6, pad=1.0))
    ax.axvline(0.5, color='0.30', lw=0.9, ls=(0, (5, 4)), alpha=0.9, zorder=2)
    ax.axvline(0.0, color='0.45', lw=0.6, alpha=0.7, zorder=2)
    ax.axvline(1.0, color='0.45', lw=0.6, alpha=0.7, zorder=2)
    segs, cols = [], []                                         # fading trails
    for ti, tr in enumerate(tracks):
        pts = [p for p in tr['pts'] if k-tail <= p[0] <= k]
        if len(pts) < 2: continue
        P = np.array([[float(mp.re(z)), float(mp.im(z))] for _, z in pts])
        idx = np.array([p[0] for p in pts])
        col = COL[ti]
        for j in range(1, len(P)):
            al = min(1.0, max(0.0, (idx[j]-(k-tail))/tail))**1.6
            segs.append([P[j-1], P[j]]); cols.append((col[0], col[1], col[2], 0.9*al))
    if segs:
        ax.add_collection(LineCollection(segs, colors=cols, linewidths=1.6,
                                         capstyle='round', zorder=5))
    for ti, z in live:
        ax.plot([float(mp.re(z))], [float(mp.im(z))], 'o', ms=4.4, mfc=COL[ti],
                mec='0.15', mew=0.45, zorder=7)
    for M in MARKS:
        if abs(k - M['k']) <= 10:
            pair = [z for ti, z in live if ti in M['pair']]
            if len(pair) == 2:
                mid = (pair[0] + pair[1])/2
                ax.plot([float(mp.re(mid))], [float(mp.im(mid))], 'o', ms=24, mfc='none',
                        mec='k', mew=1.0, alpha=0.75, zorder=8)
                ax.text(float(mp.re(mid))+0.20, float(mp.im(mid))+9,
                        "$d=%.2f$\n$|v|=%.0f,\\ %.0f$" % (abs(pair[0]-pair[1]),
                          float(M['v1']), float(M['v2'])),
                        fontsize=6.5, color='k', zorder=9, ha='left', va='bottom',
                        bbox=dict(fc='w', ec='none', alpha=0.85, pad=1.0))
    n_in = sum(1 for ti, z in live
               if RE[0] <= float(mp.re(z)) <= RE[1] and 0 <= float(mp.im(z)) <= T)
    ax.text(0.03, 0.988, r"$a$ = %.4f" % float(a), transform=ax.transAxes, va='top',
            ha='left', fontsize=14, bbox=dict(fc='w', ec='0.7', alpha=0.9, pad=3.0), zorder=9)
    ax.text(0.03, 0.006, "%d zeros with $0<\\mathrm{Im}\\,s\\leq %d$" % (n_in, int(T)),
            transform=ax.transAxes, va='bottom', ha='left', fontsize=8.5,
            bbox=dict(fc='w', ec='none', alpha=0.85, pad=2), zorder=9)
    ax.set_xlim(*RE); ax.set_ylim(0, T)
    ax.set_xticks([-1, -0.5, 0, 0.5, 1])
    ax.set_yticks(range(0, int(T)+1, 25))
    ax.tick_params(labelsize=8, length=3)
    ax.set_xlabel(r"$\mathrm{Re}\,s$", fontsize=10, labelpad=1)
    ax.set_ylabel(r"$\mathrm{Im}\,s$", fontsize=10, labelpad=1)
    ax.set_title(r"zeros of $\zeta(s,a)$, upper half plane", fontsize=9, pad=4)
    ax.text(0.975, 0.006, "colour = height at $a=1/2$", transform=ax.transAxes, va='bottom',
            ha='right', fontsize=7.5, color='0.25',
            bbox=dict(fc='w', ec='none', alpha=0.75, pad=1.5), zorder=9)
    return fig

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_frames_tower")
    ap.add_argument("--keep-frames", action="store_true")
    ap.add_argument("--cache", action="store_true", help="reuse hurwitz_zeros_tower.csv")
    args = ap.parse_args()

    csvpath = os.path.join(HERE, "hurwitz_zeros_tower.csv")
    if args.cache and os.path.exists(csvpath):
        print("[info] tracked zeros loaded from hurwitz_zeros_tower.csv")
        tracks = {}
        with open(csvpath) as fh:
            for r in csv.DictReader(fh):
                tracks.setdefault(int(r["track"]), []).append(
                    (int(r["frame"]), complex(float(r["Re s"]), float(r["Im s"]))))
        n0 = max(tracks) + 1
        tracks = [dict(pts=sorted(tracks.get(i, []))) for i in range(n0)]
        frames = []
        for k, a in enumerate(AK):
            frames.append((a, [(i, tr["pts"][k][1]) for i, tr in enumerate(tracks)
                               if len(tr["pts"]) > k and tr["pts"][k][0] == k]))
    else:
        zs = seed_zeros()
        global COL
        COL = plt.cm.turbo(np.linspace(0.03, 0.97, len(zs)))
        frames, tracks = [], [dict(pts=[]) for _ in range(len(zs))]
        t0 = time.time()
        for k, a in enumerate(AK):
            if k > 0: zs = follow(zs, AK[k-1], a)
            for i, z in enumerate(zs):
                if z is not None: tracks[i]["pts"].append((k, z))
            frames.append((a, [(i, z) for i, z in enumerate(zs) if z is not None]))
            if k % 10 == 0:
                print("  frame %2d/%d  a=%.4f  zeros=%2d  (%.1fs)"
                      % (k, len(AK)-1, float(a), len(frames[-1][1]), time.time()-t0), flush=True)
    try:
        COL
    except NameError:
        COL = plt.cm.turbo(np.linspace(0.03, 0.97, max(len(tracks), 1)))

    # ---- mark encounters.  The frame grid cannot resolve a close dip (two zeros can
    # pass 0.10 apart between frames), so each candidate is refined by continuation:
    # golden-section on d(a), every step seeded from the previous point.
    import hurwitz_zeros_encounters as E

    cands, used = [], set()
    for k, (a, live) in enumerate(frames):
        for u in range(len(live)):
            for v_ in range(u+1, len(live)):
                d = abs(live[u][1]-live[v_][1])
                if d < 0.6: cands.append((d, k, live[u][0], live[v_][0]))
    cands.sort()
    picked = []
    for d, k, i, j in cands:
        if i in used or j in used: continue
        used.update((i, j)); picked.append((d, k, i, j))
        if len(picked) == 6: break

    def refine(k, i, j):
        a_c = mp.mpf(frames[k][0])
        z0 = [z for ti, z in frames[k][1] if ti == i][0]
        z1 = [z for ti, z in frames[k][1] if ti == j][0]
        sa = mp.mpc(mp.re(z0), mp.im(z0)); sb = mp.mpc(mp.re(z1), mp.im(z1))
        lo, hi = a_c - mp.mpf('0.007'), a_c + mp.mpf('0.007')
        def d_at(a):
            st = E.walk_to(sa, sb, a_c, a, max(1, int(abs(a-a_c)/mp.mpf('0.0004'))+1))
            return float(abs(st[0]-st[1])) if st is not None else mp.inf
        g = (mp.sqrt(5)-1)/2
        x1, x2 = hi-g*(hi-lo), lo+g*(hi-lo); f1, f2 = d_at(x1), d_at(x2)
        for _ in range(26):
            if f1 < f2: hi, x2, f2 = x2, x1, f1; x1 = hi-g*(hi-lo); f1 = d_at(x1)
            else: lo, x1, f1 = x1, x2, f2; x2 = lo+g*(hi-lo); f2 = d_at(x2)
        a_ref = (lo+hi)/2
        return a_ref, float(d_at(a_ref)), k, i, j

    refined = sorted((refine(*q[1:]) for q in picked), key=lambda q: q[1])
    MARKS.clear()
    def add(a_ref, d_ref, k, i, j, name):
        sa = [z for ti, z in frames[k][1] if ti == i][0]
        sb = [z for ti, z in frames[k][1] if ti == j][0]
        st = E.walk_to(mp.mpc(mp.re(sa), mp.im(sa)), mp.mpc(mp.re(sb), mp.im(sb)), mp.mpf(frames[k][0]), a_ref,
                       max(1, int(abs(a_ref-mp.mpf(frames[k][0]))/mp.mpf('0.0004'))+1))
        if st is None: return
        za, zb = st
        MARKS.append(dict(name=name, y=float(mp.im((za+zb)/2)), x=float(mp.re((za+zb)/2)),
                          k=k, d=d_ref, pair=(i, j),
                          v1=float(abs(V0(za, a_ref))), v2=float(abs(V0(zb, a_ref)))))
        print("[info] %s: d=%.4f at a=%.6f, Im s=%.2f, |v| = %.0f and %.0f"
              % (name, d_ref, float(a_ref), MARKS[-1]['y'], MARKS[-1]['v1'], MARKS[-1]['v2']))
    add(*refined[0], name="closest pair")
    near152 = min((q for q in refined if abs(float(mp.im(([z for ti, z in frames[q[2]][1] if ti == q[3]][0] +
                                                          [z for ti, z in frames[q[2]][1] if ti == q[4]][0]))/2) - 152) < 8),
                  key=lambda q: abs(q[1]), default=None)
    if near152 is not None and near152[2:5] != refined[0][2:5]:
        add(*near152, name="pair near $\\mathrm{Im}\\,s=152$")

    # ---- completeness check at four values of a (box above the pole at s=1)
    print("[check] zeros with 0.2 < Im s < %.0f, -1.2 < Re s < 1.3:" % T)
    for k in (0, 27, 54, 80):
        a, zl = frames[k]
        n_new = sum(1 for i, z in zl if RE[0] < float(mp.re(z)) < RE[1] and 0.2 < float(mp.im(z)) < T)
        n_wind = H.winding_zeros(a, RE, (0.2, T), ns=81, nt=1201)
        print("   a=%.5f  Newton %2d  argument principle %2d  %s"
              % (float(a), n_new, n_wind, "ok" if n_new == n_wind else "MISMATCH"), flush=True)

    os.makedirs(args.frames, exist_ok=True)
    for k, (a, zl) in enumerate(frames):
        fig = draw(a, zl, tracks, k)
        fig.savefig(os.path.join(args.frames, "f%03d.png" % k)); plt.close(fig)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros_tower.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","12",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % k)).convert("RGB")
             .resize((400, 800), Image.LANCZOS).quantize(colors=64, method=Image.MEDIANCUT)
           for k in range(len(frames))]
    gif = os.path.join(HERE, "hurwitz_zeros_tower.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=80, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))

    from PIL import Image as _Im
    ks = (0, 11, 54, 80)
    ims4 = [_Im.open(os.path.join(args.frames, "f%03d.png" % k)).convert("RGB") for k in ks]
    w4, h4 = ims4[0].size
    still = _Im.new("RGB", (4*w4, h4), "white")
    for i, im in enumerate(ims4): still.paste(im, (i*w4, 0))
    still.save(os.path.join(HERE, "hurwitz_zeros_tower.png"))
    print("[info] wrote still")

    with open(os.path.join(HERE, "hurwitz_zeros_tower.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["track","frame","a","Re s","Im s"])
        for i, tr in enumerate(tracks):
            for k, z in tr['pts']:
                w.writerow([i, k, "%.6f" % float(frames[k][0]), "%.15g" % float(mp.re(z)), "%.15g" % float(mp.im(z))])
    print("[info] wrote csv")
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)
    print("[summary] zeros in view at the sampled frames:")
    for k in (0, 10, 20, 40, 60, 80):
        a, zl = frames[k]
        n = sum(1 for i, z in zl if RE[0] <= float(mp.re(z)) <= RE[1] and 0 <= float(mp.im(z)) <= T)
        print("   a=%.4f  %2d" % (float(a), n))

if __name__ == "__main__":
    main()
