#!/usr/bin/env python3
"""
A 3D zoom on the encounter at Im s ~ 152: the zeros as curves in (Re s, Im s, a).

The two branches that pass within d = 0.164 are drawn in blue and red through the
parameter a; every other zero that shares that slice of height (147 < Im s < 158) is
drawn in grey, so the passing pair can be seen against its neighbours.  The camera
rotates while the markers climb, and the vertical stems drop to the floor plane
(a = a_min) to make the depth readable.

Branches are continued on a fine a-grid (Newton, seeded from the previous point), starting
from the positions recorded in hurwitz_zeros_tower.csv.

Outputs: hurwitz_zeros_encounter3d.mp4, .gif, .png, .csv
Usage:   python3 hurwitz_zeros_encounter3d.py [--frames DIR] [--keep-frames]
"""
import argparse, csv, math, os, shutil, subprocess, sys
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from mpl_toolkits.mplot3d import Axes3D  # noqa: F401

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import hurwitz_zeros as H

mp.mp.dps = 25
A_LO, A_HI, NFR = mp.mpf('0.560'), mp.mpf('0.578'), 120
IM_LO, IM_HI = 147.0, 158.0          # which neighbours to keep
PAIR_IM = 152.0

def polish(s, a, it=40):
    for _ in range(it):
        f, d = H.hurwitz(s, a, deriv=True)
        if d == 0: return None
        st = f/d; s -= st
        if abs(st) < mp.mpf('1e-22'): break
    (f, _), sc = H.hurwitz(s, a, deriv=True, scale=True)
    return s if abs(f) <= mp.mpf('1e-15')*sc else None

def seeds_from_csv():
    """Zeros at the csv frame nearest A_LO, with 144 < Im s < 162."""
    rows = {}
    with open(os.path.join(HERE, "hurwitz_zeros_tower.csv")) as fh:
        for r in csv.DictReader(fh):
            rows.setdefault(int(r["track"]), []).append(
                (int(r["frame"]), float(r["a"]), float(r["Re s"]), float(r["Im s"])))
    out = []
    for i, p in rows.items():
        p.sort()
        j = min(range(len(p)), key=lambda k: abs(p[k][1]-float(A_LO)))
        k, a, re, im = p[j]
        if 144 < im < 162: out.append((i, mp.mpf(repr(a)), mp.mpc(re, im)))
    return out

def walk(z, a0, aa, nsub_per=4):
    """Continue one zero from a0 through the list aa (monotone), seeded step by step."""
    out, A = [], z; cur = a0
    for a in aa:
        n = max(1, int(abs(a-cur)/mp.mpf('0.0004'))+1)
        A0 = A
        for t in range(1, n+1):
            A = polish(A0 if t == 1 else A, cur + (a-cur)*mp.mpf(t)/n)
            if A is None: return out + [None]
        out.append(A); cur = a
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_3d")
    ap.add_argument("--keep-frames", action="store_true")
    args = ap.parse_args()

    ak = [A_LO + (A_HI-A_LO)*mp.mpf(j)/NFR for j in range(NFR+1)]
    tracks = []
    for i, a0, z0 in seeds_from_csv():
        zs = walk(z0, a0, ak)
        if any(z is None for z in zs):
            zs = [z if z is not None else None for z in zs]
        ok = [z for z in zs if z is not None]
        if len(ok) < len(zs)//2: continue
        X = np.array([float(mp.re(z)) if z is not None else np.nan for z in zs])
        Y = np.array([float(mp.im(z)) if z is not None else np.nan for z in zs])
        tracks.append(dict(id=i, X=X, Y=Y, n=len(ok)))
    print("[info] %d branches followed" % len(tracks))

    # the two branches that meet: the pair closest to (0.53, 152.09) at the meeting
    kk = int(np.argmin([abs(float(mp.im(z)) - PAIR_IM) for z in
                        [mp.mpc(0, PAIR_IM)]] )) if False else 61
    def at_pair(T):
        best = (9, None)
        for j in range(len(ak)):
            if not np.isnan(T["Y"][j]):
                d = abs(np.hypot(T["X"][j]-0.53, T["Y"][j]-PAIR_IM))
                if d < best[0]: best = (d, j)
        return best
    mids = sorted(tracks, key=lambda T: min(np.hypot(T["X"]-0.53, T["Y"]-PAIR_IM)))
    # pick the two branches that come closest to each other near the middle frames
    best = (9, None, None)
    for u in range(len(tracks)):
        for v in range(u+1, len(tracks)):
            A_, B_ = tracks[u], tracks[v]
            d = np.hypot(A_["X"]-B_["X"], A_["Y"]-B_["Y"])
            j = int(np.nanargmin(d))
            if d[j] < best[0]: best = (float(d[j]), u, v)
    dmin, iu, iv = best
    print("[info] pair: tracks %d and %d, min distance %.4f (3D grid)"
          % (tracks[iu]["id"], tracks[iv]["id"], dmin))

    # floor projection, for the (Re, Im) plane at a = A_LO
    zsc = lambda a: (a - A_LO)/(A_HI - A_LO)*3.0
    Z = np.array([float(zsc(a)) for a in ak])

    with open(os.path.join(HERE, "hurwitz_zeros_encounter3d.csv"), "w", newline="") as fh:
        w = csv.writer(fh); w.writerow(["track", "frame", "a", "Re s", "Im s", "role"])
        for q, T in enumerate(tracks):
            role = "A" if q == iu else ("B" if q == iv else "neighbour")
            for j in range(len(ak)):
                if np.isnan(T["X"][j]): continue
                w.writerow([T["id"], j, "%.6f" % float(ak[j]), "%.10g" % T["X"][j],
                            "%.10g" % T["Y"][j], role])
    print("[info] wrote hurwitz_zeros_encounter3d.csv")

    fig = plt.figure(figsize=(9.0, 8.6), dpi=100)
    ax = fig.add_subplot(111, projection='3d')
    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.07, top=0.90)
    ax.set_box_aspect((1.7, 2.4, 4.1))
    ax.set_xlabel(r"$\mathrm{Re}\,s$", fontsize=9, labelpad=10)
    ax.set_ylabel(r"$a$", fontsize=9, labelpad=10)
    ax.set_zlabel(r"$\mathrm{Im}\,s$", fontsize=9, labelpad=8)
    ax.tick_params(labelsize=7, pad=1)
    ax.set_xlim(-0.40, 1.10); ax.set_ylim(0, 3.0); ax.set_zlim(IM_LO, IM_HI)
    ax.set_yticks([0, 1.5, 3.0]); ax.set_yticklabels(["%.3f" % float(A_LO), "%.3f" % float((A_LO+A_HI)/2),
                                                     "%.3f" % float(A_HI)])
    ax.set_zticks([150, 152, 154])
    # paint the walls and floor lightly
    ax.xaxis.pane.set_facecolor((0.97, 0.96, 0.93, 1.0))
    ax.yaxis.pane.set_facecolor((0.97, 0.96, 0.93, 1.0))
    ax.zaxis.pane.set_facecolor((1.0, 1.0, 1.0, 0.0))
    fig.suptitle("3D zoom on the encounter at $\\mathrm{Im}\\,s\\approx152$:  "
                 "$\\mathrm{Im}\\,s$ vertical, the parameter $a$ horizontal",
                 fontsize=11, y=0.955)
    sub = fig.text(0.5, 0.915, "", ha='center', fontsize=9, color='0.3')

    # static: neighbours (thin grey), pair (blue / red), floor traces
    for q, T in enumerate(tracks):
        if q in (iu, iv): continue
        ax.plot(T["X"], Z, T["Y"], color='0.30', lw=1.3, alpha=0.75, zorder=2)
        ax.plot(T["X"], Z, np.full_like(Z, IM_LO), color='0.55', lw=0.7, alpha=0.5, zorder=1)
    colA, colB = plt.cm.turbo(0.12), plt.cm.turbo(0.86)
    for q, col in ((iu, colA), (iv, colB)):
        T = tracks[q]
        ax.plot(T["X"], Z, T["Y"], color=col, lw=2.2, zorder=5)
        for jj in range(0, len(ak), max(1, len(ak)//12)):
            ax.scatter([T["X"][jj]], [Z[jj]], [T["Y"][jj]], s=9, color=col,
                       edgecolors='w', linewidths=0.25, depthshade=False, zorder=6)
        ax.plot(T["X"], Z, np.full_like(Z, IM_LO), color=col, lw=0.8, alpha=0.45, zorder=1)
    # mark the closest approach
    TA, TB = tracks[iu], tracks[iv]
    dd = np.hypot(TA["X"]-TB["X"], TA["Y"]-TB["Y"])
    jm = int(np.nanargmin(dd))
    ax.scatter([(TA["X"][jm]+TB["X"][jm])/2], [Z[jm]], [(TA["Y"][jm]+TB["Y"][jm])/2],
               s=90, facecolors='none', edgecolors='k', linewidths=1.2, zorder=8)

    dots = []
    for _ in range(2):
        dots.append(ax.scatter([0], [0], [0], s=80, c='k', zorder=9))
    stems = [ax.plot([0, 0], [0, 0], [0, 0], ls=':', lw=1.0, color='0.3', zorder=3)[0] for _ in range(2)]
    link = ax.plot([0, 0], [0, 0], [0, 0], ls='--', lw=1.1, color='k', zorder=7)[0]
    xs = [-0.40, 1.10, 1.10, -0.40, -0.40]
    zs_ = [IM_LO, IM_LO, IM_HI, IM_HI, IM_LO]
    slice_ = ax.plot(xs, [0]*5, zs_, color='0.45', lw=0.9, ls=(0, (4, 3)), alpha=0.85, zorder=6)[0]

    def frame(j):
        azim = -78 + 96*j/NFR
        ax.view_init(elev=14, azim=azim)
        for q, dot, stem in ((iu, dots[0], stems[0]), (iv, dots[1], stems[1])):
            T = tracks[q]
            x, y, z = T["X"][j], T["Y"][j], Z[j]
            dot._offsets3d = ([x], [z], [y])
            stem.set_data_3d([x, x], [z, z], [IM_LO, y])
        link.set_data_3d([TA["X"][j], TB["X"][j]], [Z[j], Z[j]], [TA["Y"][j], TB["Y"][j]])
        d = float(np.hypot(TA["X"][j]-TB["X"][j], TA["Y"][j]-TB["Y"][j]))
        slice_.set_data_3d(xs, [Z[j]]*5, zs_)
        sub.set_text("$a$ = %.5f     $d$ = %.4f" % (float(ak[j]), d))
        return fig

    os.makedirs(args.frames, exist_ok=True)
    for j in range(NFR+1):
        frame(j); fig.savefig(os.path.join(args.frames, "f%03d.png" % j))
        if j % 30 == 0: print("  frame %d/%d" % (j, NFR), flush=True)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros_encounter3d.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","15",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % j)).convert("RGB").resize((660, 550), Image.LANCZOS)
             .quantize(colors=64, method=Image.MEDIANCUT) for j in range(0, NFR+1, 2)]
    gif = os.path.join(HERE, "hurwitz_zeros_encounter3d.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=80, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))
    for j, name in ((int(np.nanargmin(dd)), "hurwitz_zeros_encounter3d.png"),
                    (NFR//3, "hurwitz_zeros_encounter3d_b.png")):
        frame(j); fig.savefig(os.path.join(HERE, name))
    print("[info] wrote stills")
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

if __name__ == "__main__":
    main()
