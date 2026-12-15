#!/usr/bin/env python3
"""
The tower, coloured by instantaneous speed.

Each zero is drawn with the colour of |ds/da| at that frame, on a log scale, and its
trail carries the same colour, so slowing down and speeding up is visible along a path.
Data come from hurwitz_zeros_velocity.csv (written by hurwitz_zeros_velocity.py), which
holds |ds/da| at all 7283 branch-frame points, checked there against symmetric
differences at h=1e-6.

Outputs: hurwitz_zeros_speed.mp4, .gif, .png
Usage:   python3 hurwitz_zeros_speed.py [--frames DIR] [--keep-frames]
"""
import argparse, csv, os, shutil, subprocess, sys
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.colors import LogNorm
from matplotlib.cm import ScalarMappable

HERE = os.path.dirname(os.path.abspath(__file__))
RE = (-1.2, 1.3)
IM = (0.0, 200.0)
TAIL = 12
VMIN, VMAX = 5.0, 500.0

def load():
    tr = {}
    with open(os.path.join(HERE, "hurwitz_zeros_velocity.csv")) as fh:
        for r in csv.DictReader(fh):
            tr.setdefault(int(r["track"]), {})[int(r["frame"])] = (
                float(r["Re s"]), float(r["Im s"]), float(r["|v|"]))
    return tr

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--frames", default=".hz_speed")
    ap.add_argument("--keep-frames", action="store_true")
    args = ap.parse_args()

    tr = load()
    tracks = sorted(tr)
    frames = sorted({k for t in tr.values() for k in t})
    nfr = max(frames) + 1
    print("[info] %d branches, %d frames" % (len(tracks), nfr))
    # frame -> list of (track, x, y, speed)
    per = [[] for _ in range(nfr)]
    for i in tracks:
        for k, (x, y, v) in tr[i].items(): per[k].append((i, x, y, v))
    for k in range(nfr):
        if per[k]: print("  a=%.4f: %2d zeros, median |v| = %5.1f, max %6.1f"
                         % (0.5+k/160, len(per[k]), float(np.median([q[3] for q in per[k]])),
                            max(q[3] for q in per[k])), flush=True) if k % 40 == 0 else None

    norm = LogNorm(vmin=VMIN, vmax=VMAX)
    cmap = plt.get_cmap('turbo')
    fig = plt.figure(figsize=(5.4, 12.4), dpi=110)
    gs = fig.add_gridspec(1, 2, width_ratios=[1, 0.075], left=0.115, right=0.905,
                          bottom=0.04, top=0.985, wspace=0.07)
    ax = fig.add_subplot(gs[0, 0]); cax = fig.add_subplot(gs[0, 1])
    cb = fig.colorbar(ScalarMappable(norm=norm, cmap=cmap), cax=cax)
    cb.set_label(r"$|\mathrm{d}s/\mathrm{d}a|$", fontsize=9)
    cb.set_ticks([5, 10, 20, 50, 100, 200, 500])
    cb.set_ticklabels(["5", "10", "20", "50", "100", "200", "500"])
    cb.ax.tick_params(labelsize=7.5, length=2.5)

    ax.set_xlim(*RE); ax.set_ylim(*IM)
    ax.set_facecolor('#fbfaf7')
    grad = np.linspace(0, 1, 256)[:, None]
    ax.imshow(np.dstack([1-0.10*grad, 1-0.08*grad, 1-0.02*grad]).repeat(2, axis=1),
              extent=[RE[0], RE[1], IM[0], IM[1]], origin='lower', aspect='auto', zorder=0)
    ax.axvspan(0.0, 1.0, color='#e9e3d5', alpha=0.5, zorder=1)
    ax.axvline(0.5, color='0.30', lw=0.9, ls=(0, (5, 4)), alpha=0.9, zorder=2)
    ax.axvline(0.0, color='0.45', lw=0.6, alpha=0.7, zorder=2)
    ax.axvline(1.0, color='0.45', lw=0.6, alpha=0.7, zorder=2)
    ax.set_xticks([-1, -0.5, 0, 0.5, 1]); ax.set_yticks(range(0, 201, 25))
    ax.tick_params(labelsize=8, length=3)
    ax.set_xlabel(r"$\mathrm{Re}\,s$", fontsize=10, labelpad=1)
    ax.set_ylabel(r"$\mathrm{Im}\,s$", fontsize=10, labelpad=1)
    ax.set_title(r"zeros of $\zeta(s,a)$, coloured by their speed", fontsize=9.5, pad=6)
    ta = ax.text(0.03, 0.985, "", transform=ax.transAxes, va='top', fontsize=14,
                 bbox=dict(fc='w', ec='0.75', alpha=0.92, pad=3), zorder=9)
    tb = ax.text(0.03, 0.008, "", transform=ax.transAxes, va='bottom', fontsize=8.5,
                 bbox=dict(fc='w', ec='none', alpha=0.8, pad=2), zorder=9)
    tc = ax.text(0.975, 0.008, "log colour scale", transform=ax.transAxes, va='bottom',
                 ha='right', fontsize=7.5, color='0.35',
                 bbox=dict(fc='w', ec='none', alpha=0.75, pad=1.5), zorder=9)
    scat = None

    def draw(k):
        nonlocal scat
        if scat is not None: scat.remove()
        for c in [c for c in ax.collections if isinstance(c, LineCollection)]: c.remove()
        segs, cols = [], []
        for (i, x, y, v) in per[k]:
            for kk in range(max(0, k-TAIL), k):
                pk = tr[i].get(kk); qk = tr[i].get(kk+1)
                if pk is None or qk is None: continue
                age = (k - kk)/TAIL
                col = cmap(norm(qk[2]))
                segs.append([[pk[0], pk[1]], [qk[0], qk[1]]])
                cols.append((col[0], col[1], col[2], 0.85*(1-0.75*age)))
        if segs:
            ax.add_collection(LineCollection(segs, colors=cols, linewidths=2.0,
                                             capstyle='round', zorder=4))
        xs = [q[1] for q in per[k]]; ys = [q[2] for q in per[k]]; vs = [q[3] for q in per[k]]
        scat = ax.scatter(xs, ys, c=vs, cmap=cmap, norm=norm, s=17,
                          edgecolors='0.12', linewidths=0.35, zorder=6)
        ta.set_text(r"$a$ = %.4f" % (0.5 + k/160))
        tb.set_text("%d zeros,  median $|\\dot s|$ = %.1f,  max %.0f"
                    % (len(vs), float(np.median(vs)), max(vs)))

    os.makedirs(args.frames, exist_ok=True)
    for k in range(nfr):
        draw(k); fig.savefig(os.path.join(args.frames, "f%03d.png" % k))
        if k % 20 == 0: print("  frame %d/%d" % (k, nfr-1), flush=True)
    print("[info] frames rendered")

    mp4 = os.path.join(HERE, "hurwitz_zeros_speed.mp4")
    if shutil.which("ffmpeg"):
        subprocess.run(["ffmpeg","-y","-loglevel","error","-framerate","12",
                        "-i", os.path.join(args.frames,"f%03d.png"), "-c:v","libx264",
                        "-crf","19","-vf","scale=trunc(iw/2)*2:trunc(ih/2)*2","-pix_fmt","yuv420p", mp4], check=True)
        print("[info] wrote", mp4)
    from PIL import Image
    ims = [Image.open(os.path.join(args.frames,"f%03d.png" % k)).convert("RGB").resize((440, 1010), Image.LANCZOS)
             .quantize(colors=96, method=Image.MEDIANCUT) for k in range(nfr)]
    gif = os.path.join(HERE, "hurwitz_zeros_speed.gif")
    ims[0].save(gif, save_all=True, append_images=ims[1:], duration=80, loop=0, optimize=True)
    print("[info] wrote", gif, "%.1f MB" % (os.path.getsize(gif)/1e6))
    ks = (0, 27, 54, 80)
    ims4 = [Image.open(os.path.join(args.frames,"f%03d.png" % k)).convert("RGB") for k in ks]
    w4, h4 = ims4[0].size
    still = Image.new("RGB", (4*w4, h4), "white")
    for i, im in enumerate(ims4): still.paste(im, (i*w4, 0))
    still.save(os.path.join(HERE, "hurwitz_zeros_speed.png"))
    print("[info] wrote still", still.size)
    if not args.keep_frames: shutil.rmtree(args.frames, ignore_errors=True)

if __name__ == "__main__":
    main()
