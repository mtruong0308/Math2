import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch, Rectangle

plt.rcParams.update({'font.size': 9, 'font.family': 'DejaVu Sans', 'axes.titlesize': 10})
OUT = 'figs/'

# ---------- P1 Fig 1: braid and 2|2 cut ----------
fig, ax = plt.subplots(figsize=(6.4, 3.6))
def strand(x0, y0, y1, bumps):
    ys = np.linspace(y0, y1, 400)
    x = np.full_like(ys, x0)
    for (yc, amp) in bumps:
        x = x + amp*np.exp(-((ys-yc)**2)/(2*0.16**2))
    return ys, x
for x0, sgn in [(1, 1), (2, -1)]:
    ys, x = strand(x0, 0.1, 3.55, [(3.1, sgn*0.45)])
    ax.plot(x, ys, color='#1f4e79', lw=2.2)
for x0, sgn in [(2, 1), (3, -1)]:
    ys, x = strand(x0, 0.1, 3.55, [(2.0, sgn*0.45)])
    ax.plot(x, ys, color='#1f4e79', lw=2.2)
for x0, sgn in [(3, 1), (4, -1)]:
    ys, x = strand(x0, 0.1, 3.55, [(0.9, sgn*0.45)])
    ax.plot(x, ys, color='#1f4e79', lw=2.2)
ax.axhline(2.55, color='#c00000', ls='--', lw=1.4)
ax.text(3.25, 2.68, '2 | 2 cut', color='#c00000', va='bottom', fontsize=8)
ax.text(1.15, 3.25, 'σ₁', color='#555555', fontsize=9)
ax.text(2.15, 2.15, 'σ₂', color='#555555', fontsize=9)
ax.text(3.15, 1.05, 'σ₃', color='#555555', fontsize=9)
ax.text(2.4, 3.9, 'state  |ψ⟩ = ρ(β)|0⟩ ∈ V_a = Hom(1, a₁⊗a₂⊗a₃⊗a₄)', ha='center', fontsize=8.5)
ax.text(0.05, 1.15, 'Schmidt\ncoefficients\nλ₁,…,λ_r  (r ≤ 5)', fontsize=8, color='#333333')
ax.text(2.4, -0.35, 'braid word β ∈ B₄ acts by ρ_{C,a}(β);  reversal ι(β) inverts every generator', ha='center', fontsize=8)
ax.set_xlim(0.0, 5.6); ax.set_ylim(-0.5, 4.2); ax.axis('off')
plt.tight_layout(); plt.savefig(OUT+'p1_fig1_braid_cut.pdf'); plt.close()

# ---------- P1 Fig 2: metaplectic spectra ----------
fig, (a, b) = plt.subplots(1, 2, figsize=(7.6, 2.9))
N = 9
Qs = [1, 3, 9]
cols = ['#4e79a7', '#f28e2b', '#59a14f']
for Q, c in zip(Qs, cols):
    lam = [1/Q] + [2/Q]*((Q-1)//2)
    pos = np.arange(1, len(lam)+1)
    a.vlines(pos, 0, lam, colors=c, lw=2.2)
    a.plot(pos, lam, 'o', color=c, ms=4, label=f'Q = {Q}')
a.set_xticks([1,2,3,4,5]); a.set_xlabel('channel index'); a.set_ylabel('squared Schmidt coefficient λ_j')
a.set_title('four-anyon 2|2 spectra κ_Q = (1/Q, (2/Q)^((Q−1)/2), 0^((N−Q)/2)),  N = 9', fontsize=7.6)
a.legend(fontsize=7.5, frameon=False); a.set_ylim(0, 1.08)
a.axhline(1/N, color='gray', ls=':', lw=1); a.text(3.2, 1/N+0.03, 'gap 1/N', fontsize=7.5, color='gray')

orders = ['N=3', 'N=5', 'N=7', 'N=9']
data = {3: {1: 16, 3: 24}, 5: {1: 36, 5: 120}, 7: {1: 64, 7: 336}, 9: {1: 144, 3: 288, 9: 648}}
xpos = np.arange(4)
bottoms = np.zeros(4)
cmap = {1: '#4e79a7', 3: '#f28e2b', 5: '#59a14f', 7: '#e15759', 9: '#b07aa1'}
for r in [1, 3, 5, 7, 9]:
    vals = np.array([data[N][r] if r in data[N] else 0 for N in [3,5,7,9]], dtype=float)
    if vals.sum() == 0: continue
    b.bar(xpos, vals, bottom=bottoms, color=cmap[r], label=f'r = {r}', width=0.62)
    for i, v in enumerate(vals):
        if v > 0:
            b.text(xpos[i], bottoms[i]+v/2, f'{int(v)}', ha='center', va='center', fontsize=7, color='white' if v>60 else 'black')
    bottoms += vals
b.set_xticks(xpos); b.set_xticklabels(orders); b.set_ylabel('orbit states')
b.set_title('six-anyon vacuum orbit: 3|3 type multiplicities', fontsize=8.5)
b.legend(fontsize=7, frameon=False, ncol=2)
plt.tight_layout(); plt.savefig(OUT+'p1_fig2_metaplectic.pdf'); plt.close()

# ---------- P1 Fig 3: taxonomy of Z2^T structures on centres ----------
fig, ax = plt.subplots(figsize=(7.4, 3.6))
ax.set_xlim(0, 10); ax.set_ylim(0, 6); ax.axis('off')
def box(x, y, w, h, text, fc='#eef3f9', ec='#1f4e79', fs=7.6):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.08,rounding_size=0.15', fc=fc, ec=ec))
    ax.text(x+w/2, y+h/2, text, ha='center', va='center', fontsize=fs)
def arr(x0, y0, x1, y1):
    ax.add_patch(FancyArrowPatch((x0, y0), (x1, y1), arrowstyle='-|>', mutation_scale=10, color='#555555', lw=1.1))
box(2.2, 4.9, 5.6, 0.85, 'Z₂ᵀ structure (σ, α) on Z(C) = C ⊠ C^rev', fc='#fdf3d8', ec='#8a6d00', fs=8.5)
box(0.2, 3.3, 3.1, 1.05, 'swap type τ₀(α⁻¹⊠α):\n sig(M) = (M(M+1)/2, M(M−1)/2)', fs=7.6)
box(3.45, 3.3, 3.1, 1.05, 'preserve type σ₁⊠σ₂:\n dim V = d_a d_b,  Tr U = t_a t_b', fs=7.6)
box(6.7, 3.3, 3.1, 1.05, 'exotic (non-monomial):\n classification open for general C', fs=7.6)
arr(4.4, 4.75, 1.75, 4.4); arr(5.0, 4.75, 5.0, 4.4); arr(5.6, 4.75, 8.25, 4.4)
ax.text(5.0, 2.95, 'σ = h τ₀,  h ∈ BrPic(C);  σ anti-involution  ⇔  h Ad(τ₀)(h) = 1', ha='center', fontsize=7.8, color='#333333')
box(0.2, 1.15, 4.7, 1.35, 'pointed centre: dim V ∈ {0,1}, U = +id;\n multiset at length n:\n |K_σ|^(n−1)×(1,0)\n + (|K_σ|^n − |K_σ|^(n−1))×(0,0)', fs=6.9)
box(5.1, 1.15, 4.7, 1.35, 'Kramers/anomaly: D_η = diag(θ_a η_a), a ∈ K;\n p − q = Σ θ_a η_a;\n weight d_a → Wang–Levin numerator;\n weight d_a² is not the anomaly', fs=6.9)
arr(2.55, 3.25, 2.55, 2.58)
arr(7.45, 3.25, 7.45, 2.58)
plt.tight_layout(); plt.savefig(OUT+'p1_fig4_z2t_taxonomy.pdf'); plt.close()

# ---------- P1 Fig 4: anomaly weight S2 for doubles ----------
names = ['C₂','C₃','V₄','C₄','C₆','S₃','D₈','Q₈','A₄','D₁₀','D₁₂','C₂³','C₄×C₂','S₃×C₂','D₁₆','A₅']
vals = [2,3,4,4,6,10,8,8,42,18,20,8,8,20,24,748]
fig, ax = plt.subplots(figsize=(7.6, 2.8))
ax.bar(range(len(vals)), vals, color='#4e79a7')
ax.set_yscale('log')
ax.set_xticks(range(len(vals))); ax.set_xticklabels(names, rotation=45, ha='right', fontsize=7.5)
ax.set_ylabel('S₂ = Σ d_a² ε_a')
ax.set_title('weight d_a² for 16 doubles D(G): all have Z_WL(RP⁴) = Z(CP²) = 1, yet S₂ varies', fontsize=8.5)
for i, v in enumerate(vals):
    ax.text(i, v*1.12, str(v), ha='center', fontsize=6.5)
ax.set_ylim(1, 3000)
plt.tight_layout(); plt.savefig(OUT+'p1_fig3_anomaly_weights.pdf'); plt.close()

# ---------- P2 Fig 1: census stacked bars ----------
es = [2,4,6,8,10,12,14,16]
yes = [3,8,15,30,53,93,154,253]
no  = [0,0,2,7,18,44,95,189]
fig, ax = plt.subplots(figsize=(6.6, 2.9))
x = np.arange(len(es))
ax.bar(x, yes, color='#2e7d32', label='anti-involution YES')
ax.bar(x, no, bottom=yes, color='#b71c1c', label='NO')
for i in range(len(es)):
    ax.text(i, (yes[i]+no[i])*1.12, str(yes[i]+no[i]), ha='center', fontsize=7.5)
    ax.text(i, yes[i]/2, str(yes[i]), ha='center', va='center', fontsize=6.5, color='white')
    if no[i]>0:
        ax.text(i, yes[i]+no[i]/2, str(no[i]), ha='center', va='center', fontsize=6.5, color='white')
ax.set_yscale('log'); ax.set_ylim(1, 3000)
ax.set_xticks(x); ax.set_xticklabels([f'2^{e}' for e in es])
ax.set_ylabel('real 2-primary classes'); ax.set_xlabel('order')
ax.set_title('Real 2-primary isometry classes and anti-involution existence (canonical counts, §28)', fontsize=8.5)
ax.legend(fontsize=7.5, frameon=False, loc='upper left')
plt.tight_layout(); plt.savefig(OUT+'p2_fig2_census.pdf'); plt.close()

# ---------- P2 Fig 2: realification index runs/gaps ----------
fig, ax = plt.subplots(figsize=(7.6, 2.5))
ax.set_xlim(0.3, 12.4); ax.set_ylim(-0.1, 2.7); ax.axis('off')
ax.plot([0.6, 12.0], [1.0, 1.0], color='black', lw=0.8)
for r in range(1, 13):
    ax.plot([r, r], [0.93, 1.07], color='black', lw=0.8)
    ax.text(r, 0.78, str(r), ha='center', fontsize=7.5)
ax.text(12.25, 0.78, 'r', ha='right', fontsize=8)
def blk(r, t, lab=None, w=0.64):
    ax.add_patch(Rectangle((r-w/2, 1.08), w, 0.34, fc='#4e79a7', ec='#1f4e79'))
    ax.text(r, 1.25, lab if lab else f'C{r}({t})', ha='center', va='center', fontsize=6.4, color='white')
blk(2,1); blk(3,1); blk(6,1,lab='C6(1)²',w=0.95); blk(10,1); blk(11,3)
ax.text(2.5, 1.55, 'run I₁ = [2,3]:  s₁ = 2', ha='center', fontsize=7)
ax.text(6.0, 1.60, 'run I₂ = [6]:  s₂ = 2', ha='center', fontsize=7)
ax.text(10.5, 1.55, 'run I₃ = [10,11]:  s₃ ≡ 0', ha='center', fontsize=7)
ax.annotate('', xy=(4.7, 0.45), xytext=(3.3, 0.45), arrowprops=dict(arrowstyle='<->', color='#c00000'))
ax.text(4.0, 0.12, 'forced gap (P₁ = s₁ ≢ 0):\n E₁ = 4 + 5 = 9', ha='center', fontsize=6.8, color='#c00000')
ax.annotate('', xy=(9.7, 0.45), xytext=(6.3, 0.45), arrowprops=dict(arrowstyle='<->', color='#777777'))
ax.text(8.0, 0.12, 'optional gap (P₂ = s₁+s₂ ≡ 0):\n E₂ = 7+8+9+6 = 30 → contributes 0', ha='center', fontsize=6.8, color='#555555')
ax.text(6.2, 2.35, 'D(C) = Σ_{j: P_j ≢ 0 (4)} E_j = 9,   m(C) = 2^D(C) = 512', ha='center', fontsize=8.6)
plt.tight_layout(); plt.savefig(OUT+'p2_fig1_realification.pdf'); plt.close()

# ---------- P2 Fig 3: splitting sets S_k ----------
S = {1:[2,3,5,7,13], 2:[2,3,5,7,11,13], 3:[2,3,5,7,11,13,19,31], 4:[2,3,5,7,11,13,17,19,31],
     5:[2,3,5,7,11,13,17,19,23,29,31,37,43], 6:[2,3,5,7,11,13,17,19,23,29,31,37,43],
     7:[2,3,5,7,11,13,17,19,23,29,31,37,41,43,61], 8:[2,3,5,7,11,13,17,19,23,29,31,37,41,43,61],
     9:[2,3,5,7,11,13,17,19,23,29,31,37,41,43,61,67], 10:[2,3,5,7,11,13,17,19,23,29,31,37,41,43,61,67]}
C9 = S[9]
C11 = C9 + [47,53,71,73,79]
C13 = C11 + [59]
C15 = C13 + [97,103]
C17 = C15 + [109,127]
C19 = C17 + [83,89,101,151]
cand = {11:C11,12:C11,13:C13,14:C13,15:C15,16:C15,17:C17,18:C17,19:C19}
allp = sorted(set(C19))
rank = {p:i for i,p in enumerate(allp)}
fig, ax = plt.subplots(figsize=(7.8, 3.7))
for k in range(1,20):
    Ck = S[k] if k <= 10 else cand[k]
    for p in Ck:
        if k <= 10:
            st = 'split'
        else:
            split_known = (p in C9) or (p in {53,71,73,79} and k>=11) or (p in {97,103} and k>=15) or (p in {109,127} and k>=17) or (p in {89,101,151} and k>=19)
            if p in (47,59,83): split_known = False
            st = 'split' if split_known else 'open'
        if k == 13 and p == 59:
            ax.plot(k, rank[p], marker='x', color='#b71c1c', ms=6)
        elif st == 'split':
            ax.plot(k, rank[p], marker='o', color='#2e7d32', ms=3.5)
        else:
            ax.plot(k, rank[p], marker='o', mfc='none', mec='#888888', ms=4.2)
ax.set_yticks([rank[p] for p in allp]); ax.set_yticklabels([str(p) for p in allp], fontsize=6.3)
ax.set_xticks(range(1,20)); ax.set_xlabel('k  (lattice pU ⊕ U^k, rank 2k+2)')
ax.set_ylabel('prime p')
ax.set_title('Splitting sets S_k: filled = splits, open = undecided candidate, × = non-split (59 ∉ S₁₃)', fontsize=8.5)
ax.grid(axis='x', alpha=0.25)
plt.tight_layout(); plt.savefig(OUT+'p2_fig3_splitting.pdf'); plt.close()

# ---------- P2 Fig 4: rank-23 reduction chain ----------
fig, ax = plt.subplots(figsize=(7.8, 3.1))
ax.set_xlim(0, 12); ax.set_ylim(0, 5); ax.axis('off')
def bx(x, y, w, h, text, fc='#eef3f9', ec='#1f4e79', fs=7.2):
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle='round,pad=0.06,rounding_size=0.12', fc=fc, ec=ec))
    ax.text(x+w/2, y+h/2, text, ha='center', va='center', fontsize=fs)
def ar(x0, y0, x1, y1, lab=''):
    ax.add_patch(FancyArrowPatch((x0, y0), (x1, y1), arrowstyle='-|>', mutation_scale=10, color='#555555', lw=1.2))
    if lab: ax.text((x0+x1)/2, (y0+y1)/2+0.20, lab, ha='center', fontsize=6.8, color='#333333')
bx(0.15, 2.2, 2.6, 0.95, 'L: rank 23, det = 8,\n A_L ≅ Δ₃²', fc='#fdf3d8', ec='#8a6d00')
bx(3.45, 2.2, 2.8, 0.95, 'M = π⁻¹⟨x⟩: rank 23,\n det = 2  (x isotropic)', fs=7.0)
bx(7.0, 2.2, 2.7, 0.95, 'N Niemeier, rank 24,\n M = w^⊥, w a root', fs=7.0)
ar(2.78, 2.67, 3.42, 2.67, 'index 2')
ar(6.28, 2.67, 6.97, 2.67, 'glue ⟨2⟩')
ax.text(6.0, 1.55, 'L = ker f,  f ∈ Hom(M, Z/2),  f(x) = (x,v) mod 2;   A_L ≅ Δ₃² iff v ∈ M, else A_L ≅ Z/8', ha='center', fontsize=7.2)
ax.text(6.0, 0.95, 'rootless ⇒ f(r) = 1 on roots ⇒ R(M) union of A₁’s ⇒ only A₁²⁴ → A₁²³ ⇒ M = A₁²³ + ½ C₂₃', ha='center', fontsize=7.0, color='#b71c1c')
ax.text(6.0, 0.38, 'then every f gives v/2 of order 8:  A_L ≅ Z/8 ≠ Δ₃²  — no rootless Δ₃² lattice', ha='center', fontsize=7.0, color='#b71c1c')
bx(1.0, 3.55, 10.0, 0.75, '192 candidate (m,R) pairs  •  75 realised  •  m ≥ 16: 20 of 61 (17 new + 3)  •  m = 1024: 3 Golay classes', fc='#e8f5e9', ec='#2e7d32', fs=7.2)
plt.tight_layout(); plt.savefig(OUT+'p2_fig4_rank23.pdf'); plt.close()
print('figures written')
