#!/usr/bin/env python3
"""Page-1 hero banner, drawn at 1:1 print scale (6.30 in x 1.505 in, 300 DPI).

Three panels: the tree cut counted by the discharging inequality, the
sufficient toughness of the theorem on bounded leafage, and the largest
toughness of non-Hamiltonian graphs of order 3 to 11 (read from the census
output). Every label is at least 8 pt at print size. Writes
hero_graphic.png and hero_graphic.out.
"""
# Standard Library
from fractions import Fraction
import pathlib
import re

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
W, H = 6.30, 1.505
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#B07D0E', '#1A1A1A'
MUTED, TINT, AMBER = '#4A5568', '#EDF3F7', '#FDF6E7'
FS = 8.0  # minimum label size, points at print scale


def census():
    text = (HERE.parent / 'cert' / 'census.out').read_text()
    rows = re.findall(r'^n = (\d+) .*?largest toughness (\S+) ', text, re.M)
    return [(int(n), Fraction(t)) for n, t in rows]


def panel(ax, x0, w, title, fill):
    ax.add_patch(FancyBboxPatch(
        (x0, 0.03), w, 0.94, boxstyle='round,pad=0,rounding_size=0.02',
        linewidth=0.8, edgecolor=NAVY, facecolor=fill,
        transform=ax.transAxes))
    ax.text(x0 + 0.010, 0.880, title, transform=ax.transAxes,
            fontsize=FS + 0.5, fontweight='bold', color=DARK, va='center',
            ha='left')


def axes_style(sub):
    sub.tick_params(labelsize=FS, length=2, pad=1.5, colors=INK)
    sub.minorticks_off()
    sub.patch.set_alpha(0)
    for side in ('top', 'right'):
        sub.spines[side].set_visible(False)
    for side in ('left', 'bottom'):
        sub.spines[side].set_linewidth(0.6)


def tree_panel(fig, x0, w):
    """The equality tree with four leaves, its cut and its gray edges."""
    sub = fig.add_axes([x0 + 0.008, 0.30, w - 0.016, 0.50])
    sub.set_axis_off()
    sub.set_xlim(-4.6, 4.6)
    sub.set_ylim(-1.25, 1.25)
    branch = {-1: (-0.65, 0), 1: (0.65, 0)}
    sub.plot([-0.65, 0.65], [0, 0], color=GOLD, lw=1.8, ls=(0, (2, 1)))
    for side in (-1, 1):
        bx, by = branch[side]
        for up in (-1, 1):
            pts = [(bx, by)] + [(side * (0.65 + 1.15 * k), up * 0.95)
                                for k in (1, 2, 3)]
            styles = [(GOLD, 1.8, (0, (2, 1))), ('#9AA5B1', 4.0, '-'),
                      (NAVY, 1.2, '-')]
            for (p, q), (col, lw, ls) in zip(zip(pts, pts[1:]), styles):
                sub.plot([p[0], q[0]], [p[1], q[1]], color=col, lw=lw,
                         ls=ls, solid_capstyle='butt', zorder=1)
            for p in pts[1:]:
                sub.plot(*p, 'o', ms=3.6, color=NAVY, zorder=2)
        sub.plot(bx, by, 'o', ms=4.4, mfc='white', mec=NAVY, zorder=2)


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    xs, ws = (0.006, 0.338, 0.670), (0.324, 0.324, 0.324)
    panel(ax, xs[0], ws[0], 'Cuts of a tree (Lean)', TINT)
    panel(ax, xs[1], ws[1], 'Chordal (Lean, Huang 1.1)', TINT)
    panel(ax, xs[2], ws[2], 'Small orders (Cert Only)', AMBER)

    tree_panel(fig, xs[0], ws[0])
    ax.text(xs[0] + ws[0] / 2, 0.205,
            r'$2|B|+|\Phi|\leq 4r+s-4-\lambda$', transform=ax.transAxes,
            fontsize=FS + 0.5, color=INK, ha='center', va='center')

    sub = fig.add_axes([xs[1] + 0.034, 0.315, ws[1] - 0.046, 0.46])
    axes_style(sub)
    # (L, value, strict): 4-tough suffices up to a bound on L (filled
    # marker, tau >= value), beyond it tau > value (open marker).
    ham = [(n, Fraction(4), False) if n <= 6 else
           (n, 5 - Fraction(7, n), True) for n in range(2, 21)]
    tra = [(n, Fraction(4), False) if n <= 11 else
           (n, 5 - Fraction(7, n - 5), True) for n in range(2, 21)]
    sub.axhline(5, color=MUTED, lw=0.8, ls=':')
    for rows_, col, mark, dx in ((ham, NAVY, 'o', -0.25),
                                 (tra, GOLD, 's', 0.25)):
        sub.plot([n + dx for n, _, _ in rows_], [float(v) for _, v, _ in rows_],
                 '-', lw=0.7, color=col)
        for n, v, strict in rows_:
            sub.plot(n + dx, float(v), mark, ms=2.4, mew=0.7, mec=col,
                     mfc='white' if strict else col)
    sub.set_xlim(1, 21)
    sub.set_ylim(3.75, 5.45)
    sub.set_xticks([6, 11, 20])
    sub.set_yticks([4, 5])
    sub.text(6.0, 4.30, r'cycle, $n\geq 3$', fontsize=FS, color=NAVY,
             ha='center', va='bottom')
    sub.text(17.5, 3.86, 'path', fontsize=FS, color=GOLD, ha='center',
             va='bottom')
    sub.text(1.5, 5.06, r'$\tau\geq 5$ for all $L$ (Huang)', fontsize=FS,
             color=MUTED, ha='left', va='bottom')

    rows = census()
    sub = fig.add_axes([xs[2] + 0.044, 0.315, ws[2] - 0.056, 0.46])
    axes_style(sub)
    for n, t in rows:
        col = GOLD if t > 1 else NAVY
        sub.bar(n, float(t), width=0.62, color=col)
    sub.set_xlim(2.4, 11.6)
    sub.set_ylim(0, 1.8)
    sub.set_xticks([n for n, _ in rows])
    sub.set_yticks([0.5, 1])
    sub.set_yticklabels(['1/2', '1'])
    sub.text(10, 1.36, '4/3', fontsize=FS, color=GOLD, ha='center',
             va='bottom')
    sub.text(2.7, 1.22, r'toughness $\tau^{\mathrm{NH}}(n)$',
             fontsize=FS, color=INK, ha='left', va='bottom')
    for x, t in ((1, r'$L$ leaves; filled: $\tau\geq y$, open: $\tau>y$'),
                 (2, 'non-Hamiltonian, order $n$')):
        ax.text(xs[x] + ws[x] / 2, 0.105, t, transform=ax.transAxes,
                fontsize=FS, color=INK, ha='center', va='center')

    fig.savefig(HERE / 'hero_graphic.png', dpi=300)
    plt.close(fig)
    receipt = [
        'hero_graphic.png %.3f in x %.3f in at 300 DPI (aspect %.3f)'
        % (W, H, W / H),
        'minimum label size %.1f pt at print scale' % FS,
        'toughness that suffices, cycle (n >= 3): '
        + ' '.join('%d:%s%s' % (n, '>' if st else '>=', v)
                   for n, v, st in ham),
        'toughness that suffices, path: '
        + ' '.join('%d:%s%s' % (n, '>' if st else '>=', v)
                   for n, v, st in tra),
        'largest toughness: ' + ' '.join('%d:%s' % p for p in rows),
    ]
    (HERE / 'hero_graphic.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
