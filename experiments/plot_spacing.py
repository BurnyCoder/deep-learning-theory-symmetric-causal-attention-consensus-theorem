"""Reproduce the two panels for the symmetric, three-direction example."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.linalg import block_diag
from check_attention import LAMBDA, M, MATRICES, N, TIMES, initial_data, metrics, solve


def main():
    x0, scores = initial_data(True)
    v = block_diag(LAMBDA*np.eye(M), MATRICES["symmetric"])
    x = solve(x0, scores, v)
    values = metrics(x)
    ink, green, rust, blue = "#193451", "#00766D", "#B24C1D", "#4861A4"
    plt.rcParams.update({
        "font.size": 9, "pdf.fonttype": 42, "mathtext.fontset": "dejavusans",
        "text.color": ink, "axes.labelcolor": ink, "axes.edgecolor": "#8495A5",
        "xtick.color": ink, "ytick.color": ink, "axes.spines.top": False,
        "axes.spines.right": False, "axes.linewidth": .65,
        "legend.frameon": False, "legend.fontsize": 8, "legend.handlelength": 1.8
    })
    fig, (left, right) = plt.subplots(1, 2, figsize=(6.55, 2.45))
    fig.subplots_adjust(left=.09, bottom=.185, right=.985, top=.855, wspace=.25)
    for ax, title in zip((left, right), ("A    Distances over time", "B    Projected token positions")):
        ax.set_title(title, fontsize=9.6, fontweight="bold", color=ink, loc="left", pad=10)
        ax.grid(axis="y", color="#D7E1E5", lw=.65)
        ax.set_axisbelow(True)
        ax.tick_params(length=2.5, labelsize=8, width=.6)
    left.semilogy(TIMES, values["radius"], color=rust, label="Farthest token to limit", lw=1.6)
    left.semilogy(TIMES, values["base"], color=green, ls="--", label="First pair", lw=1.6)
    left.set(ylim=(1.e-10, 5.), xlim=(0., 46.), xticks=[0, 10, 20, 30, 40, 46],
             yticks=10.**np.arange(-10, 1, 2), xlabel=r"Time $t$")
    left.legend(loc="lower left", borderpad=.15, handletextpad=.5)
    tokens = np.arange(1, N+1)
    right.plot(tokens, tokens-1, ls="--", lw=1.15, color=ink, label=r"Limit $i-1$", zorder=5)
    for t, color, marker in [(46, green, "o"), (20, blue, "s"), (10, rust, "^")]:
        row = x[np.flatnonzero(TIMES == t)[0]]
        b = row[1] - row[0]
        c = (row-row[0]) @ b / (b @ b)
        right.plot(tokens, c, lw=1.25, color=color, marker=marker, ms=4.5,
                   markeredgewidth=.9, markerfacecolor="white", label=f"$t={t}$")
    right.set(xlim=(.85, 7.15), ylim=(-.2, 6.3), xticks=tokens, yticks=[0, 2, 4, 6],
              xlabel=r"Token index $i$")
    right.legend(loc="upper left", handletextpad=.5, borderpad=.1, labelspacing=.24)
    out = Path(__file__).resolve().parents[1]/"paper"/"spacing.pdf"
    fig.savefig(out, metadata={"Title": "Two time scales and the spacing profile",
                               "CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    main()
