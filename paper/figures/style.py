from pathlib import Path

from matplotlib import rcParams
from matplotlib.axes import Axes
from matplotlib.backends.backend_agg import FigureCanvasAgg
from matplotlib.figure import Figure
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Polygon

HERE = Path(__file__).parent
DPI = 160

INK = "#1f2d36"
SOFT = "#5b6b75"
RULE = "#c9d2d7"
PANEL = "#f4f6f7"
WHITE = "#ffffff"
BLUE = "#257de0"
ORANGE = "#f47230"
GREEN = "#0a8a1e"
RED = "#c92f30"
PURPLE = "#8e44ad"
GOLD = "#b87700"
FAINT = "#b9c5cb"

Spot = tuple[float, float]
Bounds = tuple[float, float, float, float]


def set_style() -> None:
    rcParams.update({
        "font.family": ["Arial", "DejaVu Sans"], "font.size": 12.5, "text.color": INK, "axes.labelcolor": INK,
        "xtick.color": INK, "ytick.color": INK, "axes.edgecolor": RULE, "axes.spines.top": False,
        "axes.spines.right": False, "axes.axisbelow": True, "text.parse_math": False,
    })


def new_figure(width: float, height: float) -> Figure:
    fig = Figure(figsize=(width / 100, height / 100), dpi=DPI, facecolor=WHITE)
    FigureCanvasAgg(fig)
    return fig


def canvas(fig: Figure, width: float, height: float) -> Axes:
    ax = fig.add_axes((0, 0, 1, 1), xlim=(0, width), ylim=(height, 0))
    ax.set_axis_off()
    return ax


def disk(fig: Figure, bounds: Bounds, reach: float) -> Axes:
    ax = fig.add_axes(bounds, xlim=(-reach, reach), ylim=(-reach, reach))
    ax.set_aspect("equal")
    ax.set_axis_off()
    return ax


def panel(ax: Axes, bounds: Bounds, fill: str, edge: str, width: float) -> None:
    x, y, w, h = bounds
    ax.add_patch(FancyBboxPatch((x, y), w, h, boxstyle="round,pad=0,rounding_size=7", facecolor=fill, edgecolor=edge,
                                linewidth=width, zorder=1))


def words(ax: Axes, at: Spot, value: str, size: float, color: str, weight: str, align: str) -> None:
    ax.text(at[0], at[1], value, fontsize=size, color=color, fontweight=weight, ha=align, va="center", linespacing=1.28,
            zorder=8)


def arrow(ax: Axes, start: Spot, end: Spot, color: str, width: float, trim: float) -> None:
    ax.add_patch(FancyArrowPatch(start, end, arrowstyle="-|>", shrinkA=trim, shrinkB=trim, mutation_scale=13,
                                 linewidth=width, color=color, zorder=4))


def region(ax: Axes, corners: list[Spot], fill: str, edge: str, width: float) -> None:
    ax.add_patch(Polygon(corners, closed=True, facecolor=fill, edgecolor=edge, linewidth=width, zorder=1))


def dots(ax: Axes, spots: list[Spot], size: float, fill: str, edge: str) -> None:
    ax.scatter([s[0] for s in spots], [s[1] for s in spots], s=size, color=fill, edgecolors=edge, linewidths=1.6, zorder=6)


def save(fig: Figure, name: str) -> None:
    fig.savefig(HERE / name, format="png", dpi=DPI)
