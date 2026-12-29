from math import cos, hypot, pi, sin, sqrt

from matplotlib.axes import Axes
from matplotlib.figure import Figure
from matplotlib.patches import Circle

from style import (AWAKE, DEADLINE, FIRST, HELPER, INK, PANEL, RULE, SOFT, STARTING, WHITE, Spot, arrow, band, canvas, disk, dots,
                   halo_words, new_figure, panel, save, set_style, words)
from wake import Trip, quickest, trips

WIDTH, HEIGHT = 1120, 490
LIMIT = 1 + 2 * sqrt(2)
BAR_START, BAR_UNIT = 124, 232


def square() -> list[Spot]:
    return [(cos(pi / 4 + k * pi / 2), sin(pi / 4 + k * pi / 2)) for k in range(4)]


def oval() -> list[Spot]:
    turns = [0.10, 0.52, 0.95, 1.30, 1.72, 2.05, 2.50, 2.88, 3.30, 3.62, 4.05, 4.42, 4.78, 5.20, 5.55, 5.95]
    return [(0.06 + 0.92 * cos(t), 0.02 + 0.74 * sin(t)) for t in turns]


def colors(route: list[Trip]) -> dict[int, str]:
    movers = list(dict.fromkeys(trip.driver for trip in sorted(route, key=lambda t: t.leaves)))
    return {mover: (FIRST, STARTING, HELPER)[min(k, 2)] for k, mover in enumerate(movers)}


def beside(spot: Spot, step: float) -> Spot:
    scale = 1 + step / hypot(*spot)
    return spot[0] * scale, spot[1] * scale


def draw_side(fig: Figure, center: Spot, spots: list[Spot], title: str, note: str) -> list[Trip]:
    page = fig.axes[0]
    words(page, (center[0] - 260, 22), title, 15, INK, "bold", "left")
    words(page, (center[0] - 260, 47), note, 12.5, SOFT, "normal", "left")
    ax = disk(fig, center, 148, 1.12)
    ax.add_patch(Circle((0, 0), 1, facecolor=PANEL, edgecolor=RULE, linewidth=1.6, zorder=0))
    band(ax, spots)
    tree, _ = quickest(spots)
    route = trips(spots, tree, (0.0, 0.0), 0.0, 0)
    tint = colors(route)
    for trip in route:
        arrow(ax, trip.start, trip.end, tint[trip.driver], 2.2, 6)
        halo_words(ax, beside(trip.end, 0.175), f"{trip.arrives:.2f}", 11.5, INK, PANEL)
    dots(ax, spots, 74, WHITE, INK)
    dots(ax, [(0.0, 0.0)], 110, INK, INK)
    return route


def draw_key(page: Axes, left: float, top: float) -> None:
    rows = ((FIRST, "central robot"), (STARTING, "first one it wakes"), (HELPER, "robots that cross\nthe disk"))
    for k, (color, name) in enumerate(rows):
        y = top + 30 * k + (9 if "\n" in name else 0)
        page.plot([left, left + 26], [top + 30 * k] * 2, color=color, linewidth=3, solid_capstyle="butt", zorder=3)
        words(page, (left + 36, y), name, 12.5, INK, "normal", "left")


def draw_clock(page: Axes, top: float, label: str, route: list[Trip]) -> None:
    def at(time: float) -> float:
        return BAR_START + time * BAR_UNIT
    words(page, (34, top), label, 12.5, INK, "bold", "left")
    times = sorted(trip.arrives for trip in route)
    page.plot([at(0), at(LIMIT)], [top, top], color=RULE, linewidth=9, solid_capstyle="butt", zorder=2)
    page.plot([at(0), at(times[-1])], [top, top], color=AWAKE, linewidth=9, solid_capstyle="butt", zorder=3)
    page.scatter([at(t) for t in times], [top] * len(times), s=26, color=WHITE, edgecolors=INK, linewidths=1.2, zorder=5)
    words(page, (at(times[-1]) - 8, top + 20), f"all awake at {times[-1]:.2f}", 12.5, AWAKE, "bold", "right")


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    four = draw_side(fig, (280, 220), square(), "Four sleeping robots", "corners of a square on the circle")
    many = draw_side(fig, (840, 220), oval(), "Sixteen sleeping robots", "not on the circle, but all touch the dashed band")
    draw_key(page, 476, 186)
    panel(page, (20, 388, 1080, 96), WHITE, RULE, 1.4)
    draw_clock(page, 408, "4 robots", four)
    draw_clock(page, 450, "16 robots", many)
    limit = BAR_START + LIMIT * BAR_UNIT
    page.plot([limit, limit], [396, 476], color=DEADLINE, linewidth=2, linestyle=(0, (4, 3)), zorder=4)
    words(page, (limit - 8, 470), "deadline 1 + 2√2 ≈ 3.83", 12.5, DEADLINE, "bold", "right")
    save(fig, "figure1.png")


if __name__ == "__main__":
    draw()
