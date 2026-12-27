from math import cos, pi, sin, sqrt

from matplotlib.patches import Circle

from style import (BLUE, FAINT, GREEN, INK, ORANGE, PANEL, PURPLE, RED, RULE, SOFT, WHITE, GOLD, Spot, arrow, canvas, disk, dots,
                   new_figure, panel, save, set_style, words)
from wake import Trip, quickest, trips

WIDTH, HEIGHT = 1120, 640
DEADLINE = 1 + 2 * sqrt(2)
COLORS = (INK, ORANGE, BLUE, GREEN, PURPLE, RED, GOLD)


def square() -> list[Spot]:
    return [(cos(pi / 4 + k * pi / 2), sin(pi / 4 + k * pi / 2)) for k in range(4)]


def oval() -> list[Spot]:
    turns = [0.10, 0.52, 0.95, 1.30, 1.72, 2.05, 2.50, 2.88, 3.30, 3.62, 4.05, 4.42, 4.78, 5.20, 5.55, 5.95]
    return [(0.06 + 0.92 * cos(t), 0.02 + 0.74 * sin(t)) for t in turns]


def colors(route: list[Trip]) -> dict[int, str]:
    movers = list(dict.fromkeys(trip.driver for trip in sorted(route, key=lambda t: t.leaves)))
    return {mover: COLORS[k] if k < len(COLORS) else SOFT for k, mover in enumerate(movers)}


def draw_side(fig, left: float, spots: list[Spot], title: str, note: str) -> list[Trip]:
    page = fig.axes[0]
    words(page, (left + 20, 34), title, 16, INK, "bold", "left")
    words(page, (left + 20, 64), note, 12.5, SOFT, "normal", "left")
    ax = disk(fig, (left / WIDTH + 0.02, 1 - 468 / HEIGHT, 0.45, 394 / HEIGHT), 1.12)
    ax.add_patch(Circle((0, 0), 1, facecolor=PANEL, edgecolor=RULE, linewidth=1.6, zorder=0))
    tree, _ = quickest(spots)
    route = trips(spots, tree, (0.0, 0.0), 0.0, 0)
    tint = colors(route)
    for trip in route:
        arrow(ax, trip.start, trip.end, tint[trip.driver], 2.2, 6)
    dots(ax, spots, 74, WHITE, INK)
    dots(ax, [(0.0, 0.0)], 110, INK, INK)
    for trip in route:
        x, y = trip.end
        scale = 1.13 if len(spots) == 4 else 1.15
        words(ax, (x * scale, y * scale), f"{trip.arrives:.2f}", 11.5 if len(spots) == 4 else 10, INK, "bold", "center")
    return route


def draw_clock(page, top: float, label: str, route: list[Trip]) -> None:
    def at(time: float) -> float:
        return 190 + time * 212
    words(page, (30, top), label, 13, INK, "bold", "left")
    page.plot([at(0), at(DEADLINE)], [top, top], color=RULE, linewidth=9, solid_capstyle="round", zorder=2)
    times = sorted(trip.arrives for trip in route)
    page.plot([at(0), at(times[-1])], [top, top], color=GREEN, linewidth=9, solid_capstyle="round", zorder=3)
    page.scatter([at(t) for t in times], [top] * len(times), s=26, color=WHITE, edgecolors=INK, linewidths=1.2, zorder=5)
    words(page, (at(times[-1]) - 6, top + 24), f"all awake at {times[-1]:.2f}", 12, GREEN, "bold", "right")


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    four = draw_side(fig, 0, square(), "Four robots", "corners of a square on the circle")
    many = draw_side(fig, 560, oval(), "Sixteen robots in convex position", "each one touches the rubber band around them")
    panel(page, (20, 478, 1080, 150), WHITE, RULE, 1.4)
    draw_clock(page, 508, "4 robots", four)
    draw_clock(page, 566, "16 robots", many)
    limit = 190 + DEADLINE * 212
    page.plot([limit, limit], [490, 594], color=RED, linewidth=2, linestyle=(0, (4, 3)), zorder=4)
    words(page, (limit - 8, 611), "deadline 1 + 2√2 = 3.83", 12.5, RED, "bold", "right")
    page.plot([560, 560], [20, 460], color=FAINT, linewidth=1, zorder=0)
    save(fig, "figure1.png")


if __name__ == "__main__":
    draw()
