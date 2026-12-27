from math import cos, pi, sin

from matplotlib.axes import Axes
from matplotlib.patches import Arc, Circle, Wedge

from style import (BLUE, GOLD, GREEN, INK, ORANGE, PANEL, PURPLE, RED, SOFT, WHITE, Spot, arrow, canvas, disk, dots, new_figure,
                   save, set_style, words)

WIDTH, HEIGHT = 1120, 590
TWELVE = (0.0, 0.075, 0.16, 0.26, 0.345, 0.405, 0.465, 0.535, 0.60, 0.70, 0.80, 0.89)
SEVENTEEN = tuple(k / 17 for k in range(17))
RELAY_ARCS = ((2.5, 5.5, INK), (5.5, 7.0, RED), (7.0, 8.5, GREEN), (8.5, 10.0, PURPLE), (10.0, 11.5, GOLD), (11.5, 14.5, ORANGE))


def degrees(share: float) -> float:
    return -90 + 360 * share


def place(share: float, radius: float) -> Spot:
    angle = degrees(share) * pi / 180
    return radius * cos(angle), radius * sin(angle)


def sweep(ax: Axes, start: float, end: float, radius: float, color: str) -> None:
    ax.add_patch(Arc((0, 0), 2 * radius, 2 * radius, theta1=degrees(start), theta2=degrees(end), color=color, linewidth=7, zorder=3))


def ground(ax: Axes) -> None:
    ax.add_patch(Circle((0, 0), 1, facecolor=PANEL, edgecolor=SOFT, linewidth=1.6, zorder=0))


def middle_sizes(ax: Axes) -> None:
    ground(ax)
    ax.add_patch(Wedge((0, 0), 1, degrees(0.425), degrees(0.575), facecolor="#fbe3e3", edgecolor=RED, linewidth=1.2, zorder=1))
    sweep(ax, 0.0, 0.425, 1.09, INK)
    sweep(ax, -0.425, 0.0, 1.09, ORANGE)
    sweep(ax, 0.0, 0.125, 1.18, GREEN)
    sweep(ax, -0.125, 0.0, 1.18, GREEN)
    arrow(ax, (0, 0), place(0, 1), INK, 2.2, 6)
    arrow(ax, place(TWELVE[1], 1), place(TWELVE[6], 1), GREEN, 2.2, 6)
    arrow(ax, place(TWELVE[11], 1), place(TWELVE[7], 1), GREEN, 2.2, 6)
    dots(ax, [place(share, 1) for share in TWELVE], 70, WHITE, INK)
    dots(ax, [(0.0, 0.0)], 80, INK, INK)
    words(ax, (0.90, 0.02), "driver 1\n0.425 L", 12, INK, "bold", "right")
    words(ax, (-0.90, 0.02), "driver 2\n0.425 L", 12, ORANGE, "bold", "left")
    words(ax, (0, 0.72), "far\nwindow\n0.15 L", 12, RED, "bold", "center")
    words(ax, (0, -1.30), "early part: L/8 each way", 12, GREEN, "bold", "center")


def large_sizes(ax: Axes) -> None:
    ground(ax)
    for start, end, color in RELAY_ARCS:
        sweep(ax, start / 17 + 0.006, end / 17 - 0.006, 1.10, color)
    arrow(ax, (0, 0), place(0, 1), INK, 2.2, 6)
    helpers = ((1, 6, RED), (2, 8, GREEN), (15, 9, PURPLE), (16, 11, GOLD))
    for source, target, color in helpers:
        arrow(ax, place(source / 17, 1), place(target / 17, 1), color, 2.2, 6)
    dots(ax, [place(share, 1) for share in SEVENTEEN], 62, WHITE, INK)
    dots(ax, [place(k / 17, 1) for k in (0, 1, 2, 15, 16)], 62, BLUE, INK)
    dots(ax, [(0.0, 0.0)], 80, INK, INK)
    words(ax, (0, -1.30), "short block of five", 12, BLUE, "bold", "center")


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    words(page, (24, 30), "10 to 16 robots", 16, INK, "bold", "left")
    words(page, (24, 74), "Two drivers go round. A robot woken early\ncan cross the disk to one far robot.", 12.5, SOFT, "normal", "left")
    words(page, (584, 30), "17 robots and more", 16, INK, "bold", "left")
    words(page, (584, 74), "Five close robots give two drivers and four helpers.\nSix routes are long enough for the whole circle.", 12.5, SOFT, "normal", "left")
    middle_sizes(disk(fig, (0.02, 0.0, 0.46, 0.86), 1.38))
    large_sizes(disk(fig, (0.52, 0.0, 0.46, 0.86), 1.38))
    save(fig, "figure4.png")


if __name__ == "__main__":
    draw()
