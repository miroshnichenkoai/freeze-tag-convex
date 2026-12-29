from math import cos, pi, sin

from matplotlib.axes import Axes
from matplotlib.patches import Arc, Circle, Wedge

from style import (FAINT, FIRST, HELPER, INK, PANEL, SOFT, STARTING, WHITE, Spot, arrow, canvas, disk, dots, new_figure, save,
                   set_style, words)

WIDTH, HEIGHT = 1120, 490
TWELVE = (0.0, 0.075, 0.16, 0.26, 0.345, 0.405, 0.465, 0.535, 0.60, 0.70, 0.80, 0.89)
SEVENTEEN = tuple(k / 17 for k in range(17))
RELAY_ARCS = ((2.5, 5.5, FIRST), (5.5, 7.5, HELPER), (7.5, 8.5, HELPER), (8.5, 9.5, HELPER), (9.5, 11.5, HELPER),
              (11.5, 14.5, STARTING))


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
    ax.add_patch(Wedge((0, 0), 1, degrees(0.425), degrees(0.575), facecolor="#dcebfb", edgecolor=HELPER, linewidth=1.2, zorder=1))
    sweep(ax, 0.0, 0.425, 1.09, FIRST)
    sweep(ax, -0.425, 0.0, 1.09, STARTING)
    sweep(ax, -0.125, 0.125, 1.18, HELPER)
    arrow(ax, (0, 0), place(0, 1), FIRST, 2.2, 6)
    arrow(ax, place(TWELVE[1], 1), place(TWELVE[6], 1), HELPER, 2.2, 6)
    arrow(ax, place(TWELVE[11], 1), place(TWELVE[7], 1), HELPER, 2.2, 6)
    dots(ax, [place(share, 1) for share in TWELVE], 74, WHITE, INK)
    dots(ax, [place(TWELVE[1], 1), place(TWELVE[11], 1)], 74, HELPER, INK)
    dots(ax, [place(0, 1)], 74, STARTING, INK)
    dots(ax, [(0.0, 0.0)], 110, INK, INK)
    words(ax, (0, 0.70), "far\nwindow\n0.15 L", 12, HELPER, "bold", "center")


def large_sizes(ax: Axes) -> None:
    ground(ax)
    for start, end, color in RELAY_ARCS:
        sweep(ax, start / 17 + 0.006, end / 17 - 0.006, 1.10, color)
    sweep(ax, -2.35 / 17, 2.35 / 17, 1.10, FAINT)
    arrow(ax, (0, 0), place(0, 1), FIRST, 2.2, 6)
    for source, target in ((1, 6), (2, 8), (15, 9), (16, 11)):
        arrow(ax, place(source / 17, 1), place(target / 17, 1), HELPER, 2.2, 6)
    dots(ax, [place(share, 1) for share in SEVENTEEN], 74, WHITE, INK)
    dots(ax, [place(k / 17, 1) for k in (1, 2, 15, 16)], 74, HELPER, INK)
    dots(ax, [place(0, 1)], 74, STARTING, INK)
    dots(ax, [(0.0, 0.0)], 110, INK, INK)
    words(ax, (0, 0.34), "four\nhelpers", 12, HELPER, "bold", "center")


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    words(page, (20, 22), "10 to 16 robots", 15, INK, "bold", "left")
    words(page, (20, 58), "Two drivers go round. A robot woken early\ncan cross the disk to one far robot.", 12.5, SOFT, "normal", "left")
    words(page, (580, 22), "17 robots and more", 15, INK, "bold", "left")
    words(page, (580, 58), "The central robot and the middle one of five drive,\nthe other four help. Six routes cover the circle.", 12.5, SOFT, "normal", "left")
    middle_sizes(disk(fig, (280, 274), 158, 1.25))
    large_sizes(disk(fig, (840, 274), 158, 1.25))
    words(page, (88, 274), "starting\nrobot\n0.425 L", 12, STARTING, "bold", "right")
    words(page, (472, 274), "central\nrobot\n0.425 L", 12, FIRST, "bold", "left")
    words(page, (280, 478), "early part: L/8 each way", 12, HELPER, "bold", "center")
    words(page, (648, 274), "starting\nrobot", 12, STARTING, "bold", "right")
    words(page, (1032, 274), "central\nrobot", 12, FIRST, "bold", "left")
    words(page, (840, 478), "short block of five", 12, INK, "bold", "center")
    save(fig, "figure4.png")


if __name__ == "__main__":
    draw()
