from math import cos, pi, sin

from style import (DEADLINE, INK, PANEL, PERIMETER, SOFT, WHITE, Spot, canvas, disk, dots, new_figure, region, save, set_style,
                   words)

WIDTH, HEIGHT = 1120, 385


def ring(corners: int, turn: float) -> list[Spot]:
    return [(cos(turn + 2 * pi * k / corners), sin(turn + 2 * pi * k / corners)) for k in range(corners)]


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    hexagon = ring(6, 0)
    cases = (
        ("Ordinary distance", "the disk is a circle", ring(240, 0), ring(4, pi / 4), "2√2", "deadline 3.83, smallest of all norms"),
        ("Hexagonal distance", "the disk is a hexagon", hexagon, [hexagon[0], hexagon[1], hexagon[3], hexagon[4]], "3", "deadline 4"),
        ("City-block distance", "the disk is a diamond", ring(4, 0), ring(4, 0), "4", "deadline 5, largest of all norms"),
    )
    for k, (title, shape, ball, widest, value, deadline) in enumerate(cases):
        middle = 190 + 370 * k
        words(page, (middle, 22), title, 15, INK, "bold", "center")
        words(page, (middle, 47), shape, 12.5, SOFT, "normal", "center")
        ax = disk(fig, (middle, 197), 126, 1.12)
        region(ax, ball, PANEL, SOFT, 1.8)
        region(ax, widest, "none", PERIMETER, 2.8)
        dots(ax, widest, 74, WHITE, INK)
        dots(ax, [(0.0, 0.0)], 110, INK, INK)
        words(page, (middle, 344), f"half the perimeter Λ = {value}", 12.5, PERIMETER, "bold", "center")
        words(page, (middle, 368), deadline, 12.5, DEADLINE, "bold", "center")
    save(fig, "figure2.png")


if __name__ == "__main__":
    draw()
