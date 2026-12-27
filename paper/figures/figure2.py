from math import cos, pi, sin

from style import BLUE, INK, ORANGE, PANEL, RED, SOFT, Spot, canvas, disk, dots, new_figure, region, save, set_style, words

WIDTH, HEIGHT = 1120, 430


def ring(corners: int, turn: float) -> list[Spot]:
    return [(cos(turn + 2 * pi * k / corners), sin(turn + 2 * pi * k / corners)) for k in range(corners)]


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    hexagon = ring(6, 0)
    cases = (
        ("Ordinary distance", "disk: a circle", ring(240, 0), ring(4, pi / 4), "Λ = 2√2", "deadline 3.83, smallest of all norms"),
        ("Hexagonal distance", "disk: a hexagon", hexagon, [hexagon[0], hexagon[1], hexagon[3], hexagon[4]], "Λ = 3", "deadline 4"),
        ("City-block distance", "disk: a diamond", ring(4, 0), ring(4, 0), "Λ = 4", "deadline 5, largest of all norms"),
    )
    for k, (title, shape, ball, widest, value, deadline) in enumerate(cases):
        middle = 190 + 370 * k
        words(page, (middle, 28), title, 15, INK, "bold", "center")
        words(page, (middle, 54), shape, 12.5, SOFT, "normal", "center")
        ax = disk(fig, ((middle - 145) / WIDTH, 1 - 350 / HEIGHT, 290 / WIDTH, 280 / HEIGHT), 1.12)
        region(ax, ball, PANEL, SOFT, 1.8)
        region(ax, widest, "none", ORANGE, 2.8)
        dots(ax, widest, 62, "#ffffff", ORANGE)
        dots(ax, [(0.0, 0.0)], 62, INK, INK)
        words(page, (middle, 374), value, 15, BLUE, "bold", "center")
        words(page, (middle, 402), deadline, 12.5, RED, "bold", "center")
    save(fig, "figure2.png")


if __name__ == "__main__":
    draw()
