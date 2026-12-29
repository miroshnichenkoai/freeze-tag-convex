from math import hypot, sqrt

from matplotlib.axes import Axes
from matplotlib.patches import Circle

from style import INK, PANEL, PUSH, SOFT, WHITE, Spot, arrow, canvas, disk, dots, new_figure, region, save, set_style, words

WIDTH, HEIGHT = 1120, 430
SHOWN = 3
ROBOTS: tuple[Spot, ...] = ((-0.62, -0.18), (-0.30, -0.52), (0.16, -0.60), (0.62, -0.34), (0.74, 0.10), (0.46, 0.38),
                            (0.18, 0.66), (-0.22, 0.60), (-0.52, 0.28))


def outward(index: int) -> Spot:
    before, after = ROBOTS[index - 1], ROBOTS[(index + 1) % len(ROBOTS)]
    x, y = after[1] - before[1], before[0] - after[0]
    length = hypot(x, y)
    return x / length, y / length


def pushed(index: int) -> Spot:
    (x, y), (a, b) = ROBOTS[index], outward(index)
    along = x * a + y * b
    travel = -along + sqrt(along * along + 1 - x * x - y * y)
    return x + travel * a, y + travel * b


def ground(ax: Axes) -> None:
    ax.add_patch(Circle((0, 0), 1, facecolor=PANEL, edgecolor=SOFT, linewidth=1.6, zorder=0))
    dots(ax, [(0.0, 0.0)], 110, INK, INK)


def check(images: list[Spot]) -> None:
    for i in range(len(ROBOTS)):
        for j in range(i):
            old = hypot(ROBOTS[i][0] - ROBOTS[j][0], ROBOTS[i][1] - ROBOTS[j][1])
            new = hypot(images[i][0] - images[j][0], images[i][1] - images[j][1])
            if new < old:
                raise ValueError(f"robots {i} and {j} came closer: {old} to {new}")


def draw_line(ax: Axes, index: int) -> None:
    (x, y), (a, b) = ROBOTS[index], outward(index)
    along = x * a + y * b
    half = sqrt(1 - along * along)
    ends = [(along * a - side * half * b, along * b + side * half * a) for side in (-1, 1)]
    ax.plot([e[0] for e in ends], [e[1] for e in ends], color=INK, linewidth=1.8, linestyle=(0, (4, 3)), zorder=2)


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    images = [pushed(k) for k in range(len(ROBOTS))]
    check(images)
    left = disk(fig, (280, 248), 172, 1.05)
    ground(left)
    region(left, list(ROBOTS), "#e4e9ec", SOFT, 1.8)
    draw_line(left, SHOWN)
    for robot, image in zip(ROBOTS, images, strict=True):
        arrow(left, robot, image, PUSH, 2.2, 1)
    dots(left, list(ROBOTS), 74, WHITE, SOFT)
    right = disk(fig, (840, 248), 172, 1.05)
    ground(right)
    for i, j in ((0, 5), (2, 7)):
        right.plot([ROBOTS[i][0], ROBOTS[j][0]], [ROBOTS[i][1], ROBOTS[j][1]], color=SOFT, linewidth=2, linestyle=(0, (4, 3)), zorder=2)
        right.plot([images[i][0], images[j][0]], [images[i][1], images[j][1]], color=PUSH, linewidth=2.4, zorder=3)
    dots(right, list(ROBOTS), 50, WHITE, SOFT)
    dots(right, images, 74, PUSH, PUSH)
    words(page, (20, 22), "Push every robot out to the circle", 15, INK, "bold", "left")
    words(page, (20, 47), "away from a line that has all the others on one side", 12.5, SOFT, "normal", "left")
    words(page, (462, 226), "such a line\nfor one robot", 12.5, INK, "normal", "left")
    words(page, (580, 22), "No two robots come closer", 15, INK, "bold", "left")
    page.scatter([588], [47], s=50, color=WHITE, edgecolors=SOFT, linewidths=1.6, zorder=6)
    words(page, (602, 47), "before", 12.5, SOFT, "normal", "left")
    page.scatter([676], [47], s=74, color=PUSH, edgecolors=PUSH, linewidths=1.6, zorder=6)
    words(page, (690, 47), "after", 12.5, SOFT, "normal", "left")
    save(fig, "figure3.png")


if __name__ == "__main__":
    draw()
