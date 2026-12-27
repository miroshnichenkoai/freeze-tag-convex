from math import hypot, sqrt

from matplotlib.patches import Circle

from style import BLUE, FAINT, GREEN, INK, ORANGE, PANEL, SOFT, WHITE, Spot, arrow, canvas, disk, dots, new_figure, region, save, set_style, words

WIDTH, HEIGHT = 1120, 520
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


def draw() -> None:
    set_style()
    fig = new_figure(WIDTH, HEIGHT)
    page = canvas(fig, WIDTH, HEIGHT)
    images = [pushed(k) for k in range(len(ROBOTS))]
    for i in range(len(ROBOTS)):
        for j in range(i):
            old = hypot(ROBOTS[i][0] - ROBOTS[j][0], ROBOTS[i][1] - ROBOTS[j][1])
            new = hypot(images[i][0] - images[j][0], images[i][1] - images[j][1])
            if new < old:
                raise ValueError(f"robots {i} and {j} came closer: {old} to {new}")
    left = disk(fig, (0.01, 0.02, 0.46, 0.84), 1.12)
    left.add_patch(Circle((0, 0), 1, facecolor=PANEL, edgecolor=SOFT, linewidth=1.6, zorder=0))
    region(left, list(ROBOTS), "#e3eefb", BLUE, 1.8)
    for robot, image in zip(ROBOTS, images, strict=True):
        arrow(left, robot, image, ORANGE, 2.2, 1)
    dots(left, list(ROBOTS), 70, WHITE, BLUE)
    right = disk(fig, (0.53, 0.02, 0.46, 0.84), 1.12)
    right.add_patch(Circle((0, 0), 1, facecolor=PANEL, edgecolor=SOFT, linewidth=1.6, zorder=0))
    pairs = ((0, 5), (2, 7))
    for i, j in pairs:
        right.plot([ROBOTS[i][0], ROBOTS[j][0]], [ROBOTS[i][1], ROBOTS[j][1]], color=BLUE, linewidth=2, linestyle=(0, (4, 3)), zorder=2)
        right.plot([images[i][0], images[j][0]], [images[i][1], images[j][1]], color=ORANGE, linewidth=2.4, zorder=3)
    dots(right, list(ROBOTS), 34, WHITE, FAINT)
    dots(right, images, 70, WHITE, ORANGE)
    dots(right, [(0.0, 0.0)], 62, INK, INK)
    words(page, (22, 30), "Push every robot out to the circle", 15, INK, "bold", "left")
    words(page, (22, 58), "away from the band, across the line through the robot", 12.5, SOFT, "normal", "left")
    words(page, (602, 30), "No two robots come closer", 15, INK, "bold", "left")
    words(page, (602, 58), "orange: new distances, blue: old ones", 12.5, SOFT, "normal", "left")
    save(fig, "figure3.png")


if __name__ == "__main__":
    draw()
