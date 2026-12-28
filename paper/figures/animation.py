from pathlib import Path

import numpy as np
from matplotlib.axes import Axes
from matplotlib.colors import to_rgb
from matplotlib.patches import Circle
from PIL import Image

from figure1 import COLORS, DEADLINE, colors, oval, square
from style import FAINT, GREEN, INK, PANEL, RED, RULE, SOFT, WHITE, Spot, canvas, disk, new_figure, set_style, words
from wake import Trip, quickest, trips

WIDTH, HEIGHT, SCREEN = 920, 500, 100
STEPS, STEP_MS, HOLD_MS = 96, 60, 2600
OUTPUT = Path(__file__).resolve().parents[2] / "assets" / "freeze-tag.gif"


def route_of(spots: list[Spot]) -> list[Trip]:
    tree, _ = quickest(spots)
    return trips(spots, tree, (0.0, 0.0), 0.0, 0)


def between(trip: Trip, now: float) -> Spot:
    done = min(1.0, (now - trip.leaves) / (trip.arrives - trip.leaves))
    return (trip.start[0] + done * (trip.end[0] - trip.start[0]), trip.start[1] + done * (trip.end[1] - trip.start[1]))


def places(route: list[Trip], now: float) -> dict[int, Spot]:
    found: dict[int, Spot] = {0: (0.0, 0.0)}
    for trip in sorted(route, key=lambda t: t.arrives):
        if trip.arrives <= now:
            found[trip.wakes] = trip.end
    for trip in sorted(route, key=lambda t: t.leaves):
        if trip.leaves <= now:
            found[trip.driver] = between(trip, now)
    return found


def draw_robots(ax: Axes, spots: list[Spot], route: list[Trip], now: float) -> None:
    tint = colors(route)
    ax.add_patch(Circle((0, 0), 1, facecolor=PANEL, edgecolor=RULE, linewidth=1.6, zorder=0))
    awake = {trip.wakes for trip in route if trip.arrives <= now}
    fills = [FAINT if robot in awake else WHITE for robot in range(1, len(spots) + 1)]
    ax.scatter([s[0] for s in spots], [s[1] for s in spots], s=80, color=fills, edgecolors=FAINT, linewidths=1.8, zorder=3)
    for trip in route:
        if trip.leaves <= now:
            here = between(trip, now)
            ax.plot([trip.start[0], here[0]], [trip.start[1], here[1]], color=tint[trip.driver], linewidth=2.2, solid_capstyle="round", zorder=2)
    for robot, here in places(route, now).items():
        ax.scatter(*here, s=95, color=tint.get(robot, SOFT), edgecolors=WHITE, linewidths=1.4, zorder=5)


def draw_bar(page: Axes, left: float, route: list[Trip], now: float) -> None:
    def at(time: float) -> float:
        return left + time * 372 / DEADLINE
    end = max(trip.arrives for trip in route)
    awake = sum(trip.arrives <= now + 1e-9 for trip in route)
    page.plot([at(0), at(DEADLINE)], [432, 432], color=RULE, linewidth=7, solid_capstyle="round", zorder=2)
    page.plot([at(0), at(min(now, end))], [432, 432], color=GREEN, linewidth=7, solid_capstyle="round", zorder=3)
    page.plot([at(DEADLINE)] * 2, [421, 443], color=RED, linewidth=2, zorder=4)
    done = awake == len(route)
    words(page, (left - 4, 458), f"all awake at {end:.2f}" if done else f"{awake} of {len(route)} woken", 11.5, GREEN if done else INK, "bold", "left")
    words(page, (left + 376, 458), "deadline 3.83", 11.5, RED, "bold", "right")


def draw_frame(sides: list[tuple[str, list[Spot], list[Trip]]], now: float) -> Image.Image:
    fig = new_figure(WIDTH, HEIGHT)
    fig.set_dpi(SCREEN)
    page = canvas(fig, WIDTH, HEIGHT)
    for k, (title, spots, route) in enumerate(sides):
        left = 44 + 460 * k
        words(page, (left - 4, 24), title, 14, INK, "bold", "left")
        ax = disk(fig, ((left + 6) / WIDTH, 1 - 414 / HEIGHT, 360 / WIDTH, 368 / HEIGHT), 1.08)
        draw_robots(ax, spots, route, now)
        draw_bar(page, left, route, now)
    words(page, (40, 485), "The first robot starts at the centre. Every robot that is reached wakes up and can drive, all at speed 1.", 10.5, SOFT, "normal", "left")
    fig.canvas.draw()
    return Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3])


def gif_palette() -> Image.Image:
    inks = [to_rgb(color) for color in dict.fromkeys((*COLORS, SOFT, RED, GREEN))]
    faded = [tuple(1 - (1 - part) * step / 16 for part in ink) for ink in inks for step in range(17)]
    plain = [to_rgb(color) for color in (PANEL, RULE, FAINT)]
    flat = [round(255 * part) for color in (*faded, *plain) for part in color]
    palette = Image.new("P", (1, 1))
    palette.putpalette(flat + [255] * (768 - len(flat)))
    return palette


def main() -> None:
    set_style()
    sides = [("Four robots, corners of a square", square(), route_of(square())),
             ("Sixteen robots in convex position", oval(), route_of(oval()))]
    palette = gif_palette()
    frames = [draw_frame(sides, step * DEADLINE / STEPS).quantize(palette=palette, dither=Image.Dither.NONE) for step in range(STEPS + 1)]
    frames[0].save(OUTPUT, save_all=True, append_images=frames[1:], duration=[STEP_MS] * STEPS + [HOLD_MS], loop=0, optimize=True)


if __name__ == "__main__":
    main()
