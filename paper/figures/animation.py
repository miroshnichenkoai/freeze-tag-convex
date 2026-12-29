from pathlib import Path

import numpy as np
from matplotlib.axes import Axes
from matplotlib.colors import to_rgb
from matplotlib.patches import Circle
from PIL import Image

from figure1 import LIMIT, colors, oval, square
from style import (AWAKE, DEADLINE, FAINT, FIRST, HELPER, INK, PANEL, RULE, SOFT, STARTING, WHITE, Spot, band, canvas, disk, new_figure,
                   set_style, words)
from wake import Trip, quickest, trips

WIDTH, HEIGHT, SCREEN = 920, 540, 100
STEPS, STEP_MS, START_MS, HOLD_MS = 96, 60, 1000, 2600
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
    band(ax, spots)
    awake = {trip.wakes for trip in route if trip.arrives <= now}
    asleep = [spot for robot, spot in enumerate(spots, start=1) if robot not in awake]
    left = [spot for robot, spot in enumerate(spots, start=1) if robot in awake]
    ax.scatter([s[0] for s in asleep], [s[1] for s in asleep], s=80, color=WHITE, edgecolors=INK, linewidths=1.6, zorder=3)
    ax.scatter([s[0] for s in left], [s[1] for s in left], s=80, color=FAINT, edgecolors=FAINT, linewidths=1.6, zorder=3)
    for trip in route:
        if trip.leaves <= now:
            here = between(trip, now)
            ax.plot([trip.start[0], here[0]], [trip.start[1], here[1]], color=tint[trip.driver], linewidth=2.2, solid_capstyle="round", zorder=2)
    for robot, here in places(route, now).items():
        ax.scatter(*here, s=95, color=tint.get(robot, AWAKE), edgecolors=WHITE, linewidths=1.4, zorder=5)


def draw_bar(page: Axes, left: float, route: list[Trip], now: float) -> None:
    def at(time: float) -> float:
        return left + time * 372 / LIMIT
    end = max(trip.arrives for trip in route)
    awake = sum(trip.arrives <= now + 1e-9 for trip in route)
    page.plot([at(0), at(LIMIT)], [448, 448], color=RULE, linewidth=7, solid_capstyle="butt", zorder=2)
    page.plot([at(0), at(min(now, end))], [448, 448], color=AWAKE, linewidth=7, solid_capstyle="butt", zorder=3)
    page.plot([at(LIMIT)] * 2, [437, 459], color=DEADLINE, linewidth=2, zorder=4)
    done = awake == len(route)
    words(page, (left, 474), f"all awake at {end:.2f}" if done else f"{awake} of {len(route)} woken", 11.5, AWAKE if done else INK, "bold", "left")
    words(page, (left + 372, 474), "deadline 3.83", 11.5, DEADLINE, "bold", "right")


def draw_frame(sides: list[tuple[str, str, list[Spot], list[Trip]]], now: float) -> Image.Image:
    fig = new_figure(WIDTH, HEIGHT)
    fig.set_dpi(SCREEN)
    page = canvas(fig, WIDTH, HEIGHT)
    for k, (title, note, spots, route) in enumerate(sides):
        left = 44 + 460 * k
        words(page, (left, 22), title, 14, INK, "bold", "left")
        words(page, (left, 46), note, 11.5, SOFT, "normal", "left")
        ax = disk(fig, (left + 186, 246), 170, 1.08)
        draw_robots(ax, spots, route, now)
        draw_bar(page, left, route, now)
    words(page, (44, 513), "Every robot that is reached wakes up and can drive too. All drive at speed 1.\nWhite: asleep. Green: awake and waiting. Grey: woken and gone to help.", 11.5, SOFT, "normal", "left")
    fig.canvas.draw()
    return Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3])


def gif_palette() -> Image.Image:
    inks = [to_rgb(color) for color in dict.fromkeys((FIRST, STARTING, HELPER, SOFT, DEADLINE, AWAKE))]
    faded = [tuple(1 - (1 - part) * step / 16 for part in ink) for ink in inks for step in range(17)]
    plain = [to_rgb(color) for color in (PANEL, RULE, FAINT, "#e4e9ec")]
    flat = [round(255 * part) for color in (*faded, *plain) for part in color]
    palette = Image.new("P", (1, 1))
    palette.putpalette(flat + [255] * (768 - len(flat)))
    return palette


def main() -> None:
    set_style()
    sides = [("Four robots need 3.83", "corners of a square on the circle", square(), route_of(square())),
             ("Sixteen robots are awake at 2.63", "not on the circle, but all touch the dashed band", oval(), route_of(oval()))]
    palette = gif_palette()
    frames = [draw_frame(sides, step * LIMIT / STEPS).quantize(palette=palette, dither=Image.Dither.NONE) for step in range(STEPS + 1)]
    frames[0].save(OUTPUT, save_all=True, append_images=frames[1:], duration=[START_MS] + [STEP_MS] * (STEPS - 1) + [HOLD_MS], loop=0, optimize=True)


if __name__ == "__main__":
    main()
