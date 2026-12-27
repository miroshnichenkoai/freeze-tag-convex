import sys
from math import hypot
from pathlib import Path
from typing import NamedTuple

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "check"))

from schedules import Tree, schedule_from  # noqa: E402

Spot = tuple[float, float]


class Trip(NamedTuple):
    driver: int
    start: Spot
    end: Spot
    leaves: float
    arrives: float
    wakes: int


def gaps(spots: list[Spot]) -> list[list[float]]:
    return [[hypot(p[0] - q[0], p[1] - q[1]) for q in spots] for p in spots]


def finish(gap: list[list[float]], tree: Tree) -> float:
    return max((gap[tree.robot][b.robot] + finish(gap, b) for b in tree.branches), default=0.0)


def quickest(spots: list[Spot]) -> tuple[Tree, float]:
    gap = gaps(spots)
    count = len(spots)
    found: list[tuple[float, Tree]] = []
    for turn in range(count):
        ring = [(turn + k) % count for k in range(count)]
        root = hypot(*spots[turn])
        low, high = 0.0, 6.0
        for _ in range(30):
            middle = (low + high) / 2
            tree = schedule_from(gap, ring, middle)
            if tree is None:
                low = middle
            else:
                high = middle
                found.append((root + finish(gap, tree), tree))
    time, tree = min(found, key=lambda pair: pair[0])
    return tree, time


def trips(spots: list[Spot], tree: Tree, at: Spot, clock: float, driver: int) -> list[Trip]:
    here = spots[tree.robot]
    arrives = clock + hypot(here[0] - at[0], here[1] - at[1])
    first = [Trip(driver, at, here, clock, arrives, tree.robot + 1)]
    for branch, mover in zip(tree.branches, (driver, tree.robot + 1), strict=False):
        first += trips(spots, branch, here, arrives, mover)
    return first
