import sys
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations_with_replacement
from math import atan2, cos, pi, sin
from random import Random
from typing import NamedTuple

HELPERS = 8


class Point(NamedTuple):
    x: Fraction
    y: Fraction


class Spot(NamedTuple):
    x: float
    y: float


class Norm(NamedTuple):
    sides: tuple[tuple[int, int], ...]


class Tree(NamedTuple):
    robot: int
    branches: tuple["Tree", ...]


class Helper(NamedTuple):
    robot: int
    budget: float


class Block(NamedTuple):
    end: int
    entry: int


class Outcome(NamedTuple):
    robots: int
    placements: int
    unsolved: int
    smallest_spare: Fraction
    smallest_lambda: Fraction
    largest_lambda: Fraction


def size(norm: Norm, x: Fraction, y: Fraction) -> Fraction:
    return max(abs(a * x + b * y) for a, b in norm.sides)


def rough(norm: Norm, x: float, y: float) -> float:
    return max(abs(a * x + b * y) for a, b in norm.sides)


def corners(norm: Norm) -> list[Point]:
    lines = [*norm.sides, *((-a, -b) for a, b in norm.sides)]
    found: set[Point] = set()
    for i, (a, b) in enumerate(lines):
        for c, d in lines[i + 1:]:
            if a * d - b * c:
                p = Point(Fraction(d - b, a * d - b * c), Fraction(a - c, a * d - b * c))
                if size(norm, p.x, p.y) == 1:
                    found.add(p)
    return sorted(found, key=lambda p: atan2(p.y, p.x))


def spread(norm: Norm, u: Point, v: Point) -> Fraction:
    return size(norm, u.x + v.x, u.y + v.y) + size(norm, u.x - v.x, u.y - v.y)


def widest_pair(norm: Norm) -> tuple[Point, Point]:
    return max(combinations_with_replacement(corners(norm), 2), key=lambda pair: spread(norm, *pair))


def distance(norm: Norm, p: Point, q: Point) -> Fraction:
    return size(norm, p.x - q.x, p.y - q.y)


def last_wake(norm: Norm, points: list[Point], tree: Tree, at: Point) -> Fraction:
    here = points[tree.robot]
    later = [last_wake(norm, points, branch, here) for branch in tree.branches]
    return distance(norm, here, at) + max(later, default=Fraction(0))


def robots_in(tree: Tree) -> list[int]:
    return [tree.robot, *(r for branch in tree.branches for r in robots_in(branch))]


def hang(robot: int, *branches: Tree | None) -> Tree:
    return Tree(robot, tuple(branch for branch in branches if branch is not None))


def walk(route: list[int], carried: dict[int, Tree]) -> Tree | None:
    tree: Tree | None = None
    for robot in reversed(route):
        tree = hang(robot, tree, carried.get(robot))
    return tree


def reach(gap: list[list[float]], start: int, route: list[int], budget: float) -> list[Helper]:
    met: list[Helper] = []
    here, left = start, budget
    for robot in route:
        left -= gap[here][robot]
        if left < 0:
            break
        met.append(Helper(robot, left))
        here = robot
    return met


def farthest(gap: list[list[float]], helper: Helper, far: list[int], first: int) -> Block:
    best = Block(first, first)
    back = 0.0
    for entry in range(first, len(far)):
        back += gap[far[entry - 1]][far[entry]] if entry > first else 0.0
        left = helper.budget - gap[helper.robot][far[entry]]
        if left < back:
            continue
        end = entry + 1 + len(reach(gap, far[entry], far[entry + 1:], left))
        if end > best.end:
            best = Block(end, entry)
    return best


def share_out(gap: list[list[float]], helpers: list[Helper], far: list[int]) -> dict[int, Tree] | None:
    states: dict[int, tuple[int, dict[int, Tree]]] = {0: (0, {})}
    for mask in range(1 << len(helpers)):
        if mask not in states:
            continue
        done, carried = states[mask]
        if done == len(far):
            return carried
        for k, helper in enumerate(helpers):
            if mask >> k & 1:
                continue
            block = farthest(gap, helper, far, done)
            following = mask | 1 << k
            if block.end > done and block.end > states.get(following, (done, {}))[0]:
                tree = hang(far[block.entry], walk(far[done:block.entry][::-1], {}),
                            walk(far[block.entry + 1:block.end], {}))
                states[following] = (block.end, {**carried, helper.robot: tree})
    return None


def schedule_from(gap: list[list[float]], ring: list[int], budget: float) -> Tree | None:
    start, others = ring[0], ring[1:]
    ahead = reach(gap, start, others, budget)
    behind = reach(gap, start, others[len(ahead):][::-1], budget)
    far = others[len(ahead):len(others) - len(behind)]
    helpers = sorted([*ahead, *behind], key=lambda h: -h.budget)[:HELPERS]
    carried = share_out(gap, helpers, far)
    if carried is None:
        return None
    return hang(start, walk([h.robot for h in ahead], carried), walk([h.robot for h in behind], carried))


def schedule(norm: Norm, points: list[Point], deadline: Fraction) -> Tree | None:
    spots = [Spot(float(p.x), float(p.y)) for p in points]
    gap = [[rough(norm, p.x - q.x, p.y - q.y) for q in spots] for p in spots]
    middle = Spot(sum(p.x for p in spots) / len(spots), sum(p.y for p in spots) / len(spots))
    order = sorted(range(len(points)), key=lambda i: atan2(spots[i].y - middle.y, spots[i].x - middle.x))
    for turn in range(len(order)):
        ring = order[turn:] + order[:turn]
        budget = float(deadline) - rough(norm, *spots[ring[0]]) + 1e-12
        tree = schedule_from(gap, ring, budget)
        if tree is not None and last_wake(norm, points, tree, Point(Fraction(0), Fraction(0))) <= deadline:
            return tree
    return None


def uneven_norm(random: Random) -> Norm:
    count = random.randint(2, 7)
    while True:
        sides = tuple((random.randint(-9, 9), random.randint(-9, 9)) for _ in range(count))
        if any(a * d - b * c for a, b in sides for c, d in sides):
            return Norm(sides)


def round_norm(random: Random) -> Norm:
    count = random.randint(4, 8)
    unevenness = random.choice((0.0, 0.02, 0.1))
    turn = random.uniform(0, pi)
    sides: list[tuple[int, int]] = []
    for k in range(count):
        angle = turn + pi * (k + random.uniform(-unevenness, unevenness)) / count
        scale = 1000 * (1 + random.uniform(-unevenness, unevenness))
        sides.append((round(scale * cos(angle)), round(scale * sin(angle))))
    return Norm(tuple(sides))


def random_norm(random: Random) -> Norm:
    return round_norm(random) if random.random() < 0.5 else uneven_norm(random)


def on_circle(norm: Norm, random: Random) -> Point:
    while True:
        x, y = random.randint(-60, 60), random.randint(-60, 60)
        if x or y:
            length = size(norm, Fraction(x), Fraction(y))
            return Point(x / length, y / length)


def convex_placement(norm: Norm, robots: int, random: Random) -> list[Point]:
    if random.random() < 0.4:
        return [on_circle(norm, random) for _ in range(robots)]
    shape = random_norm(random)
    centre = on_circle(norm, random)
    depth = Fraction(random.randint(0, 9), 10)
    room = (1 - depth) / max(size(norm, p.x, p.y) for p in corners(shape))
    rim = [on_circle(shape, random) for _ in range(robots)]
    return [Point(depth * centre.x + room * p.x, depth * centre.y + room * p.y) for p in rim]


def trial(robots: int, placements: int, seed: int) -> Outcome:
    random = Random(f"{seed}/{robots}")
    unsolved = 0
    smallest = Fraction(4)
    lambdas: list[Fraction] = []
    for _ in range(placements):
        norm = random_norm(random)
        lambdas.append(spread(norm, *widest_pair(norm)))
        deadline = 1 + lambdas[-1]
        points = convex_placement(norm, robots, random)
        tree = schedule(norm, points, deadline)
        if tree is None:
            unsolved += 1
            continue
        if sorted(robots_in(tree)) != list(range(robots)):
            raise ValueError(f"the schedule wakes {sorted(robots_in(tree))}, not {robots} robots")
        smallest = min(smallest, deadline - last_wake(norm, points, tree, Point(Fraction(0), Fraction(0))))
    return Outcome(robots, placements, unsolved, smallest, min(lambdas), max(lambdas))


def optimum(norm: Norm, points: list[Point], at: Point, asleep: frozenset[int], awake: int) -> Fraction:
    if not asleep:
        return Fraction(0)
    if awake == 1:
        return min(distance(norm, points[r], at) + optimum(norm, points, points[r], asleep - {r}, 2) for r in asleep)
    members = sorted(asleep)
    halves = [frozenset(m for k, m in enumerate(members) if mask >> k & 1) for mask in range(1 << len(members))]
    return min(max(optimum(norm, points, at, half, 1), optimum(norm, points, at, asleep - half, 1)) for half in halves)


def four_are_enough(norms: int, seed: int) -> int:
    random = Random(f"{seed}/four")
    for _ in range(norms):
        norm = random_norm(random)
        u, v = widest_pair(norm)
        points = [u, v, Point(-u.x, -u.y), Point(-v.x, -v.y)]
        best = optimum(norm, points, Point(Fraction(0), Fraction(0)), frozenset(range(4)), 1)
        if best != 1 + spread(norm, u, v):
            raise ValueError(f"four robots in the norm {norm.sides} need {best}, not {1 + spread(norm, u, v)}")
    return norms


def main(seed: int, placements: int, sizes: list[int]) -> None:
    norms = four_are_enough(placements, seed)
    print(f"four robots at u, -u, v, -v need exactly 1 + Lambda in {norms} of {norms} random norms")
    with ProcessPoolExecutor(max_workers=4) as pool:
        outcomes = list(pool.map(trial, sizes, [placements] * len(sizes), [seed] * len(sizes)))
    for o in outcomes:
        print(f"{o.robots} robots: {o.placements - o.unsolved} of {o.placements} placements woken by 1 + Lambda, "
              f"smallest spare time {float(o.smallest_spare):.4f}, "
              f"Lambda from {float(o.smallest_lambda):.4f} to {float(o.largest_lambda):.4f}")


if __name__ == "__main__":
    main(int(sys.argv[1]), int(sys.argv[2]), [int(size) for size in sys.argv[3:]])
