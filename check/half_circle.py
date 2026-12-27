from fractions import Fraction

from schedules import Norm, Point, distance, optimum, size, spread, widest_pair

NORM = Norm(((1018, 151), (617, 930), (-126, 1196), (-821, 748)))
START = (-378, -926)
ROBOTS = ((542, -840), (977, -215), (865, 501), (580, 814), (378, 926))


def on_circle(x: int, y: int) -> Point:
    length = size(NORM, Fraction(x), Fraction(y))
    return Point(x / length, y / length)


def main() -> None:
    points = [on_circle(*direction) for direction in (START, *ROBOTS)]
    widest = spread(NORM, *widest_pair(NORM))
    best = optimum(NORM, points, points[0], frozenset(range(1, len(points))), 1)
    for robot in points[1:]:
        print(f"distance from the start {float(distance(NORM, robot, points[0])):.4f}")
    print(f"five robots on a half circle: best time {float(best):.4f}, Lambda {float(widest):.4f}")
    if best <= widest:
        raise ValueError("the half circle is cleared in time")


if __name__ == "__main__":
    main()
