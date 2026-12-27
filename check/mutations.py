import random
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from typing import NamedTuple

from certificates import Clause, Step, established, failure_blocks, read_atoms, read_steps


class Tally(NamedTuple):
    robots: int
    tried: Counter[str]
    rejected: Counter[str]


def heavier(step: Step) -> Step:
    weights = list(step.numbers)
    weights[1] += 1
    return step._replace(numbers=tuple(weights))


def shifted(step: Step) -> Step:
    return step._replace(numbers=(*step.numbers[:-1], step.numbers[-1] ^ 1))


def shortened(step: Step) -> Step:
    return step._replace(hints=step.hints[:-1])


DAMAGE = {"conflict": heavier, "useRow": shifted, "derive": shortened}


def accepted(step: Step, index: int, blocks: list, atoms: list, clauses: list[Clause]) -> bool:
    try:
        established(step, index, blocks, atoms, clauses)
    except ValueError:
        return False
    return True


def damaged(n: int) -> Tally:
    blocks, atoms, steps = failure_blocks(n), read_atoms(n), read_steps(n)
    clauses: list[Clause] = []
    tried: Counter[str] = Counter()
    rejected: Counter[str] = Counter()
    chosen = set(random.Random(n).sample(range(len(steps)), 1000))
    for index, step in enumerate(steps):
        if index in chosen and step.kind in DAMAGE:
            tried[step.kind] += 1
            rejected[step.kind] += not accepted(DAMAGE[step.kind](step), index, blocks, atoms, clauses)
        clauses.append(established(step, index, blocks, atoms, clauses))
    return Tally(n, tried, rejected)


def main(sizes: list[int]) -> None:
    with ProcessPoolExecutor(max_workers=4) as pool:
        tallies = list(pool.map(damaged, sizes))
    for t in tallies:
        print(f"{t.robots} robots: " + ", ".join(f"{kind} {t.rejected[kind]} of {t.tried[kind]}" for kind in DAMAGE) + " damaged steps rejected")
    print(f"total {sum(sum(t.rejected.values()) for t in tallies)} of {sum(sum(t.tried.values()) for t in tallies)}")


if __name__ == "__main__":
    main([int(size) for size in sys.argv[1:]])
