import re
import sys
from collections.abc import Iterator
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from typing import NamedTuple

TURN = 16800
WALK = 7140
EARLY = 2100
HALF = 8400
SPARE = 105
RELAY = 5936

CERTIFIED = Path(__file__).resolve().parent.parent / "lean/FreezeTag/Boundary/Certified"

Vector = tuple[int, ...]


class Inequality(NamedTuple):
    coefficients: Vector
    constant: int
    strict: bool


Option = tuple[Inequality, ...]
Block = tuple[Option, ...]
Clause = tuple[int, ...]


class Step(NamedTuple):
    kind: str
    numbers: tuple[int, ...]
    hints: tuple[int, ...]


class Affine(NamedTuple):
    coefficients: Vector
    constant: int


class Verdict(NamedTuple):
    robots: int
    blocks: int
    options: int
    conflicts: int
    derived: int
    steps: int


def add(f: Affine, g: Affine) -> Affine:
    return Affine(tuple(a + b for a, b in zip(f.coefficients, g.coefficients, strict=True)), f.constant + g.constant)


def minus(f: Affine, g: Affine) -> Affine:
    return Affine(tuple(a - b for a, b in zip(f.coefficients, g.coefficients, strict=True)), f.constant - g.constant)


def number(n: int, value: int) -> Affine:
    return Affine((0,) * n, value)


def clock(n: int, i: int) -> Affine:
    return Affine(tuple(int(k == i and i > 0) for k in range(n)), 0)


def ahead(n: int, start: int, steps: int) -> Affine:
    lap = TURN if start + steps >= n else 0
    return add(minus(clock(n, (start + steps) % n), clock(n, start)), number(n, lap))


def away(n: int, start: int, steps: int, forward: bool) -> Affine:
    return ahead(n, start, steps) if forward else minus(number(n, TURN), ahead(n, start, n - steps))


def at_most(f: Affine, g: Affine) -> Inequality:
    gap = minus(g, f)
    return Inequality(gap.coefficients, gap.constant, False)


def below(f: Affine, g: Affine) -> Inequality:
    gap = minus(g, f)
    return Inequality(gap.coefficients, gap.constant, True)


def shortest_first(n: int) -> Block:
    return (tuple(row for i in range(n) for row in (
        at_most(number(n, 0), ahead(n, i, 1)), at_most(ahead(n, 0, 1), ahead(n, i, 1)))),)


def side_fails(n: int, start: int) -> Block:
    def option(forward: bool, j: int, k: int) -> Option:
        first, near, last = (away(n, start, s, forward) for s in (1, j, k))
        within = at_most if forward else below
        return (at_most(first, number(n, WALK)), below(number(n, WALK), near), within(last, number(n, HALF)),
                below(number(n, EARLY - SPARE), minus(add(first, last), near)))
    return tuple(option(forward, j, k) for forward in (True, False) for j in range(1, n) for k in range(j + 1, n))


def helpers_run_out(n: int, start: int) -> Block:
    return tuple(
        (below(number(n, WALK), ahead(n, start, a)), below(ahead(n, start, b), number(n, TURN - WALK)),
         below(number(n, EARLY), away(n, start, j + 1, True)),
         below(number(n, EARLY), away(n, start, b + 1 - a - j, False)))
        for a in range(1, n) for b in range(a, n) for j in range(b + 1 - a))


def split_fails(n: int, start: int, j: int, forward: bool) -> Block:
    target, first = ahead(n, start, j), away(n, start, 1, forward)
    bound = number(n, EARLY - (HALF - WALK) - SPARE)
    return ((at_most(target, number(n, WALK)),), (at_most(number(n, TURN - WALK), target),),
            (below(bound, minus(add(first, target), number(n, HALF))),),
            (below(bound, minus(add(first, number(n, HALF)), target)),))


def total(n: int, forms: list[Affine]) -> Affine:
    result = number(n, 0)
    for form in forms:
        result = add(result, form)
    return result


def pairs_fail(parity: int) -> Block:
    starts = [(parity + 2 * k) % 14 for k in range(7)]
    wide = below(number(14, TURN // 7), total(14, [ahead(14, i, 1) for i in starts]))
    each = [row for i in starts for row in (
        below(number(14, TURN // 25), ahead(14, i, 1)), below(number(14, TURN // 6), ahead(14, i, 2)))]
    return tuple((row,) for row in [wide, *each])


def shortcut_fails() -> Block:
    return tuple((row,) for i in range(14) for row in (
        below(number(14, EARLY), ahead(14, i, 1)), below(number(14, WALK), ahead(14, i, 5)),
        below(number(14, 7000), add(ahead(14, i, 4), ahead(14, i, 1))), below(number(14, HALF), ahead(14, i, 6))))


def relays_fail(n: int, start: int) -> Block:
    return ((below(number(n, RELAY), add(ahead(n, start, 4), ahead(n, (start + 1) % n, 2))),),)


def failure_blocks(n: int) -> list[Block]:
    result = [shortest_first(n)]
    for i in range(n):
        result += [side_fails(n, i), helpers_run_out(n, i)]
        result += [split_fails(n, i, j, forward) for j in range(1, n) for forward in (True, False)]
    if n == 14:
        result += [pairs_fail(0), pairs_fail(1), shortcut_fails()]
    if n >= 13:
        result += [relays_fail(n, i) for i in range(n)]
    return result


def integers(text: str) -> tuple[int, ...]:
    return tuple(int(m) for m in re.findall(r"-?\d+", text))


def digits(word: int, count: int) -> tuple[int, ...]:
    return tuple(word >> 16 * k & 0xFFFF for k in range(count))


def unpacked(text: str) -> tuple[int, ...]:
    packed = re.search(r"packedHints \[([^\]]*)\] (\d+) (\w+)", text)
    if packed is None:
        return integers(text)
    words = [int(word, 0) for word in packed[1].split(",") if word]
    return tuple(d for word in words for d in digits(word, 16)) + digits(int(packed[3], 0), int(packed[2]))


def read_atoms(n: int) -> list[Vector]:
    text = (CERTIFIED / f"N{n}/Atoms.lean").read_text()
    body = text.split("def pool : Pool := #[", 1)[1]
    return [integers(m) for m in re.findall(r"\[([^\[\]]*)\]", body)]


def read_steps(n: int) -> list[Step]:
    pattern = re.compile(r"\.(choose|useRow|conflict|derive)\b([^.]*)")
    steps: list[Step] = []
    for path in sorted((CERTIFIED / f"N{n}").glob("Data*.lean")):
        for kind, rest in pattern.findall(path.read_text().split(": Array Step", 1)[1]):
            rest = rest.split("def ", 1)[0]
            if kind == "derive":
                target, hints = re.findall(r"\([^()]*\)|\[[^\]]*\]", rest)
                steps.append(Step(kind, integers(target), unpacked(hints)))
            else:
                steps.append(Step(kind, integers(rest), ()))
    return steps


def paired(a: int, b: int) -> int:
    return b * b + a if a < b else a * a + a + b


def choice(block: int, option: int) -> int:
    return 2 * (2 * paired(block, option) + 1)


def opposite(literal: int) -> int:
    return literal ^ 1


def atom_inequality(atoms: list[Vector], literal: int) -> Inequality:
    constant, *coefficients = atoms[literal // 4]
    if literal % 2 == 0:
        return Inequality(tuple(coefficients), constant, False)
    return Inequality(tuple(-c for c in coefficients), -constant, True)


def contradictory(atoms: list[Vector], terms: list[tuple[int, int]]) -> bool:
    rows = [(atom_inequality(atoms, literal), weight) for literal, weight in terms]
    if any(weight < 0 or literal // 2 % 2 for literal, weight in terms):
        return False
    summed = [sum(w * c for c, w in column) for column in zip(*(
        [(c, w) for c in row.coefficients] for row, w in rows), strict=True)]
    constant = sum(w * row.constant for row, w in rows)
    strict = any(row.strict and w > 0 for row, w in rows)
    return not any(summed) and (constant < 0 or (constant == 0 and strict))


def follows(target: Clause, premises: Iterator[Clause]) -> bool:
    false = set(target)
    for clause in premises:
        open_literals = {literal for literal in clause if literal not in false}
        if not open_literals:
            return True
        if len(open_literals) > 1:
            return False
        false.add(opposite(open_literals.pop()))
    return False


def established(step: Step, index: int, blocks: list[Block], atoms: list[Vector], clauses: list[Clause]) -> Clause:
    match step.kind:
        case "choose":
            block, count = step.numbers
            if count != len(blocks[block]):
                raise ValueError(f"step {index}: block {block} has {len(blocks[block])} options, not {count}")
            return tuple(choice(block, j) for j in range(count))
        case "useRow":
            block, option, row, literal = step.numbers
            if literal // 2 % 2 or blocks[block][option][row] != atom_inequality(atoms, literal):
                raise ValueError(f"step {index}: inequality {block}, {option}, {row} differs from literal {literal}")
            return (opposite(choice(block, option)), literal)
        case "conflict":
            terms = list(zip(step.numbers[::2], step.numbers[1::2], strict=True))
            if not contradictory(atoms, terms):
                raise ValueError(f"step {index}: the weighted sum is not a contradiction: {terms}")
            return tuple(opposite(literal) for literal, _ in terms)
        case "derive":
            if any(hint >= index for hint in step.hints):
                raise ValueError(f"step {index}: a hint points forward")
            if not follows(step.numbers, (clauses[hint] for hint in step.hints)):
                raise ValueError(f"step {index}: unit propagation does not reach a conflict")
            return step.numbers
        case _:
            raise ValueError(f"step {index}: unknown kind {step.kind}")


def verify(n: int) -> Verdict:
    blocks, atoms, steps = failure_blocks(n), read_atoms(n), read_steps(n)
    clauses: list[Clause] = []
    for index, step in enumerate(steps):
        clauses.append(established(step, index, blocks, atoms, clauses))
    if clauses[-1] != ():
        raise ValueError(f"{n} robots: the last step is not the empty clause")
    kinds = [step.kind for step in steps]
    return Verdict(n, len(blocks), sum(len(b) for b in blocks), kinds.count("conflict"), kinds.count("derive"), len(steps))


def main(sizes: list[int]) -> None:
    with ProcessPoolExecutor(max_workers=4) as pool:
        verdicts = list(pool.map(verify, sizes))
    for v in verdicts:
        print(f"{v.robots} robots: {v.blocks} alternatives with {v.options} options; {v.conflicts} linear contradictions, "
              f"{v.derived} derived clauses, {v.steps} steps, accepted")
    print(f"all {sum(v.steps for v in verdicts)} steps accepted")


if __name__ == "__main__":
    main([int(size) for size in sys.argv[1:]])
