# Four robots are the worst case: freeze-tag in convex position

One robot is awake at the centre of a disk of radius 1, the others are asleep. A robot wakes another by driving to it,
and from then on both can drive. This repository proves how long that takes when the sleeping robots stand in convex
position, that is, when a rubber band stretched around them touches every one.

**Theorem.** For every norm on the plane and every finite number of robots in convex position in the unit disk, all
robots can be awake by time 1 + Λ, and no smaller deadline works for every placement. Λ is half the perimeter of the
parallelogram with the longest perimeter inside the disk: 2√2 for ordinary distance, 4 for city-block distance. Four
robots already need the full time; that part was known ([Theorem 3](https://arxiv.org/abs/2402.03258)).

This settles the convex case of a [2024 conjecture](https://arxiv.org/abs/2402.03258) (Conjecture 6 there). As far as
we know, that case was proved before only for ordinary, city-block and crane (maximum) distance; for other norms the
known results cover up to 4 robots and every number from 900 on (for some norms from a smaller number on), and our own
earlier work up to 9 robots on the unit circle. Robots inside the band are not covered, so the conjecture itself stays
open.

**Read the article: [PDF](paper/article.pdf) or [text](paper/article.md).** It starts with an example and ends with the
full proof.

![Four robots need 3.83, sixteen are awake at 2.63](paper/figures/figure1.png)

## How it works

1. Every robot is pushed out to the unit circle. No two robots come closer, so it is enough to plan for the circle.
2. The length of the circle is compared with Λ. A driver can pass at least 0.425 of the circle in time Λ.
3. For 17 robots or more, some five neighbours are close together. The first robot and the middle one of the five drive
   round the circle, the other four help. Their six routes cover the whole circle.
4. For 10 to 16 robots, we have 20 or more plans for each choice of the robot woken first. A certificate shows that they
   cannot all fail.
5. For 9 robots or fewer we use our [earlier proof](https://github.com/miroshnichenkoai/freeze-tag-nine), included here.

| File | Purpose |
|---|---|
| `paper/article.md`, `paper/article.pdf` | The article with the proof |
| `paper/build.sh`, `paper/figures/` | Draws the figures and makes the PDF |
| `lean/Challenge.lean` | The statement alone, without the proof. Read this file to see what is claimed |
| `lean/FreezeTag/ConvexPosition.lean` | The final theorem `FreezeTag.convex_position_sharp` |
| `lean/FreezeTag/DiskConvex.lean` | Step 1, pushing robots out to the circle |
| `lean/FreezeTag/DiskPerimeter.lean` | Step 2, the length of the circle |
| `lean/FreezeTag/DiskRelays.lean` | Step 3, 17 robots or more |
| `lean/FreezeTag/Boundary/` | Step 4, 10 to 16 robots, with the certificates in `Certified/` |
| `lean/FreezeTag/MainFull.lean` | Step 5, 9 robots or fewer |
| `lean/FreezeTag/DiskSharp.lean` | Four robots need the full time |
| `check/certificates.py` | Checks the certificates of step 4 without Lean |
| `check/mutations.py` | Damages the certificates and confirms that `certificates.py` notices |
| `check/schedules.py` | Finds plans for random norms and placements and measures them in exact fractions |
| `check/half_circle.py` | The exact counterexample to our first idea (Section 6 of the article) |
| `evidence/` | Output of every check named in the article; `statement.md` compares the Lean statement with the claim |

## Check it in a minute

Python 3.12 or later, no packages.

```bash
python3 -I check/certificates.py 10 11 12 13 14 15 16
```

```bash
python3 -I check/schedules.py 2026 60 4 5 8 10 12 16 17 30
```

```bash
python3 check/half_circle.py
```

```bash
python3 check/mutations.py 10 11 12 13 14 15 16
```

The arguments of `schedules.py` are the random seed, the number of placements for each size, and the sizes.

## Build the proof

Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1, both pinned. The proof builds in about 51 minutes on a laptop with 14
cores and 30 GB of memory, limited to 8 cores and 27 GB.

```bash
cd lean && lake exe cache get && LEAN_NUM_THREADS=8 lake build FreezeTag
```

The largest file needs 13 GB. If some files stop with code 137, they ran out of memory: run the build again with
`LEAN_NUM_THREADS=2`, and it continues from there.

```bash
cd lean && lake env lean Axioms.lean
```

The second command must list only `propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean.

## Who made this

Artem Miroshnichenko chose the problem, asked for a proof that covers any number of robots and that a machine can check,
and directed the work. AI models from two companies, Claude and GPT, found and wrote the proof and the programs and
checked each other's results. The search programs that proposed the certificates are not included; the certificates do
not depend on them.

MIT license.
