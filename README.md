# Four robots are the worst case: freeze-tag in convex position

One robot is awake at the centre of a disk of radius 1. The others sleep somewhere in the disk. A robot wakes another by driving
to it at speed 1, and from then on both can drive. How soon can all of them be awake?

**Four robots are the worst case when a rubber band stretched around the sleeping robots touches every one of them.** Such
robots are in **convex position**. This repository proves that in every **norm**, that is, for every way of measuring distance,
any number of them can be awake by time 1 + Λ. The number Λ depends on the norm and lies between 2√2 and 4. With ordinary
distance the time is 1 + 2√2, about 3.83.

![Four sleeping robots need time 3.83, sixteen are awake at 2.63](assets/freeze-tag.gif)

The dashed line is the rubber band. The four robots on the left need all of the time. The sixteen on the right are awake at 2.63,
because every robot that wakes up can wake others.

In 2024 Bonichon, Casteigts, Gavoille and Hanusse [conjectured](https://arxiv.org/abs/2402.03258) the same for robots anywhere in
the disk. In convex position it was known for any number of robots only with ordinary, city-block and maximum distance, and with
norms that a linear map turns into one of them. A literature search found no earlier proof for other norms. It was known that in
every norm four robots can need all of 1 + Λ.

The whole proof is in Lean 4. A small program, the kernel, checks every step, and a second, separate kernel accepts it too. The
paper has not been peer reviewed yet. Robots inside the band are not covered, so the full conjecture stays open.

The paper is [paper/paper.pdf](paper/paper.pdf). It has 10 pages. The full proof is in the appendix, which starts on page 8.

## Check it yourself

This takes a few seconds and needs only Python 3.12 or later:

```
python3 check/certificates.py 10 11 12 13 14 15 16
python3 check/schedules.py 2026 60 4 5 8 10 12 16 17 30
```

The first script checks the largest calculation of the proof, the case of 10 to 16 robots, in whole numbers. It should accept
all 126,242 steps.

The second one draws 60 random norms and placements for each listed number of robots, finds a plan for each and measures it in
exact fractions. Every plan should finish by time 1 + Λ. The number 2026 is the random seed. The larger run of the paper, 42,000
placements, is in `evidence/schedules.txt`.

To check the proof in Lean, install [elan](https://github.com/leanprover/elan) and run:

```
cd lean
lake exe cache get
LEAN_NUM_THREADS=8 lake build FreezeTag Challenge Solution
lake env lean Axioms.lean
```

The last command should list only `propext`, `Classical.choice` and `Quot.sound`.

The largest file needs 13 GB of memory. If files stop with code 137, memory ran out. Run the build again with fewer threads, and
it continues from there.

On a laptop with 14 cores and 30 GB of memory, a build from a fresh clone took 2 hours 50 minutes with a limit of 19 GB. An
earlier build with a limit of 27 GB took about 50 minutes in several runs. Both ran out of memory at first, with 5 and with 8
threads, and went on with fewer. The log is in `evidence/build.txt`.

On Linux you can also run the comparator. It checks that the proved statement is the one in `Challenge.lean` and that a second
kernel, nanoda, accepts the proof. Both tools come with this version of Lean. Install `bubblewrap`, which keeps the build in a
sandbox, and run in `lean`:

```
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator --json
```

This took almost 9 hours on the same laptop.

## What is proved

The statement is in [lean/Challenge.lean](lean/Challenge.lean), 15 lines of definitions and one theorem. Read that file
first, because no tool checks that the definitions mean what this page says.

The theorem `convex_position_sharp` says that in every norm on the plane, 1 + Λ is the least time that is enough for every finite
placement in convex position in the unit disk. Λ is half of the longest perimeter of a parallelogram inside the disk, measured in
the same norm.

The main steps of the proof are theorems too. The circle is the edge of the disk, and its length is measured in the same norm.

| Theorem | Statement |
|---|---|
| `Disk.expand_to_sphere` | Robots in convex position can be pushed out to the circle so that no two come closer |
| `Disk.perimeter_le_lambda_quadratic` | The circle has length at most 8 - (4 - Λ)² |
| `boundary_form_le_nine` | Up to 9 robots on the circle can be awake by 1 + Λ |
| `Disk.sphere_ten_to_sixteen` | The same for 10 to 16 robots on the circle |
| `Disk.convex_ge_seventeen` | The same for 17 or more robots in convex position |
| `Disk.four_attain` | Some four robots on the circle need exactly 1 + Λ |

The full names begin with `FreezeTag`, for example `FreezeTag.convex_position_sharp`.

## Files

| File | Purpose |
|---|---|
| `check/certificates.py` | Checks the certificates for 10 to 16 robots without Lean, with the standard library only |
| `check/mutations.py` | Damages 6,978 steps and confirms that `certificates.py` rejects each: `python3 check/mutations.py 10 11 12 13 14 15 16` |
| `check/schedules.py` | Finds plans for random norms and placements and measures them exactly |
| `check/half_circle.py` | The exact counterexample to our first idea, described in Section 6 of the paper |
| `lean/FreezeTag/ConvexPosition.lean` | The final theorem |
| `lean/FreezeTag/DiskConvex.lean` | Pushing robots out to the circle |
| `lean/FreezeTag/DiskPerimeter.lean` | The length of the circle |
| `lean/FreezeTag/DiskRelays.lean` | 17 robots or more |
| `lean/FreezeTag/Boundary/` | 10 to 16 robots. Programs wrote the 224 files in `Certified/` |
| `lean/FreezeTag/MainFull.lean` | 9 robots or fewer, the theorem of [freeze-tag-nine](https://github.com/miroshnichenkoai/freeze-tag-nine) with its proof |
| `lean/FreezeTag/DiskSharp.lean` | Some four robots need all of 1 + Λ |
| `evidence/` | Output of every check, and the list of papers searched |
| `paper/` | Text, figures and the script that builds the PDF |

## Reproducing the paper

```
pip install -r paper/requirements.txt
cd paper/figures && for f in figure1 figure2 figure3 figure4 animation; do python3 $f.py; done
cd .. && python3 build.py
```

`build.py` needs `pandoc`, `pdftoppm` (Poppler) and Google Chrome on macOS.

## Notes

- A robot may also lie on a straight part of the band, between two of its corners. All robots may lie on one line, and several
  may share one point.
- For robots anywhere in the disk and every norm, the conjecture was known before for up to 4 robots and for 929 or more. The
  number 929 is our calculation with the method of the 2024 paper, explained in Section 7 of our paper.
- The programs that searched for the certificates are not included. The proof does not depend on them.

## Credits

- **Artem Miroshnichenko** chose the problem, required a proof that a machine can check, asked for a proof that covers any number
  of robots after [freeze-tag-nine](https://github.com/miroshnichenkoai/freeze-tag-nine) had settled up to nine on the circle, and
  directed the work.
- **GPT 6.2 and 6.3 Astra and Claude Opus** found the proof and wrote the Lean files and the programs. Each checked the other's
  results.
