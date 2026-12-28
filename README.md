# Four robots are the worst case: freeze-tag in convex position

![Four robots need time 3.83, sixteen are awake at 2.63](assets/freeze-tag.gif)

Four robots at the corners of a square (left) need the full time, 3.83. Sixteen robots (right) are awake at 2.63, because
every robot that wakes up becomes a helper.

One robot is awake at the centre of a disk of radius 1, the others are asleep. A robot wakes another by driving to it at
speed 1, and from then on both can drive. How soon can all of them be awake?

Four robots at the corners of a square need time 1 + 2√2, about 3.83. Bonichon, Casteigts, Gavoille and Hanusse
[conjectured in 2024](https://arxiv.org/abs/2402.03258) that no number of robots needs more. They expect the same for every
way of measuring distance, that is, for every norm. The time is then 1 + Λ, where Λ depends on the norm and lies between 2√2
and 4.

This repository proves the conjecture for robots in convex position, that is, when a rubber band stretched around the
sleeping robots touches every one. **In every norm, any number of such robots can be awake by time 1 + Λ.** Before, this was
known for every number of robots only with ordinary, city-block and maximum distance, and with norms that a linear change of
coordinates turns into one of them. That four robots need the full time was known for every norm.

The whole proof is in Lean 4. Two separate kernels, the programs that check every step, accept it. A literature search found
no earlier proof for other norms. The paper has not been peer reviewed yet. Robots inside the band are not covered, so the
full conjecture stays open.

The paper is [paper/paper.pdf](paper/paper.pdf). It has 9 pages. The full proof is in the appendix, on the
last two.

## Check it yourself

This takes a few seconds and needs only Python 3.12 or later:

```
python3 check/certificates.py 10 11 12 13 14 15 16
python3 check/schedules.py 2026 60 4 5 8 10 12 16 17 30
```

The first script checks the largest calculation of the proof, the case of 10 to 16 robots, in whole numbers. It should accept
all 126,242 steps. The second one draws 60 random norms and placements for each listed size, finds a plan for each and
measures it in exact fractions. Every plan should meet the deadline. The number 2026 is the random seed. The larger
run of the paper, 42,000 placements, is in `evidence/schedules.txt`.

To check the proof in Lean, install [elan](https://github.com/leanprover/elan) and run:

```
cd lean
lake exe cache get
LEAN_NUM_THREADS=8 lake build FreezeTag Challenge Solution
lake env lean Axioms.lean
```

If files stop with code 137, memory ran out. Run the build again with fewer threads, and it continues from there. The
largest file needs 13 GB. On a laptop with 14 cores and 30 GB of memory, limited to 8 cores and 19 GB, a build from a fresh
clone took 2 hours 50 minutes. It ran out of memory on 10 files with 5 threads and finished with 1 thread. An earlier build
with 27 GB and up to 8 threads took about 50 minutes in several runs. The log is in `evidence/build.txt`.

The last command should list only `propext`, `Classical.choice` and `Quot.sound`.

On Linux you can also compare the proved statement with the one in `Challenge.lean` and check the proof with a second kernel,
nanoda. Both tools come with this version of Lean. Install `bubblewrap`, which keeps the build in a sandbox, and run in `lean`:

```
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator --json
```

This took almost 9 hours on the same laptop.

## What is proved

The statement is in [lean/Challenge.lean](lean/Challenge.lean), 15 lines of definitions and one theorem. Read that file
first, because no tool checks that the definitions mean what this page says.

| Theorem | Statement |
|---|---|
| `convex_position_sharp` | In every norm on the plane, 1 + Λ is the least time that is enough for every finite placement in convex position |

The main steps of the proof are theorems too:

| Theorem | Statement |
|---|---|
| `Disk.expand_to_sphere` | Robots in convex position can be pushed out to the unit circle so that no two come closer |
| `Disk.perimeter_le_lambda_quadratic` | The unit circle has length at most 8 - (4 - Λ)² |
| `boundary_form_le_nine` | Up to 9 robots on the circle are awake by 1 + Λ |
| `Disk.sphere_ten_to_sixteen` | The same for 10 to 16 robots on the circle |
| `Disk.convex_ge_seventeen` | The same for 17 or more robots in convex position |
| `Disk.four_attain` | Some four robots on the circle need exactly 1 + Λ |

All names start with `FreezeTag.`.

## Files

| File | Purpose |
|---|---|
| `check/certificates.py` | Checks the certificates for 10 to 16 robots without Lean, standard library only |
| `check/mutations.py` | Damages 6,978 steps and confirms that `certificates.py` rejects each: `python3 check/mutations.py 10 11 12 13 14 15 16` |
| `check/schedules.py` | Finds plans for random norms and placements and measures them exactly |
| `check/half_circle.py` | The exact counterexample to our first idea, Section 6 of the paper |
| `lean/FreezeTag/ConvexPosition.lean` | The final theorem |
| `lean/FreezeTag/DiskConvex.lean` | Pushing robots out to the circle |
| `lean/FreezeTag/DiskPerimeter.lean` | The length of the circle |
| `lean/FreezeTag/DiskRelays.lean` | 17 robots or more |
| `lean/FreezeTag/Boundary/` | 10 to 16 robots. The 224 files in `Certified/` were written by programs |
| `lean/FreezeTag/MainFull.lean` | 9 robots or fewer, the theorem of [freeze-tag-nine](https://github.com/miroshnichenkoai/freeze-tag-nine) with its proof |
| `lean/FreezeTag/DiskSharp.lean` | Four robots need the full time |
| `evidence/` | Output of every check, and the list of papers searched |
| `paper/` | Text, figures and the script that builds the PDF |

## Reproducing the paper

```
pip install -r paper/requirements.txt
cd paper/figures && for f in figure1 figure2 figure3 figure4 animation; do python3 $f.py; done
cd .. && python3 build.py
```

`build.py` needs `pandoc` and Google Chrome on macOS.

## Notes

- Robots may also stand in the middle of a side of the band, all on one line, or several at one point.
- For other norms the known results cover up to 4 robots and every number from 929 on. The number 929 is our calculation with
  the method of Proposition 15 of the 2024 paper. Section 7 of our paper says why it is not 900, as the printed formula gives.
- The programs that searched for the certificates are not included. The proof does not depend on them.

## Credits

- **Artem Miroshnichenko** chose the problem, required a proof that a machine can check, asked for a proof that covers any
  number of robots after the case of nine, and directed the work.
- **GPT 6.2 and 6.3 Astra and Claude Opus** found the proof and wrote the Lean files and the programs. Each checked the other's
  results.
