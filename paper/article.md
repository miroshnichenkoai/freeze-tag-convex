# Four Robots Are the Worst Case. How long it takes to wake any number of robots in convex position

Repository: https://github.com/miroshnichenkoai/freeze-tag-convex

Main theorem, checked in Lean 4: `FreezeTag.convex_position_sharp`

## Abstract

One robot is awake and the others are asleep. The awake robot drives to a sleeping one and wakes it by touch. From then on both can drive and wake others. The **freeze-tag problem** (reference 4) asks how soon everyone can be awake.

Let the first robot stand at the centre of a disk of radius 1, let the others sleep anywhere in the disk, and let every robot drive at speed 1. Four sleeping robots at the corners of the largest square in the disk need time 1 + 2√2, about 3.83. In 2024 [Bonichon, Casteigts, Gavoille and Hanusse](https://arxiv.org/abs/2402.03258) conjectured that no number of robots needs more. They expect the same for every way of measuring distance, with 2√2 replaced by a number Λ that depends on it.

**We prove this for robots in convex position.** Stretch a rubber band around the sleeping robots: they are in convex position if every one of them touches the band. The theorem holds for any number of robots and any norm (a way of measuring distance, Section 2). As far as we know, it was proved before only for ordinary, city-block and crane distance, and for other norms only for up to 4 robots and for 900 or more (Section 2).

**A computer checked the whole proof.** It is written in Lean 4, where a small program verifies every step. A separate Python program repeats the largest calculation.

Robots inside the band are not covered, so the full conjecture stays open.

## 1. One example, step by step

![Figure 1](figures/figure1.png)

*Figure 1. The black dot is the first robot. The number beside a robot is the time it wakes up, and each colour is one driver. The bars show the same times. A faster plan for sixteen robots may exist.*

**Four robots.** The first robot reaches a corner at time 1.00. Now two robots can drive and three are asleep. Two drivers cannot wake three robots with one trip each, so one of them starts a chain of two more trips. Every trip between corners is at least √2 ≈ 1.414 long, the side of the square. So the last robot wakes at 1 + 2√2 ≈ 3.83 or later, whatever the plan.

**Sixteen robots.** More robots look like more work, but every robot that wakes up becomes a helper. At time 1.41 six robots are already driving. Four of them cross the disk and wake robots on the far side. Everyone is awake at 2.63.

Large groups have many helpers, and groups smaller than four have little work. Sizes up to 9 were settled in our earlier work. The hardest to prove were the next ones, 10 to 16.

## 2. The result

**Norms.** A norm is a rule that gives the length of every move. Its unit disk, the set of points at distance at most 1 from the centre, can be any convex shape that is symmetric about the centre. With city-block distance robots move along a street grid and the disk is a diamond. A crane with two motors moves sideways and forward at once, so a trip takes as long as its longer part, and the disk is a square.

**The number Λ.** Among all parallelograms inside the disk take the one with the longest perimeter, measured in the same norm. Λ is half of that perimeter. It is at least 2√2 and at most 4.

![Figure 2](figures/figure2.png)

*Figure 2. The orange parallelogram has the longest perimeter. Four robots at its corners need exactly the time 1 + Λ, which we call the deadline.*

**Theorem.** Take any norm on the plane and any finite number of sleeping robots in convex position in its unit disk. All of them can be awake by time 1 + Λ, and no smaller deadline works for every such placement.

The new part is that 1 + Λ is always enough. That four robots need all of it was known for every norm (Bonichon et al. 2024, Theorem 3).

Robots may also stand in the middle of a side of the band, all on one line, or several at one point.

Where it is known that the deadline 1 + Λ is enough:

|Where the robots sleep|Distance|How many|Proved in|
|---|---|---|---|
|Anywhere in the disk|Any norm|Up to 4, and 900 or more|[Bonichon et al. 2024](https://arxiv.org/abs/2402.03258)*|
|Anywhere in the disk|City-block and the crane (diamond and square disks)|Any number|the same paper|
|Anywhere in the disk|Ordinary|Up to 7, and 281 or more|[Bonichon, Gavoille, Hanusse, Odak 2024](https://hal.science/hal-04803161)|
|Convex position|Ordinary|Any number|the same paper|
|On the unit circle|Any norm|Up to 9|[our earlier work](https://github.com/miroshnichenkoai/freeze-tag-nine) (reference 6)|
|**Convex position**|**Any norm**|**Any number**|**this work**|
|Anywhere in the disk|Any norm|Any number|open|

\* The authors state this for up to 4 robots. We computed the number 900 from their Proposition 15, their bound of 4 on half the perimeter of the unit disk, and Λ ≥ 2√2 (Gao and Lau, reference 5). For some norms the same calculation gives a smaller number.

## 3. Why it works

**Step 1. Move every robot to the circle.** Each robot touches the band, so some line through it has all the others on one side. We push the robot away from that side until it reaches the edge of the disk. We call this edge the **circle**, also when the disk is a diamond. For ordinary distance we push at a right angle to the line; this case is also in S. Odak's thesis (reference 3, Lemma 3.4). For any other norm a direction with the same effect exists (Appendix, Lemma 1). No two robots come closer, so any plan for the new positions is at least as fast for the old ones.

![Figure 3](figures/figure3.png)

*Figure 3. Nine robots pushed out to the circle. None of the 36 distances got shorter; two are drawn.*

**Step 2. Compare the circle with Λ.** Let L be the length of the circle measured in its own norm: 2π for ordinary distance, 8 for city-block. We prove L ≤ 8 - (4 - Λ)². Call the sleeping robot that is woken first the **starting robot**. Two facts follow for every norm:

- a robot that follows the circle for time Λ passes at least 0.425 of it;
- a robot woken within L/8 of the starting robot, measured along the circle, can still cross the whole disk before the deadline.

**Step 3. Plan by the number of robots.**

![Figure 4](figures/figure4.png)

*Figure 4. The starting robot is at the bottom. The arcs show who wakes which part of the circle; the green arc at the bottom of the left picture marks the robots woken early.*

- **10 to 16.** The robot from the centre and the starting robot are the two drivers. They go round the circle in opposite directions. They miss only a far window, 0.15 of the circle, and robots woken early cross the disk to it. This can fail for some choices of the starting robot. For 13 to 16 robots we also use the plan for 17 or more, and for 14 robots two more plans. We show that these plans cannot all fail (Section 4).
- **17 or more.** Some five neighbours stand close together, because the average gap is small. The middle one is the starting robot. The two drivers wake the other four, and those four cross the disk. Together the six routes are long enough to cover the whole circle.
- **9 or fewer.** We use our earlier proof for points on the circle.

## 4. The part done by computer

For 10 to 16 robots we have 20 or more plans for every starting robot, many of them variants of one idea. Each plan gets a list of the ways in which it can be late. Each way is a few inequalities between positions on the circle, for example "a robot is in the far window, and the starting robot's nearest neighbour on each side is more than L/8 away". If every plan were late, one way from each list would have to hold. No positions satisfy that. (One more list only fixes the numbering of the robots.)

The evidence is a **certificate**, a list of small steps. A step quotes a list, quotes one inequality from a list, adds up inequalities until they contradict each other, or draws a conclusion from earlier steps.

|Robots|Lists|Ways in them|Steps in the certificate|
|---:|---:|---:|---:|
|10|201|3,091|7,442|
|11|243|4,291|9,645|
|12|289|5,809|13,798|
|13|352|7,710|13,278|
|14|410|10,111|19,572|
|15|466|12,826|40,333|
|16|529|16,177|22,174|

A search program proposed the steps. It does not have to be trusted, because each step is checked twice: inside Lean and by our Python program, which builds the inequalities itself and uses only whole numbers.

## 5. How we checked it

|Question|Check|Result|
|---|---|---|
|Is every step of the proof valid?|Lean 4 builds the proof|All 1,022 proof files pass|
|Does it assume anything extra?|List of axioms|Only the three standard axioms of Lean|
|Do the compiled files hold the same proof?|`leanchecker` checks each file again|All 1,022 accepted|
|Does an independent checker agree?|`lake comparator` compares the proof with `Challenge.lean`, the statement alone, and checks it with nanoda, a separate program|Running since 28 December 2026|
|Are the certificates right?|`check/certificates.py`|All 126,242 steps accepted|
|Would that program notice an error?|One change in each of 6,978 randomly chosen steps|All 6,978 rejected|
|Does the theorem agree with examples?|`check/schedules.py`, random norms with Λ from 2.8285 to 4 and placements of 1 to 24, 30, 40, 50 and 60 robots in convex position, exact fractions|A plan in time for all 42,000 placements|
|Is the deadline really needed?|Best plan for the four robots of Figure 2, all plans tried|Exactly 1 + Λ in all 1,500 random norms|
|Does the Lean statement say what we claim?|One GPT 6.3 session translated it back to English without seeing this text, a second one compared it with the conjecture in Bonichon et al. 2024, restricted to convex position|No difference found|

## 6. Ideas that failed

- **One robot per half of the circle.** We hoped that a robot standing on the circle, with the helpers it wakes, can always clear the next half circle in time Λ. That would give a proof without cases. It is false: in one norm whose disk is an irregular octagon, five robots take 2.91 and Λ is 2.84 (`check/half_circle.py`).
- **A simple rule for the starting robot.** We tried to start at the end of the largest gap, or opposite its middle. Our search found placements where each of these is late. So the proof looks at all starting robots.
- **Averaging for every size.** The argument for 17 or more robots covers ordinary distance from 15 robots on. For some norms it breaks at 16. An example is the norm whose disk is a regular octagon: it has the same Λ as ordinary distance, 2.83, but its circle is longer, 6.63 instead of 6.28.

## 7. Limits

- **Robots inside the band are not covered.** No line separates such a robot from the others, so Step 1 has nothing to push against.
- The robots know all positions in advance, drive at the same speed and meet no obstacles.
- The programs that searched for the certificates are not in the repository, only the certificates and the programs that check them.
- We looked for earlier proofs for other norms and found none. S. Odak's 2025 thesis has the full proofs for ordinary distance only. If you know one, please open an issue.
- No mathematician outside the project has reviewed the proof.

## 8. Who made this

Artem Miroshnichenko chose the problem, asked for a proof that covers any number of robots and that a machine can check, and directed the work. AI models from two companies, Claude and GPT, found and wrote the proof and the programs and checked each other's results.

## Appendix. The proof

This part is for mathematicians. Sections 1 to 8 are complete without it.

Each step names the Lean file that contains it. ‖·‖ is the norm, *K* its unit disk, and the *circle* is the boundary of *K*. A plan is a tree: each robot, once reached, starts at most two further branches. Its time is the length of the longest branch. By the triangle inequality, waiting and detours never help.

**Lemma 1 (push out, `DiskConvex.lean`).** *Let P be a finite set in K in convex position. Each p in P can be moved to a point p' of the circle so that ‖p' - q'‖ ≥ ‖p - q‖ for all p, q.*

For each line through 0 fix, once and for all, a linear function f with ‖f‖ ≤ 1 and |f(w)| = ‖w‖ on that line (Hahn-Banach). For each p take a linear function h ≠ 0 whose largest value on P is at p. It exists because p is on the boundary of the convex hull. Let f be the function fixed for the line h = 0, and let e be the vector with h(e) = 1 and f(e) = 0. Put p' = p + te, where t ≥ 0 is chosen so that ‖p'‖ = 1.

Take p ≠ q, and let u = p - q. Let g be the function fixed for the line through u, with its sign changed if needed, so that g(u) = ‖u‖. We claim that g(e) ≥ 0 for the vector e of p. We know h(u) ≥ 0. If h(u) = 0, then u lies on the line h = 0, so g is f or -f and g(e) = 0. If h(u) > 0, then w = u - h(u)e lies on the line h = 0. So ‖w‖ = |f(w)| = |f(u)| ≤ ‖u‖, and g(u) - h(u)g(e) = g(w) ≤ ‖w‖ ≤ ‖u‖ = g(u). Hence g(e) ≥ 0. In the same way g is at most 0 on the vector of q. Therefore ‖p' - q'‖ ≥ g(p' - q') ≥ g(u) = ‖p - q‖. ∎

The first trip does not get shorter either, since ‖p'‖ = 1 ≥ ‖p‖. Robots that sleep at one point wake together. So it is enough to wake robots on the circle.

**Lemma 2 (length of the circle, `DiskPerimeter.lean`; bounds on Λ in `Circle.lean`, last two bounds in `Boundary/Cycle.lean`).** *2√2 ≤ Λ ≤ 4 and L ≤ 8 - (4 - Λ)². Hence L ≤ (8 - 4√2)Λ, 17L/40 ≤ Λ and L/8 + 2 ≤ Λ.*

Λ is the maximum of ‖u + v‖ + ‖u - v‖ over u, v in K, so Λ ≤ 4. Every normed plane has unit vectors with ‖u + v‖ and ‖u - v‖ both at least √2 (Gao and Lau; proved in `GaoLau.lean`), so Λ ≥ 2√2.

Take unit vectors x, y whose determinant is largest, and write points as ax + by. Because the determinant is largest, every point of K satisfies |a| ≤ 1, |b| ≤ 1, |a + b| ≤ m and |a - b| ≤ M, where m = ‖x - y‖ and M = ‖x + y‖. So K lies in an octagon. A convex curve is not longer than a convex curve around it, which gives L ≤ 2(2(m + M - 2) + m(2 - m) + M(2 - M)) ≤ 8 - (4 - m - M)². Since m + M ≤ Λ ≤ 4, the first claim follows. The bound L ≤ (8 - 4√2)Λ is the same as (Λ - 2√2)² ≥ 0 added to it, and 17(8 - 4√2)/40 < 1. The bound L/8 ≤ 1 - (4 - Λ)²/8 ≤ Λ - 2 is the same as Λ² ≥ 8. ∎

**Lemma 3 (two trips in a half circle, `DiskFiveRays.lean`).** *If a, b, c lie on the circle in this order within a half turn, then ‖b - a‖ + ‖c - b‖ ≤ Λ.*

The distance from b grows as a point moves along the circle from b to -b. So ‖c - b‖ ≤ ‖-a - b‖, and the sum is at most ‖a - b‖ + ‖a + b‖ ≤ Λ. ∎

**Nine robots or fewer (`MainFull.lean`).** This is the theorem of our earlier repository. Its Lean proof is included here.

**Seventeen robots or more (`DiskRelays.lean`).** Number the n robots around the circle and let d(i) be the distance, in the norm, from robot i to the next. The d(i) add up to at most L. For five neighbours i, ..., i + 4 put S(i) = d(i) + 2d(i + 1) + 2d(i + 2) + d(i + 3). The S(i) add up to at most 6L, so some S(i) is at most 6L/n.

The first robot wakes the middle one of these five at time at most 1. Two drivers go left and right, wake two robots each and continue around the circle. The four robots they wake cross the disk, which costs each at most 2, and then follow the circle too. Adding up what is left of the six time budgets Λ, the whole circle is covered if

d(1) + ... + d(n) + S(i) ≤ 6Λ - 8 and S(i) ≤ Λ.

By Lemma 2 the left side of the first condition is at most (1 + 6/17)(8 - 4√2)Λ < 3.1702Λ. This is at most 6Λ - 8 when Λ ≥ 2.8271, and Λ ≥ 2√2 > 2.8284. The second condition follows in the same way. ∎

**Ten to sixteen robots (`Boundary/`).** Measure positions along the circle in units of L/16800. By Lemma 2 a driver can follow the circle for 7,140 units in time Λ, and a robot woken within 2,100 units can still reach any point. Number the robots so that the gap after robot 0 is the shortest. The *far window* of a starting robot is the part more than 7,140 units away in both directions. The point opposite the start splits it into two sides. Suppose no plan meets the deadline. Then for every starting robot:

1. *One side is late.* On one side the nearest robot is u units away, and the far window holds two robots of that side whose distances from the start differ by s, with u + s > 1,995. Otherwise the nearest robot crosses to the first of them and follows the circle. If the window holds only one robot of that side, the nearest robot reaches it in time by Lemma 3. If the side is empty before the window, the driver crosses to the window itself. (`Sweep.lean`, `Sides.lean`)
2. *Helpers run out.* The far window holds more robots than there are within 2,100 units of the start. Otherwise each takes one. (`Windows.lean`, `Counts.lean`)
3. *Splitting is late.* For every robot in the far window, at distance v from the point opposite the start, and for the nearest robot on either side, at distance u from the start: u + v > 735. Otherwise the nearest robot crosses to it and the two share the window. (`Windows.lean`, `Counts.lean`)
4. *For 13 to 16 robots, no five are close.* For every five neighbours the sum S(i), measured along the circle, is more than 5,936 units. Otherwise the plan for seventeen robots works. (`RelayObstruction.lean`)

For 14 robots two more plans are late, whatever the starting robot (`Pairs.lean`, `Shortcuts.lean`):

- *Seven pairs.* Split the circle into seven pairs of neighbours, in either of the two ways. Then the gaps inside the pairs add up to more than 2,400 units, or one of them is more than 672, or some pair together with the gap after it is longer than 2,800.
- *A shortcut.* For some robot, the gap after it is more than 2,100 units, or the next five gaps add up to more than 7,140, or the next four plus the first one again to more than 7,000, or the next six to more than 8,400.

In conditions 1 and 3 the plans fail only above 2,100 and 840 units. We use limits 105 units lower, so the certificates prove slightly more than needed. All conditions are linear inequalities in the positions. The certificates of Section 4 show that they contradict each other for every n from 10 to 16. ∎

**No smaller deadline (`DiskSharp.lean`).** Take u, v on the circle with ‖u + v‖ + ‖u - v‖ = Λ and put robots at u, -u, v, -v. The first one wakes at time 1. Two drivers share the other three, so some branch continues with two trips, from a to b to c, between different robots. If a and c are opposite, the trips add up to exactly Λ. Otherwise one of the trips joins opposite robots and has length 2. The other has length ‖u - v‖ or ‖u + v‖, and since the remaining one of these two numbers is at most 2, the sum is again at least Λ. This is the argument of Bonichon et al. (reference 1, Theorem 3); we checked it in Lean. ∎

**The statement in Lean (`Challenge.lean`).**

```lean
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def bigLambda (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : ℝ :=
  sSup {r : ℝ | ∃ u v : V, ‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1 ∧ r = ‖u + v‖ + ‖u - v‖}

inductive WTree (V : Type*) where
  | nil : WTree V
  | node : V → WTree V → WTree V → WTree V

def WTree.points : WTree V → List V
  | .nil => []
  | .node p l r => p :: (l.points ++ r.points)

def WTree.span : V → WTree V → ℝ
  | _, .nil => 0
  | x, .node p l r => ‖p - x‖ + max (WTree.span p l) (WTree.span p r)

def ConvexDeadline (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (B : ℝ) : Prop :=
  ∀ (n : ℕ) (pos : Fin n → V), (∀ i, ‖pos i‖ ≤ 1) →
    (∀ i, pos i ∈ frontier (convexHull ℝ (range pos))) →
    ∃ T : WTree V, T.points.Perm (List.ofFn pos) ∧ T.span 0 ≤ B

theorem convex_position_sharp (hdim : Module.finrank ℝ V = 2) :
    IsLeast {B | ConvexDeadline V B} (1 + bigLambda V)
```

## References

1. N. Bonichon, A. Casteigts, C. Gavoille, N. Hanusse. *Freeze-Tag in L1 Has Wake-Up Time Five with Linear Complexity.* DISC 2024. [arXiv 2402.03258](https://arxiv.org/abs/2402.03258)
2. N. Bonichon, C. Gavoille, N. Hanusse, S. Odak. *Euclidean Freeze-Tag Problem on Plane.* CCCG 2024, 199-205. [hal-04803161](https://hal.science/hal-04803161)
3. S. Odak. *Product structure, separating systems, freeze-tag problem, and planar multicolor Turán number.* PhD thesis, University of Ottawa, 2025.
4. E. Arkin, M. Bender, S. Fekete, J. Mitchell, M. Skutella. *The freeze-tag problem: how to wake up a swarm of robots.* Algorithmica 46 (2006), 193-221. [doi 10.1007/s00453-006-1206-1](https://doi.org/10.1007/s00453-006-1206-1)
5. J. Gao, K.-S. Lau. *On the geometry of spheres in normed linear spaces.* J. Austral. Math. Soc. 48 (1990), 101-112.
6. A. Miroshnichenko. *freeze-tag-nine*, 2026. [github.com/miroshnichenkoai/freeze-tag-nine](https://github.com/miroshnichenkoai/freeze-tag-nine)
