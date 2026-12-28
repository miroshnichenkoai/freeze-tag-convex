# Four robots are the worst case: freeze-tag in convex position

Artem Miroshnichenko, 28 December 2026

Repository: https://github.com/miroshnichenkoai/freeze-tag-convex

## Abstract

One robot is awake at the centre of a disk of radius 1. The others sleep somewhere in the disk. A robot wakes another by driving to it at speed 1, and from then on both can drive. The **freeze-tag problem** asks how soon all of them can be awake [4].

Four robots at the corners of the largest square in the disk need time 1 + 2√2, about 3.83. In 2024 Bonichon, Casteigts, Gavoille and Hanusse conjectured that no number of robots needs more, wherever they sleep [1]. They expect the same for every **norm**, that is, for every way of measuring distance. The time is then 1 + Λ, where Λ depends on the norm and lies between 2√2 and 4.

**We prove the conjecture for robots in convex position.** Stretch a rubber band around the sleeping robots. They are in convex position if every one of them touches the band. **In every norm, any number of such robots can be awake by time 1 + Λ.** Before, this was known for every number of robots only with ordinary, city-block and maximum distance, and with norms that a linear change of coordinates turns into one of them.

The theorem is proved in Lean 4 with its library Mathlib [10, 11], where a small program, the kernel, checks every step. A second, separate kernel accepts the proof too. The largest part, the case of 10 to 16 robots, is a calculation that a second program repeats without Lean. To the best of our knowledge the result for all other norms is new. No human referee has checked it yet. Robots inside the band are not covered, so the full conjecture stays open.

## 1. Four robots and sixteen

![Figure 1](figures/figure1.png)

*Figure 1. The black dot is the first robot. The number beside a robot is the time it wakes up, and each colour is one driver. The bars show the same times. A faster plan for sixteen robots may exist.*

**Four robots need 3.83.** The first robot reaches a corner at time 1. Now two robots can drive and three are asleep. Two drivers cannot wake three robots with one trip each, so some robot wakes only after two more trips in a row. Every trip between corners is at least √2 long, the side of the square. The last robot therefore wakes at 1 + 2√2 or later, whatever the plan.

**Sixteen robots are awake at 2.63.** More robots look like more work, but every robot that wakes up becomes a helper. At time 1.41 six robots are already driving. Four of them cross the disk and wake robots on the far side.

**The middle sizes are the hardest to prove.** Large groups have many helpers, and groups smaller than four have little work. Sizes up to 9 were settled in our earlier work [6]. The next ones, 10 to 16, needed a computer.

## 2. The theorem

**Norms.** A norm is a rule that gives the length of every move. Its unit disk, the set of points at distance at most 1 from the centre, can be any convex shape that is symmetric about the centre. With city-block distance robots move along a street grid and the disk is a diamond. A crane with two motors moves sideways and forward at once, so a trip takes as long as its longer part. This is maximum distance, and its disk is a square.

**The number Λ.** Among all parallelograms inside the disk take the one with the longest perimeter, measured in the same norm. Λ is half of that perimeter.

![Figure 2](figures/figure2.png)

*Figure 2. The orange parallelogram has the longest perimeter. Four robots at its corners need exactly the time 1 + Λ, the deadline.*

**Theorem 1.** Let finitely many robots sleep in convex position in the unit disk of a norm on the plane. All of them can be awake by time 1 + Λ, and no smaller time is enough for every such placement.

The new part is that 1 + Λ is always enough. That four robots need all of it was known for every norm [1, Theorem 3]. Robots may also stand in the middle of a side of the band, all on one line, or several at one point.

*Table 1. Where it is known that time 1 + Λ is enough.*

|Where the robots sleep|Norm|How many|Source|
|---|---|---|---|
|Anywhere in the disk|City-block and maximum|Any number|Bonichon et al., 2024 [1]|
|Anywhere in the disk|Ordinary|Up to 7, and 281 or more|Bonichon et al., 2024 [2]|
|Anywhere in the disk|Any|Up to 4, and 929 or more|[1], our calculation (Section 7)|
|Convex position|Ordinary|Any number|[2]|
|On the edge of the disk|Any|Up to 9|our earlier work [6]|
|**Convex position**|**Any**|**Any number**|**this paper**|
|Anywhere in the disk|Any|Any number|open|

In Lean the theorem reads:

```lean
theorem convex_position_sharp (hdim : Module.finrank ℝ V = 2) :
    IsLeast {B | ConvexDeadline V B} (1 + bigLambda V)
```

Here `V` is a plane with any norm, `bigLambda V` is Λ, and `ConvexDeadline V B` says that time B is enough for every finite placement in convex position. `IsLeast` says that 1 + Λ is one of these times and the smallest one.

## 3. Why is 1 + Λ enough?

**Step 1. Move every robot to the edge.** Each robot touches the band, so some line through it has all the others on one side. We push the robot away from that side until it reaches the edge of the disk. We call this edge the **circle**, also when the disk is a diamond. For ordinary distance it is known that a push at a right angle to the line works [3, Lemma 3.4]. We show that every norm has a direction with the same effect (Lemma 1 in the Appendix). No two robots come closer, so any plan for the new positions is at least as fast for the old ones.

![Figure 3](figures/figure3.png)

*Figure 3. Nine robots pushed out to the circle. None of the 36 distances got shorter; two are drawn.*

**Step 2. Compare the circle with Λ.** Let L be the length of the circle measured in its own norm: 2π for ordinary distance, 8 for city-block. We prove L ≤ 8 - (4 - Λ)². Call the sleeping robot that is woken first the **starting robot**. Two facts follow for every norm:

- a robot that follows the circle for time Λ passes at least 0.425 of it;
- a robot woken within L/8 of the starting robot, measured along the circle, can still cross the whole disk before the deadline.

**Step 3. Plan by the number of robots.** The plan depends on how many robots there are.

![Figure 4](figures/figure4.png)

*Figure 4. The starting robot is at the bottom. The arcs show who wakes which part of the circle. In the right panel each arc has the colour of the robot that wakes it. In the left panel the green arc marks the robots woken early.*

- **10 to 16.** The starting robot and the robot from the centre are the two drivers. They go round the circle in opposite directions. They miss only a far window, 0.15 of the circle, and robots woken early cross the disk to it. This can fail for some choices of the starting robot. So we try every robot as the starting robot, each with 20 or more variants of the plan. For 13 to 16 robots we also use the plan for 17 or more, and for 14 robots two more plans. We show that these plans cannot all fail (Section 4).
- **17 or more.** Some five neighbours stand close together, because the average gap is small. The middle one is the starting robot. The two drivers wake the other four on the way, and those four cross the disk. Together the six routes are long enough to cover the whole circle.
- **9 or fewer.** We use our earlier proof for points on the circle [6].

## 4. What did the computer do?

**It showed that the plans for 10 to 16 robots cannot all be late at once.** Each plan gets a list of the ways in which it can be late. Each way is a few inequalities between positions on the circle, for example "a robot is in the far window, and the starting robot's nearest neighbour on each side is more than L/8 away". If every plan were late, one way from each list would have to hold. No positions satisfy that. (One more list only fixes the numbering of the robots.)

**One contradiction in full, for 10 robots.** Number the robots 0 to 9 round the circle. Let x₁, x₂, ... be their distances from robot 0 along the circle, as parts of its length. If robot 0 starts, the plan can be late because of robots 4 and 5 in the far window. This way needs x₅ ≤ 0.5 and x₁ + (x₅ - x₄) > 0.11875. If robot 4 starts, the plan can be late because of robot 1 and another robot in the far window. This way needs x₄ - x₁ ≥ 0.5. But then x₁ + (x₅ - x₄) ≤ 0.5 - 0.5 = 0, so the two ways never happen together. (Both are condition 1 of the Appendix, where 0.11875 is 1,995/16,800.)

**The evidence is a certificate, a long list of small steps.** A step takes a list, takes an inequality from a way, adds up inequalities until they contradict each other, or combines earlier steps.

*Table 2. The certificates.*

|Robots|Lists|Ways in them|Steps in the certificate|
|---:|---:|---:|---:|
|10|201|3,091|7,442|
|11|243|4,291|9,645|
|12|289|5,809|13,798|
|13|352|7,710|13,278|
|14|410|10,111|19,572|
|15|466|12,826|40,333|
|16|529|16,177|22,174|

**The search program does not have to be trusted.** It only proposed the steps, and their number depends on the search, not only on the number of robots. Each step is checked twice: in Lean and by our Python program, which builds the inequalities itself in whole numbers.

## 5. How was it checked?

|Check|Result|
|---|---|
|Lean 4 builds the proof, 1,022 files|passed, no `sorry` (a missing proof), only the three standard axioms|
|`lake comparator`: the proved statement is the published one, accepted by Lean's kernel and by nanoda, a separate kernel|passed in both kernels|
|`leanchecker` sends every file through Lean's kernel again|1,022 of 1,022|
|`certificates.py`, whole numbers, shares no code with Lean|all 126,242 steps accepted|
|One change in each of 6,978 randomly chosen steps|all 6,978 rejected|
|`schedules.py`, exact fractions: random norms with Λ from 2.8285 to 4, 28 sizes from 1 to 60 robots in convex position|a plan in time for all 42,000 placements|
|Every plan for the four robots of Figure 2, in 1,500 random norms|the best one takes exactly 1 + Λ|
|GPT 6.3 Astra, which also wrote part of the proof, translates the Lean statement back to English without seeing this text; a second session compares it with the conjecture in [1]|no difference, apart from convex position|

The output of every check is in `evidence/`.

## 6. Ideas that failed

- **One robot per half of the circle.** We hoped that a robot standing on the circle, with the helpers it wakes, can always clear the next half circle in time Λ. That would give a proof without cases. It is false: in one norm whose disk is an irregular octagon, five robots take 2.91 and Λ is 2.84 (`check/half_circle.py`).
- **A simple rule for the starting robot.** We tried to start at the end of the largest gap, or opposite its middle. Our search found placements where each of these is late. So the proof looks at all starting robots.
- **Averaging for every size.** The argument for 17 or more robots covers ordinary distance from 15 robots on. For some norms it breaks at 16. An example is the norm whose disk is a regular octagon: it has the same Λ as ordinary distance, 2.83, but its circle is longer, 6.63 instead of 6.28.

## 7. Related work

The problem is from [4]. The conjecture is from [1], which proves it for city-block and maximum distance. In June 2026 three of its authors still call the general case a conjecture [7].

**Ordinary distance.** The convex case is proved in [2], with full proofs in [3]. Robots are pushed out to the circle in [3] and in [7, Lemma 18], and Step 1 extends this to every norm. For robots anywhere in the disk the best published bound is 4.31 [8], against the conjectured 3.83.

**Other norms.** The authors of [1] state their result for up to 4 robots. We computed the number 929 with the method of their Proposition 15, their bound of 4 on half the perimeter of the unit disk, and Λ ≥ 2√2 [5]. Their formula as printed gives 900. But the method needs 30 robots in the fullest of 32 equal sectors, and 900 robots guarantee only 29. For some norms the same calculation gives a smaller number. A norm that becomes ordinary, city-block or maximum distance after a linear map, for example one whose disk is an ellipse, was covered before as well.

**Robots inside the band.** For ordinary distance, [9] conjectures that the worst placements lie on the circle. If that is true in every norm, Theorem 1 gives the full conjecture.

**We found no earlier proof for other norms** in OpenAlex, Semantic Scholar and arXiv. We went through the 62 papers in OpenAlex that cite ten key papers of the area, named in `evidence/README.md`. We did not search Google Scholar. If you know one, please open an issue.

## 8. Limits

- **Robots inside the band are not covered.** No line separates such a robot from the others, so Step 1 has nothing to push against.
- The robots know all positions in advance, drive at the same speed and meet no obstacles.
- The programs that searched for the certificates are not in the repository, only the certificates and the programs that check them.
- No tool checks that the Lean definitions mean what we say. They take 15 lines in `lean/Challenge.lean`. Please read them.

## References

1. N. Bonichon, A. Casteigts, C. Gavoille, N. Hanusse. Freeze-tag in L1 has wake-up time five with linear complexity. DISC 2024, LIPIcs 319, 9. [doi](https://doi.org/10.4230/LIPIcs.DISC.2024.9), [arXiv:2402.03258](https://arxiv.org/abs/2402.03258)
2. N. Bonichon, C. Gavoille, N. Hanusse, S. Odak. Euclidean freeze-tag problem on plane. CCCG 2024, 199-205. [hal-04803161](https://hal.science/hal-04803161)
3. S. Odak. Product structure, separating systems, freeze-tag problem, and planar multicolor Turán number. PhD thesis, University of Ottawa, 2025.
4. E. Arkin, M. Bender, S. Fekete, J. Mitchell, M. Skutella. The freeze-tag problem: how to wake up a swarm of robots. Algorithmica 46, 193-221, 2006. [doi](https://doi.org/10.1007/s00453-006-1206-1)
5. J. Gao, K.-S. Lau. On the geometry of spheres in normed linear spaces. J. Austral. Math. Soc. 48, 101-112, 1990.
6. A. Miroshnichenko. freeze-tag-nine, 2026. [github.com/miroshnichenkoai/freeze-tag-nine](https://github.com/miroshnichenkoai/freeze-tag-nine)
7. N. Bonichon, C. Gavoille, N. Hanusse, G. Le Bouder, T. Marcé, N. Morawietz. Freeze-tag with return. MFCS 2026, LIPIcs 386, 43. [doi](https://doi.org/10.4230/LIPIcs.MFCS.2026.43), [arXiv:2606.21985](https://arxiv.org/abs/2606.21985)
8. S. Alipour, A. Ahadi, K. Baghestani. Improved wake-up time for Euclidean freeze-tag problem. 2025. [arXiv:2507.16269](https://arxiv.org/abs/2507.16269)
9. S. Alipour, A. Ahadi, K. Baghestani, S. Sahraei, M. Mirzaei. Geometric freeze-tag problem. Autonomous Agents and Multi-Agent Systems 40, 11, 2026. [doi](https://doi.org/10.1007/s10458-026-09738-8), [arXiv:2412.19706](https://arxiv.org/abs/2412.19706)
10. L. de Moura, S. Ullrich. The Lean 4 theorem prover and programming language. CADE 2021, 625-635. [doi](https://doi.org/10.1007/978-3-030-79876-5_37)
11. The mathlib Community. The Lean mathematical library. CPP 2020, 367-381. [doi](https://doi.org/10.1145/3372885.3373824)

## Appendix. The proof

This part is for mathematicians. The text before it is complete without it.

Each step names the Lean file that contains it. ‖·‖ is the norm, *K* its unit disk, and the *circle* is the boundary of *K*. A plan is a tree: each robot, once reached, starts at most two further branches. Its time is the length of the longest branch. By the triangle inequality, waiting and detours never help.

**Lemma 1 (push out, `DiskConvex.lean`).** *Let P be a finite set in K in convex position. Each p in P can be moved to a point p' of the circle so that ‖p' - q'‖ ≥ ‖p - q‖ for all p, q.*

For each line through 0 fix, once and for all, a linear function f with ‖f‖ ≤ 1 and |f(w)| = ‖w‖ on that line (Hahn-Banach). For each p take a linear function h ≠ 0 whose largest value on P is at p. It exists because p is on the boundary of the convex hull. Let f be the function fixed for the line h = 0, and let e be the vector with h(e) = 1 and f(e) = 0. Put p' = p + te, where t ≥ 0 is chosen so that ‖p'‖ = 1.

Take p ≠ q, and let u = p - q. Let g be the function fixed for the line through u, with its sign changed if needed, so that g(u) = ‖u‖. We claim that g(e) ≥ 0 for the vector e of p. We know h(u) ≥ 0. If h(u) = 0, then u lies on the line h = 0, so g is f or -f and g(e) = 0. If h(u) > 0, then w = u - h(u)e lies on the line h = 0. So ‖w‖ = |f(w)| = |f(u)| ≤ ‖u‖, and g(u) - h(u)g(e) = g(w) ≤ ‖w‖ ≤ ‖u‖ = g(u). Hence g(e) ≥ 0. In the same way g is at most 0 on the vector of q. Therefore ‖p' - q'‖ ≥ g(p' - q') ≥ g(u) = ‖p - q‖. ∎

The first trip does not get shorter either, since ‖p'‖ = 1 ≥ ‖p‖. Robots that sleep at one point wake together. So it is enough to wake robots on the circle.

**Lemma 2 (length of the circle, `DiskPerimeter.lean`; bounds on Λ in `Circle.lean`, last two bounds in `Boundary/Cycle.lean`).** *2√2 ≤ Λ ≤ 4 and L ≤ 8 - (4 - Λ)². Hence L ≤ (8 - 4√2)Λ, 17L/40 ≤ Λ and L/8 + 2 ≤ Λ.*

Λ is the maximum of ‖u + v‖ + ‖u - v‖ over u, v in K, so Λ ≤ 4. Every normed plane has unit vectors with ‖u + v‖ and ‖u - v‖ both at least √2 ([5]; proved in `GaoLau.lean`), so Λ ≥ 2√2.

Take unit vectors x, y whose determinant is largest, and write points as ax + by. Because the determinant is largest, every point of K satisfies |a| ≤ 1, |b| ≤ 1, |a + b| ≤ m and |a - b| ≤ M, where m = ‖x - y‖ and M = ‖x + y‖. So K lies in an octagon. A convex curve is not longer than a convex curve around it, which gives L ≤ 2(2(m + M - 2) + m(2 - m) + M(2 - M)) ≤ 8 - (4 - m - M)². Since m + M ≤ Λ ≤ 4, the first claim follows. The bound L ≤ (8 - 4√2)Λ is the same as (Λ - 2√2)² ≥ 0 added to it, and 17(8 - 4√2)/40 < 1. The bound L/8 ≤ 1 - (4 - Λ)²/8 ≤ Λ - 2 is the same as Λ² ≥ 8. ∎

**Lemma 3 (two trips in a half circle, `DiskFiveRays.lean`).** *If a, b, c lie on the circle in this order within a half turn, then ‖b - a‖ + ‖c - b‖ ≤ Λ.*

The distance from b grows as a point moves along the circle from b to -b. So ‖c - b‖ ≤ ‖-a - b‖, and the sum is at most ‖a - b‖ + ‖a + b‖ ≤ Λ. ∎

**Nine robots or fewer (`MainFull.lean`).** This is the theorem of our earlier repository [6]. Its Lean proof is included here.

**Seventeen robots or more (`DiskRelays.lean`).** Number the n robots around the circle and let d(i) be the distance, in the norm, from robot i to the next. The d(i) add up to at most L. For five neighbours i, ..., i + 4 put S(i) = d(i) + 2d(i + 1) + 2d(i + 2) + d(i + 3). The S(i) add up to at most 6L, so some S(i) is at most 6L/n.

The first robot wakes the middle one of these five at time at most 1. Two drivers go left and right, wake two robots each and continue around the circle. The four robots they wake cross the disk, which costs each at most 2, and then follow the circle too. Adding up what is left of the six time budgets Λ, the whole circle is covered if

d(1) + ... + d(n) + S(i) ≤ 6Λ - 8 and S(i) ≤ Λ.

By Lemma 2 the left side of the first condition is at most (1 + 6/17)(8 - 4√2)Λ < 3.1702Λ. This is at most 6Λ - 8 when Λ ≥ 2.8271, and Λ ≥ 2√2 > 2.8284. The second condition follows in the same way. ∎

**Ten to sixteen robots (`Boundary/`).** Measure positions along the circle in units of L/16800. By Lemma 2 a driver can follow the circle for 7,140 units, 17/40 of it, in time Λ, and a robot woken within 2,100 units, 1/8 of it, can still reach any point. Number the robots so that the gap after robot 0 is the shortest. The *far window* of a starting robot is the part more than 7,140 units away in both directions. The point opposite the start splits it into two sides. Suppose no plan meets the deadline. Then for every starting robot:

1. *One side is late.* On one side the nearest robot is u units away, and the far window holds two robots of that side whose distances from the start differ by s, with u + s > 1,995. Otherwise the nearest robot crosses to the first of them and follows the circle. If the window holds only one robot of that side, the nearest robot reaches it in time by Lemma 3. If the side is empty before the window, the driver crosses to the window itself. (`Sweep.lean`, `Sides.lean`)
2. *Helpers run out.* The far window holds more robots than there are within 2,100 units of the start. Otherwise each takes one. (`Windows.lean`, `Counts.lean`)
3. *Splitting is late.* For every robot in the far window, at distance v from the point opposite the start, and for the nearest robot on either side, at distance u from the start: u + v > 735. Otherwise the nearest robot crosses to it and the two share the window. (`Windows.lean`, `Counts.lean`)
4. *For 13 to 16 robots, no five are close.* For every five neighbours the sum S(i), measured along the circle, is more than 5,936 units. Otherwise the plan for seventeen robots works. (`RelayObstruction.lean`)

For 14 robots two more plans are late, whatever the starting robot (`Pairs.lean`, `Shortcuts.lean`):

- *Seven pairs.* Split the circle into seven pairs of neighbours, in either of the two ways. Then the gaps inside the pairs add up to more than 2,400 units, or one of them is more than 672, or some pair together with the gap after it is longer than 2,800.
- *A shortcut.* For some robot, the gap after it is more than 2,100 units, or the next five gaps add up to more than 7,140, or the next four plus the first one again to more than 7,000, or the next six to more than 8,400.

In conditions 1 and 3 the plans fail only above 2,100 and 840 units. We use limits 105 units lower, and in the shortcut 7,000 instead of 7,140, so the certificates prove slightly more than needed. All conditions are linear inequalities in the positions. The certificates of Section 4 show that they contradict each other for every n from 10 to 16. ∎

**No smaller deadline (`DiskSharp.lean`).** Take u, v on the circle with ‖u + v‖ + ‖u - v‖ = Λ and put robots at u, -u, v, -v. The first one wakes at time 1. Two drivers share the other three, so some branch continues with two trips, from a to b to c, between different robots. If a and c are opposite, the trips add up to exactly Λ. Otherwise one of the trips joins opposite robots and has length 2. The other has length ‖u - v‖ or ‖u + v‖, and since the remaining one of these two numbers is at most 2, the sum is again at least Λ. This is the argument of [1, Theorem 3]; we checked it in Lean. ∎
