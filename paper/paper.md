# Four robots are the worst case: freeze-tag in convex position

Artem Miroshnichenko, 29 December 2026

Repository: https://github.com/miroshnichenkoai/freeze-tag-convex

## Abstract

One robot is awake at the centre of a disk of radius 1. The others sleep somewhere in the disk. A robot wakes another by driving to it at speed 1, and from then on both can drive. The **freeze-tag problem** asks how soon all of them can be awake [4].

**Four robots are the worst case when a rubber band stretched around the sleeping robots touches every one of them.** Such robots are in **convex position**. We prove that in every **norm**, that is, for every way of measuring distance, any number of them can be awake by time 1 + Λ.

The 1 is a first trip from the centre to the edge of the disk, and Λ is two more trips between robots. Λ depends on the norm and lies between 2√2 and 4. With ordinary distance the time is 1 + 2√2, about 3.83, and four robots at the corners of the largest square need all of it.

In 2024 Bonichon, Casteigts, Gavoille and Hanusse conjectured the same for robots anywhere in the disk [1]. In convex position it was known for any number of robots only with ordinary, city-block and maximum distance, and with norms that a linear map turns into one of them. To our knowledge the result for all other norms is new.

The proof is written in Lean 4 with its library Mathlib [10, 11]. A small program, the kernel, checks every step, and a second, separate kernel accepts it too. The largest part, the case of 10 to 16 robots, is a calculation that our separate Python program checks too. No human referee has checked the proof yet. Robots inside the band are not covered, so the full conjecture stays open.

## 1. Four robots can need more time than sixteen

![Figure 1](figures/figure1.png)

*Figure 1. The numbers are wake-up times. A faster plan for sixteen robots may exist.*

**Four sleeping robots need 3.83.** The black dot in Figure 1 is the **central robot**, the one that is awake at the start. It reaches a corner at time 1. Now two robots can drive and three are asleep. Two robots cannot wake three with one trip each, so some robot wakes only after two more trips in a row. Every trip between corners is at least √2 long, the side of the square. So the last robot wakes at 1 + 2√2 or later, whatever the plan.

**The sixteen robots of Figure 1 are awake at 2.63.** More robots need more trips, but every robot that wakes up can wake others. At time 1.41 six robots are driving. Four of them cross the disk and wake robots on the far side. For other convex placements our theorem guarantees 3.83.

**The middle sizes are the hardest to prove.** In a large group many robots soon drive at once, and in a group smaller than four there are few robots to wake. Our earlier work [6] settled up to 9 robots on the edge of the disk. The case of 10 to 16 robots needed a computer.

## 2. The theorem

**Norms.** A norm is a rule that gives the length of every move. Its unit disk is the set of points at distance at most 1 from the centre. It can be any convex shape symmetric about the centre.

With **city-block distance** robots move along a street grid, and the disk is a diamond. **Maximum distance** describes a crane with two motors that moves sideways and forward at once. A trip takes as long as its longer part, and the disk is a square. The disk can also be a hexagon, as in the middle of Figure 2.

**The number Λ.** Among all parallelograms inside the disk take the one with the longest perimeter, measured in the same norm. Λ is half of that perimeter, which is the length of two neighbouring sides. We call the time 1 + Λ the **deadline**.

![Figure 2](figures/figure2.png)

*Figure 2. The gold parallelogram has the longest perimeter. Robots at its corners need 1 + Λ.*

**Theorem 1.** Let finitely many robots sleep in convex position in the unit disk of a norm on the plane. All of them can be awake by time 1 + Λ, and for some placements of four robots no smaller time is enough.

The new part is that 1 + Λ is always enough. It was known that in every norm four robots can need all of it [1, Theorem 3]. If the sides of the parallelogram differ in length, this takes one more step than in Section 1. The step is at the end of the Appendix.

A robot may also lie on a straight part of the band, between two of its corners. All robots may lie on one line, and several may share one point.

*Table 1. Where it is known that time 1 + Λ is enough.*

|Where the robots sleep|Norm|How many|Source|
|---|---|---|---|
|Anywhere in the disk|City-block and maximum|Any number|Bonichon et al., 2024 [1]|
|Anywhere in the disk|Ordinary|Up to 7, and 281 or more|Bonichon et al., 2024 [2]|
|Anywhere in the disk|Any|Up to 4, and 929 or more|[1], our calculation (Section 7)|
|Convex position|Ordinary|Any number|Bonichon et al., 2024 [2]|
|On the edge of the disk|Any|Up to 9|our earlier work [6]|
|**Convex position**|**Any**|**Any number**|**this paper**|
|Anywhere in the disk|Any|Any number|open|

## 3. The idea of the proof

**Step 1. Move every robot to the edge.** Each robot touches the band, so some line through it has all the others on one side. We push the robot away from that side until it reaches the edge of the disk. We call this edge the **circle**, also when the disk is a diamond.

The push must not make any distance shorter. Then any plan for the new positions is at least as fast for the old ones. Distances from the centre can only grow. For the distances between robots, a push at a right angle to the line is known to work with ordinary distance [3, Lemma 3.4]. We show that every norm has a direction that works (Appendix, Lemma 1).

![Figure 3](figures/figure3.png)

*Figure 3. None of the 36 distances between the nine robots got shorter. Two of them are drawn.*

**Step 2. See how far a robot gets before the deadline.** The **starting robot** is the sleeping robot that is woken first. It wakes at time 1, so time Λ is left. Let L be the length of the circle in its own norm. It is 2π for ordinary and 8 for city-block distance. Two facts hold for every norm.

- A robot that follows the circle for time Λ passes at least 0.425 of it.
- Crossing the disk takes at most time 2. A robot woken within L/8 of the starting robot, measured along the circle, still has time 2 left.

Both follow from Λ ≥ 2√2 and the bound L ≤ 8 - (4 - Λ)², which we prove (Appendix, Lemma 2).

**Step 3. Choose the plan by the number of robots.** For 9 or fewer we use our earlier proof for points on the circle [6].

![Figure 4](figures/figure4.png)

*Figure 4. The starting robot is at the bottom, and L is the length of the circle. An arc has the colour of the robots that wake that part. The lower blue arc marks where the helpers sleep, and the grey arc marks the block of five.*

- **10 to 16.** The central robot and the starting robot are the two **drivers**. They go round the circle in opposite directions and miss only a **far window**, 0.15 of the circle. Robots woken within L/8 of the starting robot are the **helpers**. These cross the disk to the far window.
- **17 or more.** Some five neighbours stand close together, because the average gap is small. The middle one is the starting robot. The two drivers wake the other four on the way, and these four helpers cross the disk. Together the six routes cover the whole circle.

**The plan for 10 to 16 robots can be late for some starting robots.** A plan is **late** if some robot wakes after the deadline. So we consider every robot as the starting robot, with 20 or more variants of the plan for each. For 13 to 16 robots we add the plan for 17 or more, and for 14 robots two more plans. These plans are never all late.

## 4. The proof for 10 to 16 robots

**The plans for 10 to 16 robots cannot all be late.** For each plan we list the ways in which it can be late. Each way is a few inequalities between positions on the circle, for example "a robot is in the far window, and the starting robot's nearest neighbour on each side is more than L/8 away". If every plan were late, one way from each list would have to hold. The computer showed that no positions satisfy that.

**One contradiction in full, for 10 robots.** Number the robots 0 to 9 round the circle and measure along it in parts of its length.

Let robot 0 start. One way to be late is that robots 4 and 5 are both in the far window. In this plan robot 1, the nearest one, crosses to robot 4 and goes on to robot 5. This way to be late needs two things. The stretch from 0 to 5 is at most half of the circle, and the gaps from 0 to 1 and from 4 to 5 add up to more than 0.11875 of it.

Now let robot 4 start. One way to be late is that robot 1 and another robot are in the far window, both on the side of robot 5. The stretch from 4 through 5 to 1 is then at most half of the circle, so the stretch from 1 to 4 is at least half.

But the stretch from 1 to 4 is a part of the stretch from 0 to 5. If the part is at least half and the whole at most half, nothing is left for the gaps from 0 to 1 and from 4 to 5. They add up to 0, not to more than 0.11875. So the two ways never happen together. Both are condition 1 of the Appendix.

**The evidence is a certificate, a long sequence of small steps.** Each step is a statement of one of four kinds.

- One of the ways in a list must hold.
- A way contains a certain inequality.
- Certain inequalities cannot hold together, because a weighted sum of them is impossible.
- A new statement follows from earlier steps. The last one is a contradiction.

For 10 robots there are 20 variants of the plan for each of the 10 starting robots. This gives 200 lists, and one more only fixes the numbering of the robots.

*Table 2. The certificates. The number of steps also depends on how the search went.*

|Robots|Lists|Ways in all lists|Steps in the certificate|
|---:|---:|---:|---:|
|10|201|3,091|7,442|
|11|243|4,291|9,645|
|12|289|5,809|13,798|
|13|352|7,710|13,278|
|14|410|10,111|19,572|
|15|466|12,826|40,333|
|16|529|16,177|22,174|

**You do not have to trust the program that found the steps.** Lean checks every step, and so does our Python program. The Python program builds the inequalities itself, in whole numbers.

## 5. How we checked the proof

This is Theorem 1 in Lean.

```lean
theorem convex_position_sharp (hdim : Module.finrank ℝ V = 2) :
    IsLeast {B | ConvexDeadline V B} (1 + bigLambda V)
```

Here `V` is a space with any norm, `hdim` says that it is a plane, and `bigLambda V` is Λ. `ConvexDeadline V B` says that time B is enough for every finite placement in convex position. `IsLeast` says that 1 + Λ is the smallest of these times.

|Check|Result|
|---|---|
|Lean 4 builds all 1,022 files of the proof|passed, with no `sorry`, which marks a missing proof, and no axioms beyond the three standard ones of Lean|
|`lake comparator` checks that the proved statement is the one in `lean/Challenge.lean`, and sends the proof through Lean's kernel and nanoda, a separate kernel|passed in both kernels|
|`leanchecker` sends every file through Lean's kernel again|all 1,022 files passed|
|`certificates.py` checks the certificates in whole numbers and shares no code with Lean|all 126,242 steps accepted|
|`mutations.py` makes one change in each of 6,978 randomly chosen steps|all 6,978 rejected|
|`schedules.py` finds a plan and measures it in exact fractions, for random norms with Λ from 2.8285 to 4 and 28 different numbers of robots from 1 to 60, in convex position|a plan in time for all 42,000 placements|
|`schedules.py` tries every plan for the four robots of Figure 2, in 1,500 random norms|the best plan takes exactly 1 + Λ|
|GPT 6.3 Astra translates the Lean statement back to English without seeing this text, and a second session compares it with the conjecture in [1]|no difference, apart from convex position|

GPT 6.3 Astra is also one of the models that found the proof, so its check is not independent. The output of every check is in `evidence/`.

## 6. Ideas that failed

- **One robot per half of the circle.** We hoped that a robot standing on the circle, with the robots it wakes, can always wake everyone on the next half circle in time Λ. That would give a proof without cases. This is false. In one norm whose disk is an irregular octagon, five robots take 2.91 and Λ is 2.84 (`check/half_circle.py`).
- **A simple rule for the starting robot.** We tried to start at the end of the largest gap, or opposite its middle. For each of these rules our search found placements where the plan is late. So the proof looks at all starting robots.
- **One argument for every size.** The argument for 17 or more robots uses the average gap. For ordinary distance it works from 15 robots on. For some norms it fails at 16. An example is the norm whose disk is a regular octagon. It has the same Λ as ordinary distance, 2.83, but its circle is longer, 6.63 instead of 6.28.

## 7. Related work

The problem is from Arkin et al. [4]. The conjecture is from Bonichon et al. [1], who prove it for city-block and maximum distance. In June 2026 three of its authors still call the general case a conjecture [7].

**Ordinary distance.** The authors of [2] prove the case of convex position, and [3] has the full proofs. The proofs in [3] and [7, Lemma 18] also push robots out to the circle, and Step 1 extends this to every norm. For robots anywhere in the disk the best published bound is 4.31 [8], against the conjectured 3.83.

**Other norms.** The authors of [1] state their result for up to 4 robots. A norm that becomes ordinary, city-block or maximum distance after a linear map was covered before as well. An example is a norm whose disk is an ellipse.

**The number 929 in Table 1 is our calculation.** It uses the method of Proposition 15 in [1], their bound L/2 ≤ 4, and Λ ≥ 2√2 [5]. Their formula as printed gives 900. But the method needs 30 robots in the fullest of 32 equal sectors, and 900 robots guarantee only 29. For some norms the same calculation gives a smaller number.

**Robots inside the band.** For ordinary distance, [9] conjectures that the worst placements lie on the circle. If that is true in every norm, Theorem 1 gives the full conjecture.

**We found no earlier proof for other norms** in OpenAlex, Semantic Scholar and arXiv. We went through the 62 papers in OpenAlex that cite ten key papers of the area, named in `evidence/README.md`. We did not search Google Scholar. If you know one, please open an issue.

## 8. Limits

- **Robots inside the band are not covered.** No line through such a robot has all the others on one side, so Step 1 does not apply to it.
- The robots know all positions in advance, drive at the same speed and meet no obstacles.
- The repository holds the certificates and the programs that check them, but not the programs that found them.
- **No tool checks that the Lean definitions mean what we say.** They take 15 lines in `lean/Challenge.lean`. Please read them.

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

Each step names the Lean file that contains it. ‖·‖ is the norm, *K* its unit disk, and the *circle* is the boundary of *K*. A plan is a tree in which each robot, once reached, starts at most two further branches. Its time is the length of the longest branch. By the triangle inequality, waiting and detours never help.

**Lemma 1 (push out, `DiskConvex.lean`).** *Let P be a finite set in K in convex position. Each p in P can be moved to a point p' of the circle so that ‖p' - q'‖ ≥ ‖p - q‖ for all p, q.*

For each line through 0 fix, once and for all, a linear function f with ‖f‖ ≤ 1 and |f(w)| = ‖w‖ on that line (Hahn-Banach). For each p take a linear function h ≠ 0 whose largest value on P is at p. It exists because p is on the boundary of the convex hull. Let f be the function fixed for the line h = 0, and let e be the vector with h(e) = 1 and f(e) = 0. Put p' = p + te, where t ≥ 0 is chosen so that ‖p'‖ = 1.

Take p ≠ q, and let u = p - q. Let g be the function fixed for the line through u, with its sign changed if needed, so that g(u) = ‖u‖. We claim that g(e) ≥ 0 for the vector e of p. We know h(u) ≥ 0. If h(u) = 0, then u lies on the line h = 0, so g is f or -f and g(e) = 0. If h(u) > 0, then w = u - h(u)e lies on the line h = 0. So ‖w‖ = |f(w)| = |f(u)| ≤ ‖u‖, and g(u) - h(u)g(e) = g(w) ≤ ‖w‖ ≤ ‖u‖ = g(u). Hence g(e) ≥ 0. In the same way g is at most 0 on the vector of q. Therefore ‖p' - q'‖ ≥ g(p' - q') ≥ g(u) = ‖p - q‖. ∎

The first trip does not get shorter either, since ‖p'‖ = 1 ≥ ‖p‖. Robots that sleep at one point wake together. So it is enough to wake robots on the circle.

**Lemma 2 (length of the circle, `DiskPerimeter.lean`, with the bounds on Λ in `Circle.lean` and the last two bounds in `Boundary/Cycle.lean`).** *2√2 ≤ Λ ≤ 4 and L ≤ 8 - (4 - Λ)². Hence L ≤ (8 - 4√2)Λ, 17L/40 ≤ Λ and L/8 + 2 ≤ Λ.*

Λ is the maximum of ‖u + v‖ + ‖u - v‖ over u, v in K, so Λ ≤ 4. Every normed plane has unit vectors with ‖u + v‖ and ‖u - v‖ both at least √2 ([5], proved in `GaoLau.lean`), so Λ ≥ 2√2.

Take unit vectors x, y whose determinant is largest, and write points as ax + by. Because the determinant is largest, every point of K satisfies |a| ≤ 1, |b| ≤ 1, |a + b| ≤ m and |a - b| ≤ M, where m = ‖x - y‖ and M = ‖x + y‖. So K lies in an octagon. A convex curve is not longer than a convex curve around it, which gives L ≤ 2(2(m + M - 2) + m(2 - m) + M(2 - M)) ≤ 8 - (4 - m - M)². Since m + M ≤ Λ ≤ 4, the first claim follows. Adding (Λ - 2√2)² ≥ 0 to the right side gives L ≤ (8 - 4√2)Λ. Since 17(8 - 4√2)/40 < 1, also 17L/40 ≤ Λ. Finally, L/8 ≤ 1 - (4 - Λ)²/8, and the right side is at most Λ - 2 because Λ² ≥ 8. ∎

**Lemma 3 (two trips in a half circle, `DiskFiveRays.lean`).** *If a, b, c lie on the circle in this order within a half turn, then ‖b - a‖ + ‖c - b‖ ≤ Λ.*

The distance from b grows as a point moves along the circle from b to -b. So ‖c - b‖ ≤ ‖-a - b‖, and the sum is at most ‖a - b‖ + ‖a + b‖ ≤ Λ. ∎

**Nine robots or fewer (`MainFull.lean`).** This is the theorem of our earlier repository [6]. Its Lean proof is included here.

**Seventeen robots or more (`DiskRelays.lean`).** Number the n robots around the circle and let d(i) be the distance, in the norm, from robot i to the next. The d(i) add up to at most L. For five neighbours i, ..., i + 4 put S(i) = d(i) + 2d(i + 1) + 2d(i + 2) + d(i + 3). The S(i) add up to at most 6L, so some S(i) is at most 6L/n.

The central robot wakes the middle one of these five at time at most 1. The two drivers go left and right, wake two robots each and continue around the circle. The four helpers that they wake cross the disk, which takes each at most time 2, and then follow the circle too. Each of the six has until time 1 + Λ. Adding up the time that they have left, the whole circle is covered if

d(1) + ... + d(n) + S(i) ≤ 6Λ - 8 and S(i) ≤ Λ.

By Lemma 2 the left side of the first condition is at most (1 + 6/17)(8 - 4√2)Λ < 3.1702Λ. This is at most 6Λ - 8 when Λ ≥ 2.8271, and Λ ≥ 2√2 > 2.8284. The second condition follows in the same way. ∎

**Ten to sixteen robots (`Boundary/`).** Measure positions along the circle in units of L/16800. By Lemma 2 a driver can follow the circle for 7,140 units, 17/40 of it, in time Λ, and a robot woken within 2,100 units, 1/8 of it, can still reach any point. Number the robots so that the gap after robot 0 is the shortest. The *far window* of a starting robot is the part more than 7,140 units away in both directions. The point opposite the start splits it into two sides. Suppose every plan is late. Then for every starting robot:

1. *One side is late.* On one side the nearest robot is u units away, and the far window holds two robots of that side whose distances from the start differ by s, with u + s > 1,995, which is 0.11875 of the circle. Otherwise the nearest robot crosses to the first of them and follows the circle. If the window holds only one robot of that side, the nearest robot reaches it in time by Lemma 3. If the side is empty before the window, the driver crosses to the window itself. (`Sweep.lean`, `Sides.lean`)
2. *Too few helpers.* The far window holds more robots than there are within 2,100 units of the start. Otherwise a helper crosses to each robot of the window. (`Windows.lean`, `Counts.lean`)
3. *Splitting is late.* For every robot in the far window, at distance v from the point opposite the start, and for the nearest robot on either side, at distance u from the start, we have u + v > 735. Otherwise the nearest robot crosses to it and the two share the window. (`Windows.lean`, `Counts.lean`)
4. *For 13 to 16 robots, no five are close.* For every five neighbours the sum S(i), measured along the circle, is more than 5,936 units. Otherwise the plan for seventeen robots works. (`RelayObstruction.lean`)

For 14 robots two more plans are late, whatever the starting robot (`Pairs.lean`, `Shortcuts.lean`):

- *Seven pairs.* Split the circle into seven pairs of neighbours, in either of the two ways. Then the gaps inside the pairs add up to more than 2,400 units, or one of them is more than 672, or some pair together with the gap after it is longer than 2,800.
- *A shortcut.* For some robot, the gap after it is more than 2,100 units, or the next five gaps add up to more than 7,140, or the next four plus the first one again to more than 7,000, or the next six to more than 8,400.

In conditions 1 and 3 the plans are late only above 2,100 and 840 units. We use limits 105 units lower, and in the shortcut 7,000 instead of 7,140, so the certificates prove more than needed. All conditions are linear inequalities in the positions. The certificates of Section 4 show that they contradict each other for every n from 10 to 16. ∎

**No smaller time is enough (`DiskSharp.lean`).** Take u, v on the circle with ‖u + v‖ + ‖u - v‖ = Λ and put robots at u, -u, v, -v. The first one wakes at time 1. Two drivers share the other three, so some branch continues with two trips, from a to b to c, between different robots. If a and c are opposite, the trips add up to exactly Λ. Otherwise one of the trips joins opposite robots and has length 2. The other has length ‖u - v‖ or ‖u + v‖, and since the remaining one of these two numbers is at most 2, the sum is again at least Λ. This is the argument of [1, Theorem 3], which we checked in Lean. ∎
