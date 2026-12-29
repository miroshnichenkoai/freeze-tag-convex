# What was checked

The checks ran on 27 and 28 December 2026. The Lean checks ran on Linux (14 cores, 30 GB of memory) on commit `1049068`. The
folder `lean/` has not changed since.

| File | Check | Command |
|---|---|---|
| `build.txt` | The proof builds from an empty build folder | `lake build FreezeTag Challenge Solution` |
| `axioms.txt` | Axioms behind the main theorem and its two halves | `lake env lean Axioms.lean` |
| `comparator_report.json` | The proved statement is the one of `Challenge.lean`, and Lean's kernel and nanoda accept the proof | `lake comparator --json`, see the main README |
| `leanchecker.txt` | `leanchecker` replays each of the 1,022 files | `lake env leanchecker FreezeTag.ConvexPosition` and so on |
| `certificates.txt` | The certificates for 10 to 16 robots, in whole numbers | `python3 check/certificates.py 10 11 12 13 14 15 16` |
| `mutations.txt` | Damaged certificates are rejected | `python3 check/mutations.py 10 11 12 13 14 15 16` |
| `schedules.txt` | Plans for random norms and placements, in exact fractions | `python3 check/schedules.py 2026 1500 $(seq 1 24) 30 40 50 60` |
| `half_circle.txt` | The counterexample of Section 6 of the paper | `python3 check/half_circle.py` |
| `statement.md` | GPT 6.3 Astra got only `Challenge.lean`, renamed, and said what it states. A new session compared this with the 2024 paper | |
| `literature.csv` | The 62 papers in OpenAlex that cite ten key papers of the area | |

The comparator ran for 8 hours 49 minutes, from 23:09 on 27 December to 07:58 on 28 December UTC. It used the files that we had
built before. If you do not trust them, run it in a fresh clone. We removed 1 MB of style warnings from its report and nothing
else.

GPT 6.3 Astra also wrote the proof for ten or more robots, so its reading of the statement is not independent of the author
of the proof.

## Literature search

We searched OpenAlex, Semantic Scholar and arXiv on 28 December 2026 for a proof of the convex case, or of the whole
conjecture, in norms other than ordinary, city-block and maximum distance. We found none.

- In OpenAlex we went through the titles of all 62 papers that cite ten key papers of the area. 29 of them mention waking
  robots or freeze-tag. The ten are Arkin et al. 2002, 2003 and 2006, Najafi Yazdi et al. 2015, Pedrosa and Silva 2023,
  Bonichon et al. 2024 (the paper with the conjecture and the one on ordinary distance), Alipour et al. 2024 and 2025, and
  Bonichon et al. 2026. No paper cites the last one yet, so it is not in `literature.csv`.
- The conjecture is from 2024. We read the abstracts of the later papers among the 29.
- We searched the full text of four papers on arXiv for norms and convex position: 2412.19706, 2507.16269, 2509.14357 and
  2606.21985. The last one, from June 2026, still calls the statement for every norm a conjecture.
- arXiv has no later paper with "freeze-tag" in its record.
- A model read the chapter on freeze-tag in the 2025 thesis of S. Odak. It treats ordinary distance only.

We did not search Google Scholar.

## Reviews

Claude Fable 5.2 reviewed the repository in several rounds, each by fresh readers that had not seen the work before. They saw the
repository and the source papers. In rounds 1, 2, 5, 6 and 10 one reader checked the mathematics and another one read the text for
the first time. In rounds 3, 4, 7 to 9, 11 and 12 one reader did both.

- **Rounds 1 to 4, 27 December.** They found no error in the mathematics. Rounds 3 and 4 corrected a rounded sum, the
  statement of what was known for other norms, and the source of the number 900.
- **What the reviews missed.** The file with the final theorem did not compile. The readers had read the Lean files but not
  built them. The build found it on 27 December. Two lines were corrected, and the statement did not change.
- **Round 5, 28 December.** It found no error in the mathematics, but two missing credits. It was known that in every norm
  four robots can need all of 1 + Λ, and pushing robots out to the circle was known for ordinary distance. The paper now credits
  both.
- **Round 6, 28 December.** It found no error in the mathematics, the statement or the credits. The ten papers of the search were
  not named, and this file now names them. The first-time reader asked for one step of a certificate in full, and Section 4 now
  has one.
- **Round 7, 28 December.** It found no error in the mathematics, but two omissions. The abstract left out that norms related to
  the three known ones by a linear map were covered before. The README did not say where the comparator comes from. Both are
  corrected.
- **Round 8, 28 December.** It found no error in our mathematics. The number 900 in the table of known results was wrong. We
  had taken it from the printed formula of Proposition 15 in the 2024 paper. The method of its proof, counted correctly,
  gives 929. The README had left out that the build ran out of memory more than once. Both are corrected.
- **Round 9, 28 December.** It checked the corrections of round 8 and the result of the comparator, and found no error. We
  made four sentences more exact afterwards.
- **Round 10, 29 December.** Before it we rewrote the paper and the README in simpler words and redrew the figures. One reader
  compared the new text with the old one, and the other one also had a published paper as a model of style. They found no error in
  the mathematics and no wrong number. The table of checks said that `schedules.py` looks for plans in exact fractions, but it
  only measures the found plan exactly. This is corrected.
- **Round 11, 29 December.** The reader had the reports of round 10 and checked the corrections. It found no error in the paper or
  the main README, and one inexact sentence in this file, which is corrected.
- **Round 12, 29 December.** Before it we made the wording plainer. The reader compared every changed sentence with the old one
  and with the proof. No statement had become false. The word "helpers" had one definition and was used for two different groups
  of robots. The paper now defines it separately for each plan.

No human referee has checked the proof, the statement or the paper.
