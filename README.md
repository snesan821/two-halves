# Two halves are enough when an adversary deletes the bins

Sri Nesan · 27 December 2026

A million bins hold one ball each. An opponent sees everything and closes one bin after the other. Each time we split the balls of the closed bin into two halves and put each half into a random open bin. How often do the balls have to be moved, and how full can a bin become?

[Read the paper](paper.pdf) · [Source](paper.tex) · Formal statements for [moves](lean/Bins/Statement.lean) and [largest load](lean/Bins/PeakStatement.lean) · [The game in Lean](lean/Bins/Game.lean)

## An example

Play until one of the million bins is left.

* The opponent can force at least 13 moves per ball, no matter how we redistribute the balls.
* With two halves the expected number of moves per ball is at most 101, whatever the opponent does. Except with probability one in a million it is at most 224.
* As long as at least half of the bins are open, no bin ever holds 150 or more balls, except with probability less than 0.009. This holds with two halves and against every opponent.
* In 200 simulated games against an opponent who always closes a fullest bin the number of moves per ball was between 35.8 and 38.5, and until half of the bins were closed no bin held more than 11 balls.
* If all balls of a closed bin stay together, the same opponent gets 500,000 moves per ball in the simulation.

## Result

There are $n\ge2$ balls in $n$ bins. An adaptive adversary, who knows the whole history, deletes bins until $r$ are left. The balls of a deleted bin are split into $d\ge2$ groups whose sizes differ by at most one, and each group goes to a random remaining bin. The recourse $R_r$ is the total number of moves, and $M_r$ is the largest load of any bin at any time.

* **All moves.** Start with one ball per bin or with every ball in a random bin. For $r\le n/2$ the expected recourse is at most $105n\ln(n/r)$, for every $d$ and every adversary. For $d=2$ the factor is $27.4$. With probability at least $1-152/n$ we have $R_r\le370dn\ln(n/r)$ for all $r\le n/2$ at once. An adversary who deletes a fullest bin always forces at least $\frac n2\ln(n/r)$.
* **From any start.** Down to the last bin the recourse is of order $n\ln n$, in expectation and for fixed $d$ also with probability $1-n^{-b}$ for any fixed $b$.
* **The largest load until half of the bins are deleted.** For $d=2$ and $r=n/2\ge1000$ no bin ever holds more than $11.8\ln(1+0.32n)$ balls, except with probability at most $8900/n$.
* **The largest load in general.** For fixed $d$ and $r\le n/2$ the largest load that an adversary can force is of order $\frac nr\bigl(1+\ln r/d^{\ell(r)}\bigr)$. Here $\ell(r)$, usually written log-star, is the number of times one has to take the logarithm of $r$ until the result is at most 1. The constants are huge. This describes growth and is not a guarantee for a real system.

## The questions

[Fine, Kaplan and Stemmer, ICALP 2025, p. 77:16](https://doi.org/10.4230/LIPIcs.ICALP.2025.77) asked for the recourse when the balls are split into two equal groups. [Kaplan, Sapir and Stemmer, APPROX/RANDOM 2026, pp. 54:4 and 54:11](https://doi.org/10.4230/LIPIcs.APPROX/RANDOM.2026.54) proved $O(n)$ moves and, with constant probability, a polylogarithmic largest load for two groups after $n/2$ deletions. They left open what happens when the number of deletions approaches $n$. An AI assistant searched the public web, arXiv and the 2026 proceedings on 27 December 2026 and found no earlier answer. Such a search can miss one.

## Formal proof

The proof assistant Lean has checked everything under Result and the first three points of the example, for this scheme. Some numbers in the text, such as 105 and 370, are rounded up from the constants in the Lean statements. It has not checked the simulation. For the largest load the Lean proof follows the same plan as the proof in the paper but differs in details, and the constants in Theorem 3(b) and (c) are those of the Lean proof.

| Paper | Lean theorem |
|---|---|
| Theorem 1(a) | `expected_moves`, `expected_order` |
| Theorem 1(b) | `all_moves`, `deep_horizons` |
| Theorem 1(c), for this scheme with independent destinations | `matching`, `matching_mean` |
| Theorem 2(a) | `expected_from` |
| Theorem 2(b) | `arbitrary_start` |
| Theorem 2(c) | `one_survivor` |
| The example, moves | `million` |
| Theorem 3(a) | `first_peak` |
| Theorem 3(b) | `peak_upper` |
| Theorem 3(c) | `peak_lower` |
| Theorem 3(d) | `half_peak`, `million_peak` |
| For fixed $d$ the exceptional probabilities in (b) and (c) vanish | `errors_vanish` |
| Lemma 5 | `raise_exponent` |
| The game with recorded loads is the same game | `same_game` |

The last eight theorems are in [PeakStatement.lean](lean/Bins/PeakStatement.lean), the others in [Statement.lean](lean/Bins/Statement.lean).

| Step | Files in [lean/Bins](lean/Bins) |
|---|---|
| Even splits, what the groups do on landing, Lemma 1 | Charge, Landing |
| The two rules for the destinations | Draw |
| Lemma 2 | Moments, Product, ChargeMGF, Mean |
| Lemma 3 | Step |
| The game with an adaptive adversary | Game |
| Theorem 1(a), Theorem 2(a) | Mean |
| Theorem 1(b) | Barrier, Bounds |
| Theorem 1(c) | Witness |
| Theorem 2(b) | Exact |
| Theorem 3 | the folder [Peak](lean/Bins/Peak). (a) ends in First, Lemma 5 is in Amplify, (b) ends in Upper, (c) in Adversary and Lower, (d) in Million |

To check it, you need Git, curl and the Lean installer [elan](https://github.com/leanprover/elan). Run the following in this folder. The second line downloads a compiled copy of the library Mathlib, several gigabytes. The versions of Lean and Mathlib are pinned.

```
cd lean
lake exe cache get
./build.sh
```

The build prints the axioms used by the theorems. They are Lean's standard ones, `propext`, `Classical.choice` and `Quot.sound`. With `REPLAY=1 ./build.sh` every proof is also replayed by `leanchecker`.

## Checks

[check/verify.py](check/verify.py) tests the inequalities for a single deletion on all positions with up to 7 balls, for up to 4 groups and few bins, and computes the best adversary for up to 12 balls. It needs only Python 3 and less than a minute. [check/simulate.c](check/simulate.c) plays the real game, and [check/simulation.txt](check/simulation.txt) is its output for a million balls.

```
python3 check/verify.py
cc -O2 -o simulate check/simulate.c
./simulate 1000000 2 full one indep 200
```

These are tests and prove nothing.

## Who did what

OpenAI's GPT-6.3 Astra found the proofs and wrote the Lean proofs. Anthropic's Claude Opus 5.6 checked them, sharpened some of the estimates and wrote the paper. Sri Nesan ran the project. No mathematician has refereed the paper.

Code is under the MIT License. The paper and the explanatory text are under CC BY 4.0. See [LICENSE](LICENSE).
