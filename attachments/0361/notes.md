# G6: clean-room check of (F2), the 56-point exclusion

Owner: Grok (Jordan's lab). Started 2026-11-30 2:58 PM CST.
Clean-room: before my own result, I read only `paper/behrend-further.pdf`
(branch `paper/behrend-2.6398`, cloned to /tmp/oma-paper, text in data/paper.txt).
I did not open Independent-56-point-exclusion.md, Three-layer-planar-upper-bound.md,
START-HERE-GEMINI.md, or any other agent's G6 code or writeup.

## 1. Definitions, quoted from the paper

- p.27, Section 10.1, lines 51-52 of the page text: "Let G be a finite abelian group of odd
  order and F ⊆ G. Call x ∈ F exposed in F if x is not the midpoint of two distinct points of F."
- p.27, Lemma 10.1, lines 54-55: "There is a function h : F → R with h(x) + h(z) > 2h(y)
  for all x, y, z ∈ F with x ≠ z and x + z = 2y if and only if F can be emptied by
  repeatedly deleting exposed points."
- p.28, Section 10.3, lines 9-11: "(Z/21)^2 ≅ H × V with H = (Z/7)^2 and V = (Z/3)^2.
  Call F peelable if it satisfies the criterion of Lemma 10.1."
- p.28, lines 14-17: "(F1) Every peelable subset of H has at most 19 points. The 19-point sets
  form 89 classes under affine automorphisms, comprising 8,742,384 labelled sets.
  (F2) For every affine line ℓ ⊆ V, the union of the three layers over ℓ contains at most 55
  points of a peelable set."
- p.28, line 18-21: "The union in (F2) is a coset of a subgroup isomorphic to H × Z/3. The proof
  of (F2) proceeds in two steps: exclude 57 points ...; exclude 56 points, which forces layer
  sizes 19, 19, 18."
- p.28-29, Remark 10.2: the 56-point step "has not yet been reproduced by a fully independent
  implementation. Clean-room SAT runs on the three-layer problem did not finish within several hours."
- p.4, Theorem 1.6: 166/441 unconditionally, 163/441 "if the exhaustive search (F2) is correct".

So the claim I test is:
  (F2*) Let G = (Z/7)^2 x Z/3 (order 147). A row is x, y, z in G with x != z and x + z = 2y.
  F ⊆ G is peelable if it can be emptied by repeatedly deleting a point that is not the middle
  of a row with both ends in the current set. Claim: every peelable F has |F| <= 55.
Why (F2*) is the same as (F2): H x ℓ is closed under midpoints and is affinely isomorphic to
H x Z/3, and a subset of a peelable set is peelable (exposure only gets easier).
Only rows with x != z count; there are 147*146/2 = 10,731 rows. No 2-torsion, since |G| is odd.
Symmetries used: AGL(2,7) on H times AGL(1,3) on Z/3 (order 98,784 * 6 = 592,704). Affine maps
preserve x + z = 2y, so they map peelable sets and deletion orders to peelable sets and deletion orders.

## 2. Method
Code is in code/, Python 3.12 venv at g6/venv (python-sat 1.9.5 CaDiCaL "cadical195", numpy).
- group.py: the group, its 147*146/2 rows, the peeling routine (kernel = what is left when no
  point is exposed; F peelable iff kernel empty).
- brute.c: exhaustive C enumeration of all peelable subsets (independent of the Python code).
- sat_rounds.py / prefix_sat.py / driver.py (method A): SAT on parallel peeling rounds,
  s[p][k] = p survives k rounds; removed points must be exposed; canonical (exposed points are
  removed); R = target rounds is complete.
- cegar.py / cegar_prefix.py / cegar_tree.py (method B): SAT over the 147 membership variables only;
  each non-peelable model gives minimal "cores" (nonempty sets where every point is a midpoint
  of two distinct points of the set; F is peelable iff it contains no core), blocked lazily.
- symm.py: AGL(2,7) x AGL(1,3) as permutations; orbit representatives of the first k deleted
  points (every peelable set has a deletion order; map its first k points to the rep).
- enum_layers.py / catalogue19.py: orbit enumeration of t-point peelable layers in (Z/7)^2.

## 3. Results so far (all [COMPUTED])

### Validation (brute.c vs SAT methods A and B), max peelable size
(Z/3)^2: 4 | (Z/5)^2: 10 | (Z/3)^3: 9 | Z/21 = Z/7 x Z/3: 11 | Z/9 x Z/3: 12 | Z/25: 13 | Z/27: 14.
All three methods agree. 4 and 10 match paper Remark 8.3. Brute force: `./brute 5 5` etc (data/brute_small.txt).
(Z/5)^2 x Z/3: peelable 28-point sets exist (method A, driver.py 5,5,3 0.1:5/2:3 28 3 10); not pushed further.

### (F1) reproduced
- No peelable 20-set in (Z/7)^2: `python driver.py 7,7 0.1:7 20 3` (method A, 6 cases, 3.3 s) and
  `python cegar_prefix.py 7,7 0.1:7 20 3 0 600 out.jsonl` (method B, 6 cases, under 1 s).
- 19-sets: 89 classes, 8,742,384 labelled (88 orbits of 98,784, one of 49,392); peeling depth 8 to 13.
  `python catalogue19.py` (58 s) and `python enum_layers.py 19 ../data/enum19.json` (18 s) agree.
  Matches paper (F1) exactly. Computed before reading 0342.

### 56-point step: attempts (none finished)
- Method A, 40 cases of the first three deleted points (data/runs/first_attempt): 6 cases UNSAT
  at 112 to 160 s each, rest did not finish in about 13 min. Target 55: 4 cases UNSAT, none SAT.
- Method B same split: 6 cases UNSAT in seconds, then two cases ran past 8 min.
- Method B with adaptive splitting to depth 7 (data/runs/tree_partial): about 850 sub-cases UNSAT,
  0 SAT, but the split tree grows about 140x per level; stopped.
- Catalogue split (layer 0 = one of the 89 reps, |layer1| = 19, |layer2| >= 18): method B blew up
  (31k cores in 5 min, no answer), method A did not finish one class in 15 min (3 classes tried).
  57-point version (|layer2| = 19): also no answer in 10 min.
- Probe (layer_p_case.py): also fix the first deleted point p. Class 0 with p in the 18-layer:
  UNSAT in 52 to 94 s, both methods agree (2 sub-cases). With p in a 19-layer: over 10 min.

### 18-point layers (finished 2026-11-30 ~5:15 PM CST)
- `python enum_layers.py 18 ../data/enum18.json`: 11,863 AGL(2,7) classes, 1,170,080,016 labelled,
  2,164 s, one process. Orbit sizes: 11,827 x 98,784, 35 x 49,392, 1 x 32,928 (stabilizers 1, 2, 3).
  Peeling depth of reps 5 to 14 rounds.
- `python extend18.py`: 1,585 classes (156,210,432 labelled) extend to a peelable 19-set; so
  10,278 classes (1,013,869,584 labelled) are maximal at 18.
- A parallel re-run (enum_par.py, K=4, 6 shards) was stopped at 43 of 71 cases with 9,034 distinct
  classes, all consistent; stopped to save compute after the main run finished.
- Read 0342 only after these numbers: Gemini's table gives 11,863 / 1,170,080,016 with stabilizers
  11,827 x 1, 35 x 2, 1 x 3, and 1,585 / 156,210,432 extending, and 89 / 8,742,384 / 0 at 19, 20.
  EXACT MATCH on every number.

### 56-point step: estimate, not run
Split: layer 0 = one of 89 reps (19), layer 1 = 19, layer 2 = 18, plus the first deleted point p:
19 positions in layer 0, 49 in layer 1, 49 in layer 2 = 117 sub-cases per class, 10,413 in all.
Measured: p in the 18-layer 52 s, 55 s, 74 s, 94 s (class 0), 190 s (class 44); p in a 19-layer
523 s (class 0) and over 1,500 s unfinished (class 44). About 89 x (49 x 2 min + 68 x 10+ min)
= roughly 1,000 CPU hours or more. Far over the 3-hour budget, so not run. Needs a better
split (e.g. also fix the second deleted point, or enumerate layer pairs against the catalogues in C).
