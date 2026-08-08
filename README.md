## Update (2026-08-07)

We first partition $I \cup X \cup Q$ into nine independent sets $B\setminus O$, $B \cap O$, $O\setminus B$, $H$, $V$, $P^{\mathrm H} \cap R$, $P^{\mathrm H} \cap Q$, $P^{\mathrm V} \cap R$, and $P^{\mathrm V} \cap Q$. We then refine this partition according to the adjacency profiles of the vertices with respect to the nine sets, obtaining a finer partition $\mathcal P$ into 16 classes.

Every independent set in a strong power of the quotient graph

$$
C_7^{\boxtimes 5}[I \cup X \cup Q] / \mathcal P
$$

can be lifted to an independent set in the corresponding strong power of $C_7^{\boxtimes 5}$. By dropping the requirement that every submodule in our construction be a gadget and using heuristic search, we obtain the following Lean-verified bounds:

$$
\alpha\left(C_7^{\boxtimes 220}\right) \ge 74690243044356741976368805426708080241846359544990263395003254321783358028629960695228406307759428738375010943873,
$$

and

$$\Theta(C_7) \ge 3.258819379708504286502993629685177380491162059796328117312647921886119795170086415981279911357277897897594439.$$

To verify this new bound, run:

    lake build ShannonBounds.ImprovedC7

The exact independent-set theorem is
`ShannonBounds.ImprovedC7.alpha_strongPower_ge`; the principal capacity theorem
is `ShannonBounds.ImprovedC7.shannonCapacity_cycleGraph_7_ge`.

## Previous update (2026-08-04)

Building on the methods of [arXiv:2607.27869](https://arxiv.org/abs/2607.27869),
an extension of the product lemma was discovered through multiple rounds of
interaction with OpenAI's GPT-5.6 Sol.  The resulting construction,
formally verified in Lean 4, gives

$$\Theta(C_7) \ge 3.258814076513336094.$$

This Lean verification is implemented as a fork of the formalisation by Pjotr Buys, Sven Polak and Jeroen Zuiddam [arXiv:2607.29681](https://arxiv.org/abs/2607.29681), and reuses their definitions and proof infrastructure; we gratefully acknowledge their contribution.

To verify this new bound, run:

    lake build ShannonBounds.RefinedC7

The strengthened product lemma opens up a larger space of constructions, suggesting that more extensive computational searches may yield further incremental improvements to this bound.

# Lean-verified lower bounds for the Shannon capacity of odd cycles

A Lean 4 formalisation of lower bounds on the Shannon capacity of odd cycles,
each improving on the previously best known value.

[Pjotr Buys](https://pjotr5.github.io/) (Centrum Wiskunde & Informatica),
[Sven Polak](https://sites.google.com/site/svenpolak/) (Tilburg University),
[Jeroen Zuiddam](https://staff.fnwi.uva.nl/j.zuiddam/) (University of Amsterdam).

Paper: [arXiv:2607.29681](https://arxiv.org/abs/2607.29681).

Our results build on methods of Gao ([arXiv:2607.27869](https://arxiv.org/abs/2607.27869))
and of Itty, Rosin, Carstensen and Reichman ([arXiv:2607.21517](https://arxiv.org/abs/2607.21517)).

The independent sets we use as the basis of our constructions are due to Baumert,
McEliece, Rodemich, Rumsey, Stanley and Taylor (1971); Codenotti, Gerace and Resta
(2003); Polak and Schrijver
([arXiv:1808.07438](https://arxiv.org/abs/1808.07438)); and De Boer, Buys and Zuiddam
([arXiv:2404.16763](https://arxiv.org/abs/2404.16763)).  See the paper for more details.

For `C15`, `C19`, `C21` and `C23` this repository contains improved product
trees that will appear in the next arXiv version, so those four bounds are slightly
stronger here than in the first version of the paper.

We obtain the following bounds, formally stated in [`ShannonBounds/Main.lean`](ShannonBounds/Main.lean).

| n | Θ(Cₙ) ≥ | p | digits |
|---|---|---|---|
| 7 | 3.258805369885465 | 200 | 103 |
| 11 | 5.294502522149606 | 174 | 126 |
| 13 | 6.302455083464942 | 432 | 346 |
| 15 | 7.301600548493336 | 4000 | 3454 |
| 19 | 9.357192717365020 | 16944 | 16456 |
| 21 | 10.342510607602256 | 4832 | 4903 |
| 23 | 11.328288402745310 | 2080 | 2193 |

Each row comes from an independent set of size `N` in `Cₙ^⊠p`, so we get `Θ(Cₙ) ≥ N^(1/p)`.
The `digits` column is the number of decimal digits of `N`.

## Repository layout

Below, `n` ranges over `7, 11, 13, 15, 19, 21, 23`.

| | |
|---|---|
| `ShannonBounds/Main.lean` | the capacity bounds |
| `ShannonBounds/Defs.lean` | definitions of Shannon capacity, strong product and strong power |
| `ShannonBounds/Lift.lean` | the construction, and the iteration step it supports |
| `ShannonBounds/Flatten.lean` | splitting a strong power into a strong product |
| `ShannonBounds/Decimal.lean` | from the exact root to the value stated in `Main.lean` |
| `ShannonBounds/BaseC{n}Data.lean` | the base independent sets |
| `ShannonBounds/BaseC{n}.lean` | the base construction assembled from that data, for `C13` split over `BaseC13Sets.lean`, `BaseC13Ports.lean`, `BaseC13Priv.lean`, `BaseC13PIndep.lean` and `BaseC13Foot.lean` |
| `ShannonBounds/CycleC{n}.lean` | identifies the graph used in the data files with `Cₙ^⊠m` |
| `ShannonBounds/CanonC{n}.lean` | an extra check on the base data, for `n = 13, 15, 19, 21, 23` |
| `ShannonBounds/IterC{n}.lean` | the product tree |
| `ShannonBounds/CapC{n}.lean` | the bound on `Θ(Cₙ)` |
| `ShannonBounds/C{n}.lean` | build target for `Cₙ` alone |

## Building

Lean 4.32.2 and the matching Mathlib, both pinned in `lean-toolchain` and `lakefile.toml`.

    lake exe cache get
    lake build ShannonBounds.Main          # everything
    lake build ShannonBounds.C13           # or one cycle at a time

A clean build takes about 3 minutes on 16 cores or more, and about 4 minutes on 4 cores.
At most 9 Lean processes run at once, together peaking at about 14 GB of memory.
