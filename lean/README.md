# Lean proof and scope

The final declaration is [`Compressed.optimum`](Optimum.lean). It quantifies over integers $1\le d\le N$. Let $\ell=\lfloor\log_2(1+N/d)\rfloor$. It establishes the existence of the **least** achievable uniform mistake cap $u$ and the inequalities

$$
d\le 8u^2,\qquad d\le 8\ell u,\qquad
u\min\{\lfloor\sqrt d\rfloor+1,\ell+1\}\le728d.
$$

`Attains` fixes a finite domain and a binary class of dimension exactly $d$ before quantifying over lists. A class is a predicate on functions, not a promise of a particular internal representation. `Strategy` asks for a guess followed by a continuation for every label with nonempty restriction. Repetition is permitted. `Tree` uses `Tracks`: the query at index $i$ depends only on bits strictly before $i$. Different nodes need not use different points.

## Proof map

All theorem names below are in the `Compressed` namespace.

| Files | Main declarations | Role |
| --- | --- | --- |
| [Cover](Cover.lean), [Decoder](Decoder.lean) | `greedy`, `prefix_cover`, `alarm_group`, `adaptive_decoding`, `stopping_certificate` | One-sided cover with a shared positive witness within each surviving group |
| [Weight](Weight.lean), [Game](Game.lean) | `weighted_bound`, `prefix_game`, `halving`, `block_game` | Weighted phase and exact halving for distinct announcements, given the three combinatorial bounds |
| [Count](Count.lean), [Packing](Packing.lean) | `cylinder_count`, `union_count`, `fresh_inj`, `hash_exists` | Counting hash records by distinct node coordinates, allowing coincident instances |
| [Noise](Noise.lean), [Scale](Scale.lean) | `full_rectangle`, `alarm_rectangle`, `noise_exists`, `square_block` | Off-path label counts and all numerical requirements, with no assumed good distribution |
| [Repeat](Repeat.lean), [Family](Family.lean) | `all_announcements`, `tracks_injective`, `dimension_exact`, `shorten` | Memoization, exact dimension and the last smaller block |
| [Product](Product.lean), [Budget](Budget.lean) | `tracks_join`, `play_join`, `combine`, `pad`, `cube`, `scale_room`, `exact_upper` | Interleaved blocks, domain size and upper cost, including the small-parameter case |
| [Lower](Lower.lean), [Branch](Branch.lean), [Frontier](Frontier.lean) | `class_encoding`, `coding_log`, `advance_frontier`, `layer_charge` | Coding injection and balanced-branch lower bounds |
| [Tradeoff](Tradeoff.lean), [Universal](Universal.lean), [Optimum](Optimum.lean) | `integer_tradeoff`, `lower_any`, `upper_any`, `optimum` | Passage from enumerated functions to arbitrary classes and the extremum over designs |

The files replace probabilistic estimates by finite counts. Correct votes are doubled instead of halving incorrect votes; the ratio of any two weights is unchanged. The paper explains why a winning decision tree for each announced list yields a deterministic learner in the source formulation, why a domain of cardinality $N$ can be used in place of $[N]$, and how the integer inequalities give the real-valued theorem and asymptotic consequences. These interpretations are not separate Lean statements. No running-time bound is asserted.

## Rebuild

Install Lean through elan, Git, Bash and Python 3.10 or later. From this directory, with network access for the dependencies:

```sh
lake exe cache get
./verify.sh
```

The [toolchain](lean-toolchain) selects Lean 4.33.1. The [dependency manifest](lake-manifest.json) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The script checks these versions, compiles the 18 proof modules sequentially into a fresh temporary directory with warnings as errors, then checks [Probe.lean](Probe.lean) and validates the output against the theorem roster and source hashes. It does not overwrite the recorded transcript.

The [recorded run](../verification/proof-receipt.json) used preinstalled dependencies and a fresh project build directory with the same serial compiler flags. [build.log](build.log) contains 93 axiom reports. Every reported axiom belongs to `propext`, `Classical.choice`, `Quot.sound`. The [audit script](../verification/audit.py) checks the saved report without compiling, or a fresh report if passed a path. A saved report is not a substitute for a rebuild.
