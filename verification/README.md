# Independent finite verification

Use Python 3.10 or newer, standard library only. Run from the repository root with assertions enabled:

```sh
python3 verification/verify.py | diff -u verification/verify.log -
python3 verification/audit.py
```

[`verify.py`](verify.py) works in exact integers, without sampling. Its finite examples probe the mechanisms used in the paper. They do not establish the large-parameter existence bound. The [expected output](verify.log) includes the following counts.

| Test | What is covered |
| --- | --- |
| Two-level exhaustive runs | 2,048 assignments of two buckets to three nodes and all off-path label completions. All 24 full query orders, maximal cover choices up to sibling equivalence, and all realizable targets are replayed. The small examples use the directly observed list sizes, not the asymptotic claims. |
| Three-level covers | 49,472 maximal greedy families, with all two-bucket hashes, all announced subsets and thresholds 1 through 3. In 25,840 cases the last shared level prevents tightening the allowance by one. |
| Collision stress | A five-level example with repeated queries has full list size 30 versus positive list size 2. The alarm is checked with the same witness set for the entire group. Together with the two-level runs, the replay covers 270,368 plays. |
| Lower bounds | 67,584 explicit coding injections; 4,100 layered adversary checks, of which 2,051 refute an excessive demand on the learner. Exact minimax values use a separate recursive game solver. |
| Block lift | 5,760 interleavings of full and shortened blocks, with repeated and constant queries. |
| Scale and rounding | The exponents and size inequalities are tested for every integer $k$ from 16 to 4,096. There are 87,445 parameter checks, including 46,485 probes around logarithmic thresholds. |

[`audit.py`](audit.py) separately checks the Lean source roster, hashes against the [proof receipt](proof-receipt.json), and every axiom report in the [saved transcript](../lean/build.log). For recompilation see the [Lean guide](../lean/README.md).
