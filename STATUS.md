STATUS: SOLVED

**Target:** NeurIPS 2025, Chase–Hanneke–Moran–Shafer, §3 item 2,
polynomial-domain question. The answer is **no**.

For domain size $N$, Littlestone dimension $d$, and a deterministic
realizable transductive mistake cap $m$, the proof gives
$2^d \leq \sum_{j=0}^m \binom Nj \leq (N+1)^m$. On polynomial domains this
forces $\Omega(d/\log d)$ mistakes, ruling out $O(\sqrt d)$. This is a direct
application of a classical obstruction, with prior art credited in the
paper and review.

- Complete proof: [PDF](paper/main.pdf) and [LaTeX](paper/main.tex).
- Source and adversarial audit: [TARGET.md](TARGET.md) and [REVIEW.md](REVIEW.md).
- Exact replay passed: 525,349 strategy/label pairs and 274 classes.
- Locked Lean 4.36.0 + Mathlib build and audit exited 0. No placeholders or
  errors; audited declarations use only `propext`, `Classical.choice`,
  and `Quot.sound`. Lake emitted module-style advisories only.
- No push or email. No claim that the other questions in source §3 or the
  full optimal tradeoff have been resolved.
