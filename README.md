# Polynomial Domains Cannot Give a Quadratic Transductive Mistake Gap

**Answer: No.** The polynomial-domain question in [Chase, Hanneke, Moran and
Shafer, NeurIPS 2025, §3 item 2](TARGET.md) has a negative answer. A binary
class of Littlestone dimension $d$ on a domain of size $N$ forces at least
$d/\log_2(N+1)$ deterministic transductive mistakes. In particular, a
polynomial-size domain forces $\Omega(d/\log d)$ mistakes, so a guarantee of
$O(\sqrt d)$ requires $N=\exp(\Omega(\sqrt d))$.

Fix one announced enumeration of the domain. The learner's mistake
positions recover every label by replaying the learner from the beginning,
which gives the stronger counting bound
$2^d\leq \sum_{j=0}^{m}\binom{N}{j}$ for a mistake cap $m$.
The paper credits the pre-existing classical obstruction and encoding by
Ben-David, Kushilevitz and Mansour (1997) and gives a direct proof for the
question in the NeurIPS paper. This is not a claim of a new general
mistake-bound theorem or of publication at NeurIPS.

- [Proof (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex)
- [Locked statement](TARGET.md) · [Adversarial review](REVIEW.md) · [Status](STATUS.md)
- [Lean source](lean/DomainTradeoff.lean) · [Axiom audit](lean/Audit.lean) · [Build log](lean/build.log)
- [Independent exact checks](verification/README.md) · [Replay log](verification/verify.log)

## Reproduce

Install the Lean version in `lean/lean-toolchain` using Elan. On a fresh
checkout, run `lake exe cache get` from `lean/` to download the pinned
Mathlib cache, or let Lake build dependencies from source. Then from the
repository root run:

```sh
python3 lean/check.py
python3 verification/check.py
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

Lean checks the recursive shattering count, mistake-record injectivity,
the binomial and power bounds, and the polynomial-domain impossibility
on an unbounded subsequence. The randomized variant and the sharper bound
using $e$ are in the paper only.
