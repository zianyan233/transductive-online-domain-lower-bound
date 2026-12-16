# The domain-size tradeoff in transductive online learning

**Yuanhongde Wang** · Preprint v2.0.0 · 16 December 2026

[Paper](paper/main.pdf) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25278741) · [Problem source](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=10) · [Scope and prior work](TARGET.md) · [Lean proof](lean/Optimum.lean) · [Exact checks](verification/README.md) · [Adversarial checks](REVIEW.md)

How much can a learner save by knowing the sequence of instances before seeing their labels? For a binary class with Littlestone dimension $d$, the best possible deterministic mistake bound is of order $\sqrt d$ if domain size is unconstrained. [Chase, Hanneke, Moran and Shafer (NeurIPS 2025, §3 item 2)](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=10) ask how this changes with the number of available instances.

## Result

Let $m(d,N)$ be the **minimum over classes** of Littlestone dimension exactly $d$ on $N$ points of their worst-case realizable transductive mistake bounds. For $1\le d\le N$,

$$
\frac18 \max\left\{\sqrt d,\frac{d}{\log_2(1+N/d)}\right\}
\le m(d,N)\le
728 \max\left\{\sqrt d,\frac{d}{\log_2(1+N/d)}\right\}.
$$

The upper bound requires just one fixed class for each pair $(d,N)$. It is **not** a guarantee for every class: all binary labelings on $d$ free coordinates, extended by zeros elsewhere, can force $d$ mistakes. The learner sees the full unlabeled sequence, repetitions included. Labels may depend on predictions but must remain consistent with one function in the class.

| Domain size as a function of $d$ | Best achievable order |
| --- | --- |
| Linear in $d$ | $d$ |
| $\Theta(d^a)$ with fixed $a>1$ | $d/\log_2 d$ |
| $\log_2 N=\Omega(\sqrt d)$ | $\sqrt d$ |

**What changed in v2.** The prior version only ruled out polynomial domains at the square-root rate. That obstruction follows from earlier mistake coding. The new part is the matching upper bound throughout the range. It uses a shattered tree with many nodes sharing instances, a one-sided cover of an announced prefix, and a deterministic switch to exact halving. This is not a polynomial-time construction or a determination of the leading constant.

## Reproduce

Use Python 3.10 or later and [install the pinned Lean dependencies](lean/README.md). Run from the repository root:

```sh
python3 verification/verify.py | diff -u verification/verify.log -
python3 verification/audit.py
./lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

[Lean 4.33.1](lean/README.md) checks the integer theorem, including the construction, strategies for arbitrary announcements, and both lower bounds. The [93 theorem reports](lean/build.log) use only standard axioms. The [paper](paper/main.pdf) connects the game predicates to the source definitions and passes to real bounds and asymptotics. The Python replay is a separate stress test of finite instances, not a proof of the universal estimates.

See [CITATION.cff](CITATION.cff) and [LICENSE](LICENSE). This is an AI-assisted independent preprint, not a publication at the conference that posed the question. It has not been externally peer reviewed.
