# Locked target: domain size in transductive online learning

**Source:** Zachary Chase, Steve Hanneke, Shay Moran, and Jonathan Shafer,
*Optimal Mistake Bounds for Transductive Online Learning*, Advances in Neural
Information Processing Systems 38 (NeurIPS 2025), main conference.
DOI [10.52202/085713-5090](https://doi.org/10.52202/085713-5090).
[Proceedings entry](https://proceedings.neurips.cc/paper_files/paper/2025/hash/df59090e951681e0f98d40f131c4b628-Abstract-Conference.html) ·
[Proceedings PDF, p. 10, §3, item 2](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=10).

## Verbatim question (final sentence of item 2)

> Is it possible to get the same bound with a domain of size $\operatorname{poly}(d)$?

Here the bound is $O(\sqrt d)$ on the worst-case realizable transductive
mistake count for binary hypothesis classes of Littlestone dimension $d$.
The preceding sentences ask how the mistake bound trades off against domain
cardinality and explain that the construction in the source uses about $2^d$
domain points. We target the polynomial-domain question exactly and seek a
quantitative necessary domain size, not the other two questions in §3.

## Exclusion check

Reviewed the sprint inventory and the additional excluded names in the task.
A case-insensitive exact-topic search for “transductive,” “Chase,” and “mistake
bounds” found no match in the inventory or the other available sprint target
statements. This is not a direct-sum question or a question about computable
or smoothed learning.
