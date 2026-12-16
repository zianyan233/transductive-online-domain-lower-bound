# Question, scope and prior work

**Problem source.** Zachary Chase, Steve Hanneke, Shay Moran and Jonathan Shafer, [*Optimal Mistake Bounds for Transductive Online Learning*](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=10), Advances in Neural Information Processing Systems 38 (2025), §3, item 2, p. 10. [Preprint](https://arxiv.org/abs/2512.12567).

> Is there a tradeoff between the cardinality of the domain X and the upper bound on the number of mistakes?

They also ask whether the square-root mistake bound can be achieved using a polynomial number of points. The answer is no. The matching construction here shows that a domain exponential in the square root of the dimension, rather than exponential in the dimension, suffices.

## What is minimized?

Choose one binary class on a domain of size $N$ with Littlestone dimension exactly $d$. For each finite length, a deterministic learner may use the entire announced sequence and all labels revealed so far. Take the optimum worst-case error count against realizable labels and the supremum over lengths. Finally minimize this uniform cap over choices of the class. One fixed design has to work for **all** lengths and announcements.

- [Appendices A.3–A.4, pp. 14–15](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=14): announcements may contain repeated instances. Realizability is required along the entire play, not only at individual steps.
- [Definition A.6, p. 16](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=16): $d$ query levels, with the root at level zero. Incomparable tree nodes can be labeled by the same instance. The construction never identifies two nodes on the same path.
- [§3, p. 10](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=10): the result addresses item 2 up to universal factors, not the efficient-learning problem in item 1 or the exact-asymptotic problem in item 3.

## Which parts are new?

1. Shai Ben-David, Eyal Kushilevitz and Yishay Mansour, [*Online Learning versus Offline Learning*](https://link.springer.com/content/pdf/10.1023/A:1007465907571.pdf#page=14), Machine Learning 29 (1997), §4.3, Theorem 5 and its proofs, p. 58, [DOI](https://doi.org/10.1023/A:1007465907571). Their coding argument works even for self-directed queries. The fixed-order injection and a binomial estimate imply the domain-dependent lower bound. The polynomial obstruction in the [earlier project snapshot](https://github.com/zianyan233/transductive-online-domain-lower-bound/tree/6dab2716948b060e63e3b1a6da4ccd447e48b6f0) is therefore not claimed as new. The present proof uses the injection rather than the displayed logarithmic simplification at small domain sizes.
2. Chase et al., [Appendix B, Theorem B.1](https://proceedings.neurips.cc/paper_files/paper/2025/file/df59090e951681e0f98d40f131c4b628-Paper-Conference.pdf#page=16), prove the square-root lower bound. Our integer proof uses layered balanced splits. Their Theorem D.1 supplies a square-root upper bound on a much larger domain. We build on their sparse off-path labeling idea.
3. The added upper bound combines layer-specific hashing, a bound on fresh **nodes**, and two different list tests, one for an early alarm and one for a full prefix. It treats every integer pair $1\le d\le N$ and matches the two lower bounds up to constants.

A search of arXiv, published papers and public GitHub repositories and code used the source title, author names and domain-size terminology. It identified the prior lower-bound arguments and the earlier project snapshot. No matching upper construction was identified in that search. This is not a guarantee of priority.
