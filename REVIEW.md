# Adversarial review

## Source and prior art

- The locked question is the final sentence of §3 item 2, NeurIPS 2025.
  Appendix A.3 defines a deterministic predictor given the entire sequence
  and only the strict label prefix. The enumeration used in the proof is
  a legal sequence; the horizon need not be less than the domain size.
- **Prior-art challenge confirmed.** Ben-David, Kushilevitz and Mansour,
  *Online Learning versus Offline Learning* (1997), Theorem 5 and its
  two proofs, already give the domain-size obstruction via the stronger
  self-directed model and contain both the binomial count and
  mistake-location coding. The proof here is a direct application to
  the new formulation and a formal verification, not a priority claim
  for the underlying bound or method.
- No change to the printed statement, typo, or encoding-size assumption
  is used. Domain size is the actual number of distinct instances, not
  the bit length of their names.

## Attempts to break the proof

| Objection | Disposition |
|---|---|
| The input order could depend on the unknown target and carry label information. | The proof uses the same enumeration for every target. There is no label information in its choice. |
| Knowing only the error positions cannot recover predictions with internal state. | Determinism and identical public inputs synchronize the learner inductively; the decoder regenerates all predictions and all transitions. |
| A non-mistake may admit several labels. | It admits only the predicted label. For a mistake there is exactly one alternative because labels are binary. No multiclass conclusion is claimed. |
| Two hypotheses can share all observed labels. | The sequence enumerates the whole domain. Distinct functions must disagree somewhere. |
| Tree nodes might repeat, or different branches might use different instances. | Distinct leaves disagree at their first separating node, regardless of repetitions elsewhere. No common coordinate order is assumed in the tree. |
| Randomized strategies cannot be decoded without knowing the random seed. | The deterministic proof never assumes such a strategy. The optional expected-bound argument counts conditionally on each tape, then averages against an independently uniform target. |
| Mistakes and shattering depth can be zero. | The binomial statement includes zero. The logarithmic consequence is stated for positive depth, so $N$ and $m$ are positive. |
| A non-integer or hidden constant could invalidate the asymptotic contradiction. | Increase any positive multiplicative constants/exponents to integer upper bounds. The analytic proof works for every sufficiently large $d$, and the Lean proof rules out the family on an unbounded square subsequence. |
| A numerical search does not establish the quantified theorem. | The finite replay is diagnostic only. The paper has a general proof, and Lean checks the deterministic counting theorem and family obstruction. |

## Independent routes

1. Direct injection into the binary mistake records of one fixed permutation.
2. VC shattering forces one mistake per listed point, then Sauer's lemma
   supplies the binomial upper bound on the number of hypotheses.
3. The pre-existing self-directed-model inequality implies the same
   qualitative negative answer. The explicit finite refinement follows
   from the binomial sum by the generating-function bound in the paper.
4. The verifier checks an inverse in the full Boolean cube and separately
   recomputes Littlestone depth and optimal fixed-order prediction costs
   for every nonempty class through domain size 3.

**Scope:** The polynomial-domain question has a negative answer; exact
optimal tradeoffs for intermediate or larger domain sizes, and the other
items in §3, are not settled here. The sharper real-valued estimate and
optional randomized extension are proved in prose, not asserted as Lean
results. This review is an internal adversarial audit, not external review.
