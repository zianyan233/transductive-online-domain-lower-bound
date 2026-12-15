# Exact finite verification

From the repository root, run:

```sh
python3 verification/check.py
```

The independent verifier makes no floating-point calculations and has no
third-party dependencies. It tests every causal Boolean predictor table on
domains of size 0 through 4 and every target labeling, including the inverse
decoder and all exact binomial layers. It separately computes the
Littlestone depth and minimax cost over every enumeration for all nonempty
Boolean classes on domains of size 0 through 3. Compare the output with
[verify.log](verify.log). These finite checks supplement the proof.
