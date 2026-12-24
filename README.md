# Normalized bounded ratios of Lorentzian matrices have no universal bound

Is there one constant that bounds every normalized reduced bounded ratio of Lorentzian matrices? Huang, Huh, Soskin and Wang write
that they do not know ([arXiv 2510.25030v3](https://arxiv.org/abs/2510.25030v3), footnote 3). The answer is no: there are explicit
ratios and explicit matrices whose values grow without limit.

**Proof:** [PROOF.md](PROOF.md). **Lean 4:** [Main.lean](lean/LorentzianRatios/Main.lean), and the statement with Mathlib notions
only in [Statement.lean](lean/LorentzianRatios/Statement.lean).

**Status (2026-12-25).** The theorem is formalized in Lean 4 without `sorry` and uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. The proof was also accepted by `nanoda`, a type checker written independently of Lean (37368
declarations, including the parts of Mathlib it uses). No human expert has reviewed it. A search of arXiv, Zenodo and GitHub on 2026-12-25 found no earlier
answer to the question.

## The result

Take symmetric n × n matrices with positive entries, unit diagonal and at most one positive eigenvalue. A normalized reduced
bounded ratio is a vector of real exponents α_ij (i < j) with sum −1 for which ∏ p_ij^α_ij is bounded on these matrices. For
every C there are n and such a vector α for which the product is larger than C at one of the matrices.

```lean
theorem no_universal_constant :
    ¬ ∃ C : ℝ, ∀ (n : ℕ) (α : StrictUpperIndex n → ℝ),
      IsNormalizedReducedRatio α → optimalReducedConst (posLorentzianSet n) α ≤ C
```

| Statement | PROOF.md | Lean 4 |
| --- | --- | --- |
| No universal constant | Theorem | `no_universal_constant` |
| The same with Mathlib notions only | Theorem | `exists_unbounded` |
| log ∏ p_ij^α_ij ≥ (2/5)(½ log(1+k) − log 2 − 1), if this is ≥ 0, for k = 2^j, n = K + 2^(Kk²), K = 2^(4k+1) | Theorem | `explicit_lower_bound` |
| Bonami's inequality for the noise operator on the cube | Section 3 | `bonami` |
| Small sets | Section 3 | `small_set` (weaker form, enough for the proof) |
| The weights are nonpositive on every cut | Section 3 | `W_cut_nonpos` |
| Value on the logarithm of the matrix | Section 4 | `value_lower` |

The rank of the matrix and the remarks at the end of PROOF.md are not formalized.

The constant 2 (Conjecture 1.10 of the paper) was already known to fail, by the counterexamples of
[Zhou](https://doi.org/10.5281/zenodo.22030975) and [Baldi and Kummer](https://arxiv.org/abs/2609.03934) for n = 7. The question here
is about an arbitrary constant.

## What comes from others

- The question, the definitions and Theorem B (bounded ratios are the dual of the cut cone) are due to Daoji Huang, June Huh, Daniel
  Soskin and Botong Wang, *Bounded ratios for Lorentzian matrices*, arXiv 2510.25030.
- The Lean definitions and the Lean proof of Theorem B are from
  [google-deepmind/formal-papers-2025](https://github.com/google-deepmind/formal-papers-2025), commit `2b76ada`, Apache License 2.0. The
  five files in [lean/Papers](lean/Papers/arxiv_2510_25030) are copies. Two of them were shortened so that they need only Mathlib;
  nothing in the remaining definitions and proofs was changed. The notes at the top of each file say what was removed.
- Bonami's inequality is classical.

## Checking the proof

```
cd lean
lake exe cache get
lake build
```

This needs [elan](https://github.com/leanprover/elan); the versions are Lean 4.35.0 and Mathlib v4.35.0. To see the axioms, add
`#print axioms LorentzianRatios.no_universal_constant` to a file that imports `LorentzianRatios`.

The mathematics and the code were developed with AI assistance. The repository is licensed under the
[Apache License 2.0](LICENSE).
