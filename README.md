# Position Fairness and the Instability of Nash-Optimal Allocations

**Yuanhongde Wang** · [ORCID](https://orcid.org/0009-0002-0915-1481) · [Paper](paper/main.pdf) · [TeX source](paper/main.tex)

[Mahara, Mizutani, Oki and Yokoyama, AAAI 2026, §7](https://ojs.aaai.org/index.php/AAAI/article/download/38763/42725#page=7) ask two questions about the allocation of indivisible goods. They have opposite answers.

**For every pair of maximum Nash welfare allocations, is each agent's utility gap bounded by the value of one good? No.** Three agents and five goods suffice. More strongly, for every positive integer t there are two optima on 2t+3 goods for which the same agent needs exactly t+1 deletions from the better bundle. Every agent assigns strictly positive rational value to every good.

**Can one mechanism guarantee position envy-freeness up to one good (PEF1), while returning an EF1 and Pareto optimal allocation? Yes.** The rule works for every finite positive number of agents and every nonnegative additive profile, including tied reports, zero rows and empty bundles. It is deterministic and invariant under independent positive rescaling.

## Why the answers differ

In the small example the two Nash-optimal utility triples are (2, 4, 6) and (6, 4, 2). The first agent gains four, although even their most valuable good is worth only two. The negative result compares arbitrary optima.

The positive result selects one allocation for each multiset of normalized reports. Changing the input order can move an agent only between positions with the same normalized utility in this canonical profile. Ordinary EF1 within the chosen allocation then gives PEF1 across orders. A positive offset in the product handles profiles on which the ordinary Nash product vanishes everywhere.

The claim is existence, not polynomial running time. Pareto comparisons are with other complete integral allocations. The first construction has both strictly positive singleton values and positive optimal product, as in the [authors' presentation, slides 11–12](https://speakerdeck.com/tomonatu8/position-fair-mechanisms-allocating-indivisible-goods-aaai-2026).

## Verification

Use Lean 4.33.1 with matching Mathlib and Python 3.10+ with the standard library. After installing the pinned toolchain, run:

```sh
(cd lean && lake exe cache get)
bash verification/replay.sh
sha256sum -c SHA256SUMS
```

- [Five-good example](lean/Counterexample.lean) · [Integer and perturbation bounds](lean/Bound.lean) · [Unbounded family](lean/Family.lean)
- [Additive model and shifted product](lean/Allocation.lean) · [Canonical mechanism](lean/Selector.lean) · [Axiom probes](lean/Checks.lean)
- [Exact integer checks](verification/nash.py) · [Rational mechanism](verification/selector.py) · [Source crosswalk and adversarial review](verification/REVIEW.md)

The executable tests supplement the general Lean proofs. To rebuild the paper, compile `paper/main.tex` with a Unicode math capable TeX engine such as XeLaTeX.

This is an independent preprint, not a peer-reviewed publication. AI tools assisted with the arguments, formalization, verification and exposition.
