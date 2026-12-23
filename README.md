# In-Place Merkle Traversal and the Cost of Retaining a Path

> **Research status**
>
> We obtained these results with the assistance of AI. We will revise the manuscript to present the arguments more rigorously and make them easier to read.

[Read the paper (PDF)](paper.pdf) · [Inspect the Lean proofs](Merkle.lean) · [Reproduce the checks](REPRODUCIBILITY.md) · [View the LaTeX source](paper.tex)

**Prior work.** Shany Ben-David's [EUROCRYPT 2024 paper](https://link.springer.com/chapter/10.1007/978-3-031-58734-4_12) already describes a closely related method for updating successive paths. See [Section 7.1, pages 41–42 of the full version](https://eprint.iacr.org/2024/599.pdf#page=41), especially `ComputeNextAuthPath`. Both methods keep the shared upper path and rebuild the lower part. The earlier paper gives asymptotic bounds using a rewindable input stream. This draft asks for exact counts of leaf evaluations, merges and stored nodes under explicit rules for temporary space and output. We identified this reference after preparing the PDF and will incorporate it in the next revision. We make no claim of priority.

## The question

Can a device generate successive Merkle authentication paths using only the space occupied by the current path? [Schoenmakers raised this question at FC 2016](https://fc16.ifca.ai/preproceedings/18_Schoenmakers.pdf#page=18). It matters for stateful hash-based signatures such as XMSS and LMS.

**Yes, under the forward evaluation model in the paper.** The cost is uneven. For a perfect binary tree of height $H$, the transition from leaf $n-1$ to leaf $n$ needs exactly $2^{\nu_2(n)}$ leaf evaluations and one fewer internal merge at optimum. Here $\nu_2(n)$ counts the trailing zeros in the binary representation of $n$. At the midpoint, a single update requires evaluating half the leaves.

## Why one extra cell matters

Consider a tree of height 20. Each cell holds one node value. The current authentication path must be readable between updates.

| Storage rule | Cells retained between updates | Peak cells | Optimal worst-case leaf evaluations per update |
|---|---:|---:|---:|
| Only the current path | 20 | 20 | 524,288 |
| Path and 15 additional cells | 35 | 35 | 23 |
| Same retained state plus one temporary cell | 35 | 36 | 16 |

With 35 cells in total, a budget of 22 leaf evaluations is impossible even when merges are free. A budget of 23 is attainable. If the device may emit a path and discard it, 32 retained cells suffice at a budget of 16 leaf evaluations. The last figure concerns storage **between** calls. The construction uses at most 36 cells during a call.

The formal statements for this example are `Paths.ArrayCode.fast20`, `hard20`, `unlimited20`, `retain20` and `write20` in [Merkle.lean](Merkle.lean).

## What the results cover

The model allows indexed leaf generation and ordered merges of child nodes. Setup is charged separately. The current leaf is not supplied for free, and previously emitted output cannot be read back. The count excludes public control words and the internal workspace of the primitives. The results concern correct path generation and resource use. They make no claim about the security of a particular hash function or signature scheme.

The [reproduction guide](REPRODUCIBILITY.md) maps the results to Lean declarations and explains the independent C and Python tests. With Lean 4.37.0, Python 3.10 or newer and a suitable C11 compiler installed, run the following from this directory.

```sh
python verify.py --all-kernels
```

The recorded run includes a fresh Lean kernel replay and six checks of the dependency closure of 103 selected declarations. See the [checker results](checks.txt), [axiom reports](axioms.txt) and [replay log](kernel-replay.txt).

## Disclosure and review

This is a preliminary research draft. AI contributed substantially to the literature search, mathematical arguments, Lean formalization, tests and writing. The manuscript contains a more detailed disclosure. The work has not undergone independent peer review. Formal verification checks the stated model and theorems. Questions about originality, the modeling assumptions and applicability to specific implementations remain open to review.
