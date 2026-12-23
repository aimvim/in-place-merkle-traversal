# Reproducing the Merkle traversal results

[Repository overview](README.md) · [Paper](paper.pdf) · [Proof source](Merkle.lean)

## Read the result

Let `H = k + m + 1`, `W = 2^k`, `k >= 1` and `0 <= m < W`. Traversal begins with path zero. One update produces each next path of a perfect binary tree. A leaf is obtained by an indexed call. A parent is obtained by merging two children. A node value is opaque. There is no free current leaf or readable previous output, and no encoding multiple nodes in one slot.

- With only the H path slots, the strict optimum on transition n is `2^v2(n)` leaves and one fewer internal merge.
- If the current path must remain readable, the minimum retained space at leaf budget W is `H + m`. The same minimum holds through budget `2W - 1`.
- With one transient cell, caps `L <= W` and `F <= W - 1 + m` hold together. This is optimal for all weighted costs with a nonnegative merge price and a leaf price at least as large.
- If m is at least two, requiring even peak space to fit in `H + m` cells changes the optimum worst-case leaf cost to `3W/2 - 1`. For m zero or one, it stays at W.
- At leaf budget W with write-only output, minimum retained storage is `2m + 2` if m is at least two, and `2m + 1` otherwise. Peak storage of `H + m + 1` suffices. The streamed minimum is a statement about retained cells.

Setup is excluded from the update costs. A merge can overwrite an input. Leaf generation and merging are distinct operations. Public index/control words and the internal storage of each primitive are outside the node count. See Sections 1 and 3 of the paper.

## Reproduce

Use Lean 4.37.0 with its bundled Std. The file `lean-toolchain` selects that release when using elan. No Mathlib, local modules or network are required once the toolchain is installed. Shell commands should run from the repository root.

```text
lean -DwarningAsError=true -o Merkle.olean Merkle.lean
leanchecker --fresh --verbose Merkle
```

If Lean cannot find the locally compiled module during replay, set the environment variable `LEAN_PATH` to the current directory. For PowerShell use `$env:LEAN_PATH = (Get-Location).Path`. For a POSIX shell use `export LEAN_PATH="$PWD"`. The Python driver sets this variable for its own subprocesses.

With Python 3.10 or newer and a C11 compiler, a single command builds the proof in a temporary folder and runs all the recorded mathematical and executable checks.

```text
python verify.py --all-kernels
```

The driver first checks the files listed in [SHA256SUMS](SHA256SUMS). It accepts Windows line endings in text files. The PDF must match byte for byte. Run it on the unmodified working tree. Use `python verify.py --proof-only` to compile just the source and replay from a fresh kernel. Use `python verify.py` to include the C and Python checks without running the optional export checkers. On Windows the C builds use the toolchain's `leanc` wrapper. On Unix they prefer `cc`. The C code requires C11 variable-length array support. Do not run the reference script with Python's `-O` flag.

The extended check uses `leanexport` to export the dependency closure of the 103 declarations selected at the end of the source. It confirms that all 103 names and exactly the three expected axioms occur in the export. It then runs `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche` and `con-ron` from the release distribution on that export. To isolate this stage after compilation, run `python verify_export.py Merkle.lean`. The tools use different command-line flags. The script passes the export directly, with a separate JSON configuration for Nanoda. The recorded executions returned code zero. They do not check that the mathematical model captures a particular user's hardware.

## Proof map

All names below are under `Paths`. Use the named section comments in `Merkle.lean` to navigate.

| Paper topic | Main declarations |
|---|---|
| Addresses and arbitrary values | `Node`, `sib`, `Labels`, `Machine.algebra`, `Machine.trace_independent` |
| Strict overwriting | `Machine.Strict`, `Machine.strict_rebuild`, `Machine.strict_optimum` |
| Strict costs over all rounds | `Machine.weight_val`, `Machine.strict_total`, `Machine.strict_hash_total` |
| Resident lower bounds | `resident_lower`, `Machine.cut_actual`, `Machine.exact_pair`, `Machine.exact_box` |
| Weighted price | `Machine.Weighted`, `Machine.weighted_optimum` |
| Calendar and bank | `Clock.choose_correct`, `Clock.aligned_progress`, `Carry.advance`, `Bank.simultaneous`, `Bank.all_deadlines` |
| Bounded machine | `Machine.Exec`, `Machine.Online`, `Machine.setup`, `Machine.peak_step`, `Machine.sharp` |
| Write-only output | `Flow.Run`, `Flow.backwards`, `Flow.sharp_lower`, `Machine.Streamer`, `Machine.of_streamer`, `Flow.exact_streaming` |
| Simultaneous slots | `Space.Walk`, `Space.occupancy`, `Space.barrier`, `Space.peak_lower` |
| Storage curve | `Space.Fits`, `Space.exact_retention`, `Space.tick_without_scratch`, `Space.peak_curve`, `Space.tight_time` |
| Height 20 examples | `Machine.sharp14`, `Machine.sharp15`, `Flow.stream20`, `Space.peak20`, `Space.tight20` |

Some statements use `b = k - 1`. Thus `RealTime.height b m = b + 1 + m + 1`. Natural prices are parameterized as `(a+c, c)`. The extension to real prices follows on paper from the two component inequalities for L and L+F. The aggregate totals for the scheduled resident implementation, its word-RAM bookkeeping cost and the asymptotic corollary are paper calculations. The no-spare merge bound is certified in the flat-array proof. The executable C and Python code is tested separately and is not the object of the Lean compilation.

## Statements about values and actual cells

For the main results, begin with the namespace `Paths.ArrayCode` near the end of `Merkle.lean`. All names in this table are in that namespace. The declarations above it supply the address, cost and schedule proofs.

| Claim or definition | Declaration |
|---|---|
| Commands that touch at most one destination cell | `Command`, `legal`, `execute`, `Moves` |
| Correctness for every label algebra and initial array | `Correct`, `compile`, `reflect`, `equivalence` |
| Strict lower bound and a single matching program | `pointwise_lower`, `pointwise_attained`, `total_lower`, `total_attained` |
| General emission times, no readback, and explicit boundary resets | `Round`, `wipe`, `Valid`, `translate`, `projection` |
| Resident bounds with unrestricted temporary space | `retention`, `weighted`, `merge_price`, `independent` |
| Streamed optimum with or without a workspace bound | `stream_exact`, `stream_capped` |
| Peak curve and no-spare optimum | `curve`, `free_merges`, `semantic_time` |
| Height 20 in the value model | `fast20`, `hard20`, `unlimited20`, `retain20`, `write20`, `write20_caps`, `price20` |

For example, `hard20` is the equivalence between existence of a program satisfying `Correct 20 35 T 33` and `23 ≤ T`. Here 35 is simultaneous capacity. The theorem `unlimited20` quantifies existentially over the merge cap and has exactly the same threshold. The parameter of `retain20` counts extra retained cells beyond the 20 path cells. The parameter of `write20` counts all retained cells.

The choices of commands, indices and output times precede the quantifiers for value types and leaf and merge functions. The converse proof uses an algebra in which an ill-matched merge returns its right argument. Thus a correct program need not be assumed to request correctly matched operands. The proof quantifies over finite lists of instructions and can use classical choice. The explicit formulas in the paper are used by the independent executable implementations. The Lean source does not extract the C code.

## Executable comparisons

The unmodified CSV files are included for reviewers without a compiler. `complete.csv` is the output of `traversal.c` using one accumulator. `packed.csv` comes from `packed.c` with the accumulator placed in an array slot. Each has 54 runs, totaling 3,272,798 updates. The oracle uses address labels with explicit orientation and bounds checks. All update totals exclude setup. These are counts of abstract operations, not measurements of elapsed time or byte-addressed machine storage.

`crosscheck.py` independently generates an expanded schedule, runs all four variants and compares every public test digest with a separately materialized tree. It reconstructs every root, poisons discarded streamed cells and checks C counters in the overlapping range. Its recorded output, `digest.csv`, covers 112 traversals and 39,354 paths including path zero. This harness uses a full tree only as an oracle.

The files [axioms.txt](axioms.txt), [kernel-replay.txt](kernel-replay.txt) and [checks.txt](checks.txt) record the 103 axiom reports, the replay of the complete module and the checks on the export. No compiled binaries or cached library directories are needed from the original workstation.

## Rebuild the manuscript

Use a LaTeX installation with amsmath, amssymb, booktabs, hyperref and aliascnt. Install the [Springer LNCS package](https://ctan.org/pkg/llncs) with its document class and splncs04 bibliography style. The PDF in this repository used LNCS 2.26. Run these commands from the repository root.

```text
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
bibtex paper
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The LaTeX source contains an AI-use disclosure. Authors should independently verify the originality, attribution, formalization choices and current submission policies before considering submission. No submission is made by these files.
