# Reproducing Paper II

Run commands from the directory containing `check.py`. The projects are separate to keep earlier definitions and module names intact. Each has a pinned Lean toolchain. No mathlib or Python packages are required. The first use of elan may download Lean 4.26.0.

## Main checks

```sh
python3 -B check.py
python3 -B Review/D6.py
```

For Python only use `python3 -B check.py --python-only`. In PowerShell replace `python3` by `py -3`. Leave assertions enabled. The first command builds six projects, prints the dependencies of selected theorems and runs the Python tests. The second checks our transcription of the published six-vertex graph separately. The logs are [checks.txt](Evidence/checks.txt) and [D6.txt](Evidence/D6.txt). Build times and output ordering can vary.

To check the main project only, run these commands from here.

```sh
cd Lean/Stage8
lake build
lake env lean Audit.lean
```

## Reading the formalisation

| Claim | Source and entry points |
|---|---|
| Recolouring and exact distribution | [Results](Lean/Stage8/Results.lean), [Paper2Exact](Lean/Stage8/Paper2Exact.lean), [Distribution](Lean/Stage8/Distribution.lean) · `Amp.Sizes.distribution`, `Amp.Sizes.census77` |
| Sink replacement and strong examples | [Stage 6](Lean/Stage6-Lean/Audit.lean), [Stage 7](Lean/Stage7-Lean/Audit.lean) |
| Cloning | [Cloning](Lean/Cloning/Audit.lean), [Boundary](Lean/Boundary/Boundary.lean), [Stability](Lean/Stage7-Stability/Audit.lean), [Return](Lean/Stage8/Return.lean) |
| Theorem 7 | [Blocks](Lean/Stage8/Blocks.lean) · `two_block_criterion` and `complete_cross` |
| Theorem 8 | [Bridge](Lean/Stage8/Bridge.lean) · `QuotientFamily.reduction` invokes the complete cross-block case. `fullFailure` uses the resulting law and the directed triangle. `contrast` compares the two operations on the same retained set. |
| Minimality and one deletion | [Alternating](Lean/Stage8/Alternating.lean) · `Family.family512`, `Deletion.classify`, `Deletion.construct`, `Deletion.exactCount` |
| Decoding and necessity | [Recovery](Lean/Stage8/Recovery.lean) · `sameRelation`, `recover`, `reconstruction`, `necessary`, `sevens` |
| Appendix A | [Alternating](Lean/Stage8/Alternating.lean) · `Seven.failure`, `Family.obstruction`, `Repair.restrictedSix`, `restrictedSeven`, `repairedThree`, `repairedFour` |
| Appendix B | [Spectrum](Lean/Stage8/Spectrum.lean), [Classification](Lean/Stage8/Classification.lean), [Recovery](Lean/Stage8/Recovery.lean) · `Spectrum.classification`, `Recovery.shape_inj`, `Recovery.eights` |

In Section 9 the vertices have types `Fin 3 × Fin 6`. A mask assigns one Boolean to each possible chord. `Repair.AP` uses source colours and removes the starting vertex before each recursive step. This enforces simplicity. In the seven-vertex example the outgoing colours can differ, so `Seven.Run` uses individual arc colours. The full relation in `Family.closure` is computed before any endpoint restriction.

### Trust boundary

The proofs of the main results through Appendix A use at most `propext`, `Classical.choice` and `Quot.sound`. The finite check `Spectrum.computation` uses `native_decide`. Its audit and that of `Spectrum.classification` consequently also list `Lean.ofReduceBool` and `Lean.trustCompiler`. The check enumerates 125 states for each block, verifies that the solution lists have no duplicates, tests their lengths against eight and checks both directions of the equality pattern. It does not consume any C++ or Python output.

`Spectrum.go_spec` proves the finite path search correct. `fit_iff` proves the simultaneous local conditions equivalent to the kernel predicate. `lists` connects those conditions to the compiled tables. `classification` supplies an injection from a finite index type onto exactly the kernels for **each** graph and retained set. `Recovery.eights` and `shape_inj` parametrise the equality sets without duplication. The short arithmetic totals in the text follow by counting these parameters. The full frequency table is independent computational evidence.

### Independent enumeration

With GCC and C++17, from the Paper2 directory run

```sh
g++ -std=c++17 -O3 -Wall -Wextra -Werror Review/audit.cpp -o audit
./audit
```

Use `.\audit.exe` on Windows. Keep assertions enabled. Compare with [enumeration.txt](Evidence/enumeration.txt). Vertex number 6i+t denotes position t in block i. This checker builds the arcs, searches simple paths, then branches on an uncovered vertex. A branch chooses the vertex itself or one of its possible absorbers. Excluding earlier choices in later branches prevents duplication. Once all vertices are covered no additional choice can be independent.

An optional arc with an absent endpoint has no effect. Each such switch doubles the multiplicity of the retained input. The 1,953,125 inputs therefore represent 134,217,728 labelled cases, including 512 empty and 512 full cases. The checker also compares the exact single-deletion kernel sets, and tests the predicted eight-kernel configurations after counting.

## Scope

Theorem statements determine what Lean certifies. The interpretation of published texts, prior work, the drawing argument for outerplanarity and some supplementary graph comparisons are written arguments. In particular the supplement's two-edit construction on page 4 has finite tests and abstract propagation results. The graph-specific two-edit proof is written. The published example in D6.py is an attribution check. No formal proof can determine the original authors' intent.

## Rebuilding the PDFs

Use TeX Live with Latin Modern, TikZ, microtype, booktabs, titlesec, fancyhdr and hyperref. Keep the LaTeX sources together and use pdfLaTeX.

```sh
cd Paper
pdflatex -halt-on-error Paper2.tex
pdflatex -halt-on-error Paper2.tex
pdflatex -halt-on-error Extensions.tex
pdflatex -halt-on-error Extensions.tex
```

To verify an unmodified download before rebuilding, run `sha256sum -c SHA256SUMS` from Paper2. Build products are ignored by Git. Rebuilt PDFs may carry different timestamps.
