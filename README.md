# One arc recolouring and exponentially many PCP-kernels

**zeptjan · Paper II · Revision 6 · Research draft for review**

[Read the paper](Paper/Paper2.pdf) · [Supplement](Paper/Extensions.pdf) · [Proof and build guide](VERIFY.md) · [Literature notes](Review/References.md)

What can change when just one arc changes colour? In a 77-vertex example, the change creates **395,508,969 kernels**. Only 15 ordered pairs gain reachability. The graph stays strongly connected and every directed cycle stays properly coloured. Theorem 1 proves the general construction and counts the kernels by size.

A properly coloured path is directed, repeats no vertex and changes colour at each turn. A kernel for these paths selects vertices so that no selected vertex reaches a different selected vertex and every unselected vertex reaches a selected one.

## Reading guide

| Question | Where to look |
|---|---|
| Which paths appear after the edit? | Main paper, pp. 2–4 |
| Why does the count grow exponentially? | pp. 5–6, then supplement pp. 1–2 and 6 |
| What do sink replacement and cloning preserve? | pp. 7–9 |
| When can a whole block act as one vertex? | Theorem 7, p. 10 |
| Can deletion identify arcs that full reachability cannot detect? | Theorem 8, pp. 11–12 |
| Where does restoring a vertex break a kernel? | Appendix A, pp. 14–15 |
| When do eight kernels survive? | Theorem 10, p. 16 |
| How do the four-colour triangles relate to known counting results? | Supplement, pp. 5 and 7 |

## What revision 6 adds

Section 9 applies the block theorem to 512 labelled digraphs. All have the same full reachability relation. Restrict that relation to any set meeting all three blocks and there is still no kernel. Delete the other vertices first and compute the paths again on a proper subset, and a kernel always exists.

Nine specified single-deletion counts recover all nine optional arcs. The count is seven when the preceding vertex has its optional chord and five otherwise. Appendix A discusses the consequences for alternating kernels under the stated local reading of a 2009 paper and proves finite repairs. Appendix B gives the sharp bound for arbitrary deletions and characterises equality.

## Reproduce

With Lean 4.26.0, Lake and Python 3.10 or later, run this inside the directory containing this README.

```sh
python3 -B check.py
```

On Windows use `py -3 -B check.py`. The six Lake projects use Lean's standard library. The [verification guide](VERIFY.md) includes the separate C++ check and the precise trust assumptions. The finite classification in Appendix B uses Lean's compiled decision procedure. The main recolouring, minimality, reconstruction and repair proofs do not depend on that computation.

## Credit and scope

[Paper I](https://github.com/zeptjan/PCP-Kernels) contains Stages 1–5. This directory covers Stages 6–8 and the application to alternating kernels. It is self-contained. See [contributions](CONTRIBUTORS.md) for AI assistance. Human peer review and priority remain open.

Copyright © 2026 zeptjan. The original Lean, Python and C++ code is covered by the [MIT licence](LICENSE-MIT). The original paper, supplement, figures and LaTeX sources are covered by [CC BY 4.0](LICENSE-CC-BY-4.0). Credit zeptjan, link to the licence and indicate changes. Third-party material retains its own terms.
