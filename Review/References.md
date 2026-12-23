# Literature and attribution

This is a targeted comparison for Paper II. The review does not establish priority. [Sources.tsv](Sources.tsv) describes the available evidence for the alternating-kernel discussion.

## The edit and substitution results

| Earlier result | Interpretation for this draft |
|---|---|
| Bai, Fujita and Zhang, [Conjecture 1](https://arxiv.org/abs/1704.08455), and [Hughes’s disproof](https://hexagonmath.org/2612.05645v1) | Credit Hughes for the negative answer. His seven-vertex graph has a sink and directed two-cycles. Theorem 1 is about a strongly connected oriented family, the effect of an edit and enumeration. |
| zeptjan, [Paper I companion](https://github.com/zeptjan/PCP-Kernels/blob/main/SinkChoice.pdf), “An exponential change on connected graphs” | One recolouring already gives an exponential jump. The old joining sources and forced sinks permit a bounded reachability change at fixed copy size. Paper II removes the sources and sinks, preserves strong connectivity and gives an exact rectangle of gains. |
| Galeana-Sánchez, Rincón-Galeana and Strausz, [Theorem 1](https://arxiv.org/abs/1909.12791) | The cycle hypothesis already gives a walk kernel. The draft deals with simple paths, equality of walk reachability across an edit and how the resulting kernel sets compare. |
| Klamsakul et al., [Theorems 1 and 2](https://arxiv.org/abs/2202.11294), 2022 | Direct overlap. The auxiliary chain of k+1 triangles has maximal independent set count t(k+1) = F(k+4). This accounts for the triangle walk count. The supplement now proves the precise correspondence and explains how an endpoint restriction and two outside choices produce the edited path kernels. |
| Dod, [The Independent Domination Polynomial](https://arxiv.org/abs/1602.08250), and Jahari and Alikhani, [Theorem 2.3](https://arxiv.org/abs/1808.07369) | Counting independent dominating sets by size and the substitution rule for undirected lexicographic products have precedents. With complete symmetric connections between adjacent blocks and identical internal graphs, the product-of-choices count is familiar. Section 8 tests when directed reachability permits a block correspondence even without complete cross-relations. Priority for that criterion needs specialist review. |
| Jartoux, [Theorem 2](https://arxiv.org/abs/2202.04476) | Exact size counts follow from the weighted ordinary-kernel theorem on fuzzy circular interval graphs using unit weights. This is prior work on counting. No claim here that the reachability digraphs satisfy its hypotheses. Theorem 1 gives an explicit family under a colour edit. |


Galeana-Sánchez and Rojas-Monroy, [Kernels and some operations in edge-coloured digraphs](https://doi.org/10.1016/j.disc.2007.11.022), Theorems 5.1, 5.2 and 6.1, treat monochromatic paths in middle and total digraphs. Their subdivision of a single arc illustrates the difference between the two path rules on p. 1. [middle_check.py](Extension/middle_check.py) gives small comparisons.

## Alternating paths

Delgado-Escalante and Galeana-Sánchez, [Alternating domination in arc-colored digraphs](https://combinatorialpress.com/article/ars/Volume%20090/volume-90-paper-22.pdf), *Ars Combinatoria* 90 (2009), 275–288. Appendix A uses distinct vertices, compares consecutive colours on the path and recomputes reachability in the induced graph. Page 277 leaves the scope of two conditions ambiguous. We follow the abstract, Proposition 1 and the subsequent proof usage. This is a mathematical reading of the text. It does not establish author intent or imply a journal correction.

| Location in the 2009 article | Comparison under this reading |
|---|---|
| Lemma 6, p. 284 | The seven-vertex example is minimal and has a sink. The outgoing-colour restriction permits a proof of strong connectivity for a minimal failure. |
| Lemma 7, pp. 284–285 | The 18-vertex family has a single colour per source and three globally. Restoring a vertex can destroy independence. |
| Theorem 3, pp. 285–286 | The shadow is kernel-perfect and an allowed colouring fails. For the repaired universal statement we include constant assignments and exclude alternating directed cycles. |
| Theorem 4, p. 286 | Sufficiency fails for the family. The monochromatic restriction remains necessary. Appendix A proves the equivalence under the extra cycle hypothesis. |
| Corollaries 4, 5 and 7, pp. 286–287 | No odd directed cycle exists. The conditions on odd cycles hold vacuously. We draw no conclusion here about 6 or 8. |

[Bai, Fujita and Zhang](https://arxiv.org/abs/1704.08455), Remark 4, Figure 3, left, already supply a bipartite digraph without a PCP-kernel. [D6.py](D6.py) checks the transcription. The outgoing colours differ at some vertices, whereas the family of Section 9 also satisfies the common-colour requirement. The connection to the older statements is our inference.

The 2018 paper [Alternating kernels](https://doi.org/10.1016/j.dam.2017.10.013) and [Li and Cao's preprint](https://arxiv.org/abs/1807.08286) cite the older work for context. We did not establish downstream dependence on the disputed step. The final three-author 2021 article and the body of the [2025 survey](https://doi.org/10.1007/s40590-025-00711-1) remain unchecked. The survey's bibliography lists the 2009 paper as reference 18. A citation alone does not show how a result was used.
