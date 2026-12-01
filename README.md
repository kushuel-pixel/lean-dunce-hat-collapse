# Lean-checked collapse of the dunce hat × an interval

A small, reproducible Lean 4 example of turning a finite collapse certificate into a statement about a topological space. For a staircase triangulation of the product, Lean checks all **131 elementary collapses** from 263 nonempty faces (51 tetrahedra) to vertex 12. It then identifies the realization with the dunce hat times the real closed unit interval and proves that the product continuously contracts to the corresponding point, fixing it throughout.

This is a formalization of a known example, not a proof of Zeeman's conjecture in general. The product identification is piecewise linear on the exhibited cells; the resulting contraction is stated as a continuous homotopy.

## Check the proofs

Install [Elan](https://github.com/leanprover/elan) and run these commands at the repository root. The toolchain is Lean 4.35.0, and the Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean DunceHatCollapse.lean
```

The last command reports the axioms of the three key results. Expect only subsets of `propext`, `Classical.choice`, and `Quot.sound`. The Lean checks do not require Node.js.

## Read or adapt the example

- [DunceProductChunk.lean](DunceProductChunk.lean): triangulation data and the checked 131-step trace (`CollapseReplay.dunce_product_trace`).
- [DunceProductContraction.lean](DunceProductContraction.lean): final theorem on the actual product (`DunceProductContraction.product_contracts_to_vertex12`).
- [SimplexCollapse.lean](SimplexCollapse.lean) and [CollapseSequence.lean](CollapseSequence.lean): reusable deformation for one free face and the theorem composing a legal finite trace (`CollapseSequence.finite_trace`).
- [TrianglePrismReuse.lean](TrianglePrismReuse.lean): a 15-step trace on a small numbered simplicial realization, using the same checker and deformation theorem. This example does not separately formalize its identification with a product.

To generate a candidate trace for the small example, run `node examples/search_collapse.cjs examples/triangle_facets.json`. The search is greedy, and its output is not a proof until checked. Failure of the search does not prove noncollapsibility.

[日本語の案内](README.ja.md)

## References

- E. C. Zeeman, [*On the dunce hat*](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/dunce001.pdf), *Topology* 2 (1963), 341–358.
- R. Grunert, W. Kühnel, and G. Rote, [*PL Morse theory in low dimensions*](https://arxiv.org/html/1912.05054v1#S10), §10, for the eight-vertex input triangulation.

Prepared by Hiromu Yasuno with AI assistance in developing the formalization, implementing the checks, and preparing the documentation.

## Related Lean work

[Tau Ceti's dunce-hat formalization](https://github.com/TauCetiProject/TauCeti/blob/f6a70c1b68fb4b512b07b51ae3725c4785d8a768/TauCeti/AlgebraicTopology/SimplicialComplex/DunceHat.lean) also checks a 131-step collapse of a staircase cylinder. It uses a bit-mask certificate and a general cylinder realization theorem. This repository is a standalone worked example using explicit vertex lists, a trace-to-homotopy proof, and a small triangle-prism reuse example.

## License

Copyright © 2026 Hiromu Yasuno. The original material in this repository is licensed under the [Apache License 2.0](LICENSE). Dependencies retain their own licenses.
