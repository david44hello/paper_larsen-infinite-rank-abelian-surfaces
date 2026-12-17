# Larsen's Infinite-Rank Conjecture Holds for Abelian Surfaces in Every Characteristic

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v201` (December 17, 2026)  
**Zenodo Concept DOI:** [10.5281/zenodo.25319099](https://doi.org/10.5281/zenodo.25319099)

This repository contains the frozen manuscript (`v201`), public LaTeX source, and Lean 4 formalization companion (`lean/` and `comparator/`) for *Larsen's Infinite-Rank Conjecture Holds for Abelian Surfaces in Every Characteristic*.

## Summary

Over any field `F` that is not algebraic over a finite field and whose absolute Galois group is topologically finitely generated, we prove that every elliptic curve and every abelian surface over `F` has infinite Mordell–Weil rank, establishing Larsen's infinite-rank conjecture in dimension two and its positive-characteristic analogue in dimensions one and two. More generally, the result holds for every abelian variety geometrically admitting a nonconstant map from a smooth projective curve with an abelian Galois cover of `ℙ¹` (allowing wild ramification). We construct infinitely many independent copies of the regular representation for every finite Galois extension `E/F` using points of bounded degree over a finitely generated field of definition, and over number fields establish a uniform exponential lower bound in the canonical height cutoff.

## Repository Contents

| Path | Description |
| --- | --- |
| `paper/larsen_infinite_rank_abelian_surfaces_v201.pdf` | Frozen `v201` manuscript PDF (15 pages) |
| `paper/larsen_infinite_rank_abelian_surfaces.tex` | Public LaTeX source for `v201` |
| `lean/` | Pure-Mathlib Lean 4 (`v4.35.0`) formalization (`LarsenRank`, `24` unconditional `PROVED` declarations across `19` `.lean` files, `0` custom axioms) |
| `comparator/` | Sandboxed `lake comparator` challenge file (`Challenge.lean`), configuration (`comparator.json`), and verification guide (`nanoda 0.4.32`) |
| `SHA256SUMS` | SHA-256 checksums for the manuscript, source, repository metadata, and frozen statement digest |

## Lean 4 Verification Scope

- **Scope (`24` unconditional `PROVED` declarations, `0` conditional `PROVED GIVEN`, `0` custom axioms; Theorems A, B, and C kept in paper):** The main combinatorial and algebraic steps of the proofs are verified in Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) and checked with `lake comparator` using `nanoda 0.4.32`, including the class-level forms of Proposition 3.1 in every characteristic (power and Artin–Schreier–Witt classes), Lemma 4.1 (for polynomial coordinates and Witt vectors), Lemma 4.2, the choice of translation in Lemma 5.1, and the independence and counting steps of Sections 6 and 7, including (13). See [`lean/README.md`](lean/README.md), [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`comparator/README.md`](comparator/README.md) for verification instructions and theorem-by-theorem mappings.

## How to Verify

From the repository root:

```bash
sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS
(cd lean && bash scripts/check.sh)
```

For the sandboxed comparator check, see [`comparator/README.md`](comparator/README.md).

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).
