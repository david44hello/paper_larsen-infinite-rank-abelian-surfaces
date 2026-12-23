# Larsen's Infinite-Rank Conjecture Holds for Abelian Surfaces in Every Characteristic

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v2  
**Permanent record:** https://mathpreprints.org/AWFPK.MRPTY  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25561999  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25319099  
**Hexagon:** https://hexagonmath.org/2612.03349  

## Summary

Over any field `F` that is not algebraic over a finite field and whose absolute Galois group is topologically finitely generated, we prove that every elliptic curve and every abelian surface over `F` has infinite Mordell–Weil rank, establishing Larsen's infinite-rank conjecture in dimension two and its positive-characteristic analogue in dimensions one and two. More generally, the result holds for every abelian variety geometrically admitting a nonconstant map from a smooth projective curve with an abelian Galois cover of `ℙ¹` (allowing wild ramification). We construct infinitely many independent copies of the regular representation for every finite Galois extension `E/F` using points of bounded degree over a finitely generated field of definition, and over number fields establish a uniform exponential lower bound in the canonical height cutoff.

## Repository Contents

- `paper/larsen_infinite_rank_abelian_surfaces_v2.pdf` — Frozen `v2` manuscript PDF (15 pages).
- `paper/larsen_infinite_rank_abelian_surfaces_v2.tex` — Standalone public LaTeX source for `v2`.
- `lean/`, `comparator/` — Pure-Mathlib Lean 4 companion and `lake comparator` challenge harness (pinned at tag [`v2`](https://github.com/david44hello/paper_larsen-infinite-rank-abelian-surfaces/tree/v2/lean), Apache License 2.0).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_larsen-infinite-rank-abelian-surfaces/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). All 24 checked statements (24 pure-Mathlib combinatorial and algebraic steps backing the proofs: open-subgroup counting after display 3, Riemann–Roch, theta-divisor, and orbit steps in Lemmas 2.1 and 2.3, class-level forms of Proposition 3.1 in characteristic zero and positive characteristic, polynomial-coordinate and Witt-vector steps in Lemma 4.1, cube-identity and two-coloring steps in Lemma 4.2, substitution identities in Section 4.3, translation choice in Lemma 5.1, linear-independence and orbit-sum steps in Section 6.2, character-count, independent-set, display 13, and quadratic-form steps in Section 7, and the three-vector wild example in Section 8.2) are proved unconditionally using only Lean's three standard axioms. Theorems A–C, Corollary 8.1, Lemmas 2.2 and 5.2, the geometric input of Lemma 2.1, Artin–Schreier–Witt cover geometry, Hilbert irreducibility, Cohen's thin-set bound, and canonical height comparisons are not formalized as stated.

## License

- Manuscript (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Copyright (C) Dave Goel 2026–now. Licensed under the Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`LICENSE-APACHE`](LICENSE-APACHE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 11:00:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
