# Lean proofs: the simultaneous splitting and independence steps toward Larsen's infinite-rank conjecture for abelian surfaces

This folder proves in Lean 4 the following combinatorial and algebraic steps of the paper's proofs, stated with Lean's mathematical library (Mathlib): the simultaneous splitting by a finite list in characteristic zero and in characteristic p (at the level of power classes and Artin–Schreier–Witt classes), the two colorings and the cube identity behind it, difference degrees of polynomials and Witt vectors, and the independence and counting arguments that produce free Galois orbits and the exponential lower bound. Every theorem is proved outright, with its hypotheses stated in full. Theorems A, B and C themselves are not formalized.

What is proved, and what is outside the formalization: [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It fetches the compiled Mathlib library, builds every proof, checks the hashes of the frozen statement files, and compares the axioms that Lean reports for each theorem with [AUDIT.md](AUDIT.md). It ends with these lines:

       Audited 24 distinct declarations across 24 mapped rows (12 unmapped).
       PASS Published AUDIT.md matches the permitted axiom reports.
       PASS Build, source scan and mapped declaration audit.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
