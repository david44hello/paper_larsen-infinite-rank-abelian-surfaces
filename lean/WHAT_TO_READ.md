# What to read

This folder proves in Lean 4 the following combinatorial and algebraic steps of the paper's proofs, stated with Lean's mathematical library (Mathlib): the simultaneous splitting by a finite list (Proposition 3.1 in characteristic zero and in characteristic p, at the level of power classes and Artin–Schreier–Witt classes), the two colorings of Lemma 4.2 with the cube identity, difference degrees of polynomials and of Witt vectors (Lemma 4.1), the choice of the translation in Lemma 5.1, the independence arguments of §6.2 and §7.2, the counting of §7 including display (13), and numerical steps of Lemmas 2.1 and 2.3. Theorems A, B and C themselves are not formalized: they concern abelian varieties, their Mordell–Weil groups, Galois covers of the projective line and canonical heights, which are not in Mathlib. Every Lean theorem here is proved outright, with its hypotheses stated in full. No result of another paper is assumed, and the Lean files contain no axioms of their own.

The paper's claims are listed in [CLAIM_MAP.tsv](CLAIM_MAP.tsv): the Lean theorem for each formalized step, or what is outside the formalization. The statements are in [LarsenRank/Paper/Statements.lean](LarsenRank/Paper/Statements.lean) and the shared definitions in [LarsenRank/Defs.lean](LarsenRank/Defs.lean) (the difference degree `Deg` of §4.1) and [LarsenRank/DefsWitt.lean](LarsenRank/DefsWitt.lean) (the subgroup `(Fr − 1)W_e(U)` of §3.1). [AUDIT.md](AUDIT.md) lists the axioms Lean reports for each theorem: only `propext`, `Classical.choice` and `Quot.sound`.

## Proved

- `prop_3_1_char_zero` (Proposition 3.1, §3.2): for points a_1, …, a_m of a field L of characteristic zero and a bound n there are a finite list of pairs (u, s), with s ≥ 1 and u a sum of the a_i, and a finite set S ⊂ L, such that for every coloring of L with at most n colors and every T ∉ S some pair makes the elements T − u − s a_i nonzero and all of one color.
- `prop_3_1_char_zero_kummer` (Proposition 3.1, §§3.1–3.2): for L of characteristic zero, a_1, …, a_m ∈ L and a bound n there are a finite list of pairs (u, s) with s ≥ 1 and a finite set S ⊂ L such that, for every field U containing L and every finite family of equations y^{b_k} = ∏_i (z − a_i)^{c_{k,i}} with Σ_i c_{k,i} = 0 whose groups U^×/U^{×b_k} are finite with product of orders at most n, every T ∉ S has a pair with z = (T − u)/s, all z − a_i ≠ 0, and every right side a b_k-th power in U. The list does not depend on U.
- `prop_3_1_char_p` (Proposition 3.1, §§3.1, 4.3): for an infinite field L of characteristic p, a_1, …, a_m ∈ L, finitely many terms V^j[α/(z − a_i)^{m'}] of (7) with j < e and m' ≥ 1, and a bound n, there are a finite list of affine maps z = sT + u with s ≠ 0 and a finite set S ⊂ L such that, for every field U of characteristic p containing L whose Kummer groups U^×/U^{×b_k} (product of orders at most n) and Artin–Schreier–Witt groups W_e(U)/(Fr − 1)W_e(U) (each of order at most n) are finite, every T ∉ S has an entry giving z with all z − a_i ≠ 0, every Kummer right side ∏_i (z − a_i)^{c_{k,i}} with Σ_i c_{k,i} = 0 a b_k-th power in U, and every term V^j[α/(z − a_i)^{m'}] in (Fr − 1)W_e(U). The list depends neither on U nor on the Kummer equations.
- `lemma_4_1_scalar` (Lemma 4.1): on an additive group, a polynomial of total degree at most b in additive coordinates, with coefficients in a commutative ring, has difference degree at most b.
- `lemma_4_1_witt` (Lemma 4.1): a function to the length-e Witt vectors over a commutative ring whose coordinates are such polynomials of total degree at most b has difference degree at most b p^e.
- `lemma_4_1_comp` (Lemma 4.1, last sentence): difference degree at most d is preserved by composition with an additive homomorphism.
- `lemma_4_2_cube` (proof of Lemma 4.2): if f has difference degree at most d and takes the value b at every nonempty subset sum of more than d given vectors, then f(0) = b.
- `lemma_4_2` (Lemma 4.2): as printed, over 𝔽_p^N: for m ≥ 1, d and a bound n, for all large N, every coloring χ of m-tuples with at most n colors and all maps P_{i,w} with P_{i,w}(0) = 0, difference degree at most d and values in abelian groups of order at most n admit a linearly independent tuple (x_1, …, x_m, h) with χ(x − e_i h) = χ(x) and P_{i,x−e_i h}(h) = 0 for every i, display (8).
- `sec_4_3_identities` (§4.3): for an additive map ℓ to a field, D_T(w) = T + Σ_j a_j ℓ(w_j) and ℓ(h) ≠ 0, the element z = D_T(x)/ℓ(h) satisfies z − a_i = D_T(x − e_i h)/ℓ(h), and, when D_T(x − e_i h) ≠ 0, also 1/(z − a_i) = ℓ(h)/D_T(x − e_i h).
- `lemma_5_1_choice` (Lemma 5.1): over an infinite field k, finitely many conditions γ(y) − γ'(y) = c with γ ≠ γ' (k-algebra maps of L) are avoided by one y ∈ L.
- `sec_6_2_independent` (§6.2): in a ℚ-vector space, if for each h an additive map σ_h fixes a subspace W and every q_{h'} with h' ≠ h, and σ_h q_h − q_h ≠ 0, then the q_h are independent modulo W.
- `sec_6_2_block_sums` (§6.2): sums of a family independent modulo W over disjoint nonempty blocks, such as cosets, are independent modulo W.
- `sec_6_2_sequence` (§6.2, the sequence (2)): if each new finite family is independent modulo W_0 plus the span of the earlier families, the whole indexed family is independent.
- `eq_3_open_subgroup` (remark under (3); §7): if s generates a dense subgroup of a topological group G, an open subgroup H of finite index has a dense subgroup generated by at most [G : H]·|s| elements.
- `sec_7_character_count` (§7): for b ≥ 1 and a finite set s generating a dense subgroup of a topological group, there are at most b^{|s|} continuous homomorphisms to the discrete group ℤ/b (in particular finitely many).
- `sec_7_1_independent_set` (§7.1): a finite graph with v ≥ 1 vertices and e edges has an independent set of size at least v²/(v + 2e).
- `eq_13` (§7.1, display (13)): for every K there are c > 0 and X_0 such that for X ≥ X_0 a graph with at least X − K√X log X vertices and at most K X^{3/2} log X edges has an independent set of size at least c√X/log X.
- `sec_7_2_invariant` (§7.2): let a finite group J act additively on a ℚ-vector space, with normal subgroups J_t any two of which generate J; if v_t is fixed by J_t and Σ_t v_t = 0, then each v_t is fixed by J.
- `sec_7_3_quadratic` (§7.3): for a nonnegative real quadratic form Q, Q(Σ_{i∈s} x_i) ≤ |s| Σ_{i∈s} Q(x_i).
- `sec_7_3_choice` (§7.3): for C_3 > 0, C_4 ≥ 0, c_1 > 0 and a fixed 0 < c < 1/(4C_3), and X = ⌊exp(H/(2C_3))⌋, both C_3 log X + C_4 ≤ H and c_1√X/log X ≥ exp(cH) hold for all sufficiently large H.
- `sec_8_2_three_vectors` (§8.2): an additive function taking one value on v_1, v_2 and v_1 + v_2 takes the value zero there.
- `lemma_2_1_chi` and `lemma_2_1_theta` (proof of Lemma 2.1): χ² = 1, 2χ = 𝓛² and 𝓛² > 0 give χ = 1 and 𝓛² = 2; and a divisor Θ = Σ n_i Z_i with n_i ≥ 1, Z_i² ≥ 2, Z_i·Z_j ≥ 0 for i ≠ j and Θ² = 2 has one component, of multiplicity one.
- `lemma_2_3_step` (proof of Lemma 2.3): if every difference φ(δP) − φ(P) on a nonempty set with an action of a finite group B is a constant c(δ), then c is a homomorphism and [|B|]φ is invariant under B.

## Not formalized

Theorems A, B and C as stated; the geometric input of Lemma 2.1 (quotients of elliptic curves, isogenies to principally polarized surfaces, Riemann–Roch, adjunction and the canonical pencil) and of hyperelliptic Jacobians; Lemma 2.2 on torsion; the descent at the end of Lemma 2.3; the preparation of the cover in §3.1 (Kummer and Artin–Schreier–Witt theory, Hilbert 90, Möbius changes of coordinate) and the passage from classes to the splitting of fibres; the product of conjugate covers in Lemma 5.1 and Hilbert irreducibility in Lemma 5.2; §6.1, §6.3 and §6.4 (fields of definition, perfection, Frobenius and Verschiebung on abelian varieties, semisimplicity); thin sets and Cohen's bound in §7.1; the height comparison in §7.3; the remark after Theorem C; and Corollary 8.1. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) names, for each, what is outside the formalization.

## Where Lean takes another route

- Lemma 4.2 is proved from Mathlib's multidimensional Hales–Jewett theorem and the cube identity. The printed proof uses the Ramsey theorem of Graham, Leeb and Rothschild for subspaces of finite vector spaces; the Lean proof does not use it.
- The independent set of §7.1 comes from Turán's theorem applied to the complement graph, not from the random ordering of the printed proof; the bound v²/(v + 2e) is the same.
- Lemma 4.1 for Witt vectors gives the explicit bound b p^e. Its proof lifts the coefficients to independent variables in a polynomial ring over the integers, bounds the degrees of the ghost components, recovers the Witt coordinates from them, and reduces again.
- Proposition 3.1 is stated at the level of power classes and Artin–Schreier–Witt classes in the field U, which is the criterion at the end of §3.1; the step from these classes to the splitting of the fibres of the cover is not formalized. In characteristic p the subgroup (Fr − 1)W_e(U) is defined as the truncated image of Mathlib's Witt vector Frobenius minus the identity; in characteristic p this Frobenius raises coordinates to the p-th power.
- The steps of §6.2 and §7.2 are stated for vector spaces over ℚ with additive maps and group actions, which is the form the printed arguments use after tensoring with ℚ.

## Comparing the statements

The folder [comparator](../comparator) holds `Challenge.lean`, which states the 24 theorems of `LarsenRank/Paper/Statements.lean` with their proofs left open, and `comparator.json`, which lists them and permits only the axioms `propext`, `Classical.choice` and `Quot.sound`. `lake comparator` checks that each listed theorem is proved in the library with exactly the challenge's statement and only those axioms. [comparator/README.md](../comparator/README.md) gives the commands.

## How this release was checked

All checks below ran on the same Lean files, with Lean 4.35.0 and Mathlib for Lean 4.35.0.

- `bash scripts/check.sh` from an empty build: exit 0, with the three lines given in [README.md](README.md).
- `#print axioms` for each of the 24 theorems: only `propext`, `Classical.choice` and `Quot.sound` (one of them uses only `propext`), as in [AUDIT.md](AUDIT.md); [PrintAxioms.lean](PrintAxioms.lean) repeats seven of them.
- The Lean kernel replayed the 16 modules containing declarations. The root module contains imports only.
- The export of the whole library (26,192 declaration records including dependencies) was checked by seven checker runs: `leanchecker`, `leanchecker-paranoid`, `lean4lean`, `con-leche` and `con-ron`, the NanoDa bundled with the comparator, and NanoDa 0.4.32. All seven passed. `lean4lean` and NanoDa count quotient and inductive declarations differently, so their record counts differ. One compiler-generated auxiliary, `LarsenRank.Deg._unsafe_rec`, is excluded from both the safe export and module replay.
- `lake comparator` on the 24 theorems: four runs, standard and `--paranoid`, once with the NanoDa bundled with the comparator and once with NanoDa 0.4.32. All four ended with `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
