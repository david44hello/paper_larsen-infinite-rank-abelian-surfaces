-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import LarsenRank.Proofs.Positive
public import LarsenRank.Proofs.Witt
public import LarsenRank.DefsWitt
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.RingTheory.WittVector.Verschiebung
public import LarsenRank.Proofs.Heights
public import LarsenRank.Proofs.OpenSubgroup
public import LarsenRank.Proofs.Independence
public import LarsenRank.Proofs.Eq13
public import LarsenRank.Proofs.Small
public import LarsenRank.Proofs.Scalar
public import LarsenRank.Proofs.Invariant
public import LarsenRank.Proofs.Graph
public import LarsenRank.Proofs.Tame
public import LarsenRank.Proofs.Wild
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Data.Set.Card

/-!
# Statements

One theorem per formalized claim of the paper
*Larsen's infinite-rank conjecture for abelian surfaces in every characteristic and the Galois
action on points of bounded degree*. Each docstring names the section of the paper.

Theorems A, B and C concern abelian varieties, their Mordell–Weil groups and canonical heights,
which are not in Mathlib (the pinned version of Lean's mathematical library). What is formalized
here is the paper's combinatorial and algebraic engine: the simultaneous splitting by a finite list
(Proposition 3.1 in characteristic zero and in characteristic `p`, at the level of power classes and
Artin–Schreier–Witt classes), the two colorings of §4 (Lemma 4.2 and its cube identity), difference
degrees of polynomials and of Witt vectors (Lemma 4.1), the choice of the translation in Lemma 5.1,
the independence arguments of §6.2 and §7.2, the counting of §7, and numerical steps of §2.
`CLAIM_MAP.tsv` records what is outside the formalization.
-/

@[expose] public section

namespace LarsenRank

/-! ## §2 Geometry and torsion -/

/-- Lemma 2.1, proof, numerical step: from `χ(𝓛)² = 1`, `χ(𝓛) = 𝓛²/2` and `𝓛² > 0` it follows
that `χ(𝓛) = 1` and `𝓛² = 2`. -/
theorem lemma_2_1_chi (χ L2 : ℤ) (hsq : χ ^ 2 = 1) (hrr : 2 * χ = L2) (hpos : 0 < L2) :
    χ = 1 ∧ L2 = 2 :=
  lemma_2_1_chi_proof χ L2 hsq hrr hpos

/-- Lemma 2.1, proof, numerical step: write the effective divisor `Θ = ∑ n_i Z_i` with integral
components `Z_i` and multiplicities `n_i ≥ 1`. If every `Z_i² ≥ 2`, distinct components meet
nonnegatively and `Θ² = 2`, then `Θ` has a single component, of multiplicity one: `Θ` is reduced
and irreducible. -/
theorem lemma_2_1_theta {ι : Type} [Fintype ι] [Nonempty ι] (n : ι → ℕ) (hn : ∀ i, 1 ≤ n i)
    (I : ι → ι → ℤ) (hself : ∀ i, 2 ≤ I i i) (hcross : ∀ i j, i ≠ j → 0 ≤ I i j)
    (hθ : ∑ i, ∑ j, (n i : ℤ) * n j * I i j = 2) :
    (∀ i j : ι, i = j) ∧ ∀ i, n i = 1 :=
  lemma_2_1_theta_proof n hn I hself hcross hθ

/-- Lemma 2.3, proof, first step: if every difference `φ(δP) - φ(P)` is a constant `c(δ)`, then
`c` is a homomorphism from the deck group and `[|B|] φ` is invariant under `B`. -/
theorem lemma_2_3_step {B X A : Type} [Group B] [Fintype B] [MulAction B X] [Nonempty X]
    [AddCommGroup A] (φ : X → A) (c : B → A) (hc : ∀ (δ : B) (P : X), φ (δ • P) - φ P = c δ) :
    (∀ δ δ', c (δ * δ') = c δ + c δ') ∧ ∀ (δ : B) (P : X), Fintype.card B • φ (δ • P) = Fintype.card B • φ P :=
  lemma_2_3_step_proof φ c hc

/-! ## §3 Simultaneous splitting by a finite list (characteristic zero) -/

/-- Proposition 3.1 in characteristic zero, §3.2 (Hales–Jewett). For points `a_1, …, a_m` of a
field `L` of characteristic zero and a bound `n` on the number of colors there are a finite list of
affine data `(u, s)`, with `s ≥ 1` and `u` a sum of the `a_i`, and a finite exceptional set `S`,
such that for every coloring of `L` with at most `n` colors and every `T ∉ S`, some entry of the
list makes the nonzero elements `T - u - s a_i` all of one color. The candidate is `(T - u)/s`. -/
theorem prop_3_1_char_zero {L : Type} [Field L] [CharZero L] {m : ℕ} (hm : 1 ≤ m) (a : Fin m → L)
    (n : ℕ) :
    ∃ (Λ : Finset (L × ℕ)) (S : Finset L),
      (∀ q ∈ Λ, 0 < q.2 ∧ q.1 ∈ AddSubmonoid.closure (Set.range a)) ∧
      ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ n → ∀ (c : L → κ) (T : L), T ∉ S →
        ∃ q ∈ Λ, (∀ i, T - q.1 - q.2 * a i ≠ 0) ∧
          ∀ i j, c (T - q.1 - q.2 * a i) = c (T - q.1 - q.2 * a j) :=
  prop_3_1_char_zero_proof hm a n

/-- Proposition 3.1 in characteristic zero for the Kummer equations (6), §3.1–3.2. Let `L` have
characteristic zero and fix `a_1, …, a_m ∈ L` and a bound `n`. There are a finite list of affine
data `(u, s)` with `s ≥ 1` and a finite set `S ⊂ L` such that the following holds for every field
`U` containing `L` and every finite family of equations `y^{b_k} = ∏_i (z - a_i)^{c_{k,i}}` with
`∑_i c_{k,i} = 0` whose power-class groups `Uˣ/Uˣ^{b_k}` are finite with product of orders at most
`n`: for every `T ∈ L \ S` some entry gives `z = (T - u)/s` with all `z - a_i ≠ 0` and every right
side a `b_k`-th power in `U`. The list is independent of `U`. -/
theorem prop_3_1_char_zero_kummer {L : Type} [Field L] [CharZero L] {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → L) (n : ℕ) :
    ∃ (Λ : Finset (L × ℕ)) (S : Finset L), (∀ q ∈ Λ, 0 < q.2) ∧
      ∀ (U : Type) [Field U] [Algebra L U] (K : Type) [Fintype K] (b : K → ℕ)
        (c : K → Fin m → ℤ), (∀ k, 0 < b k) → (∀ k, ∑ i, c k i = 0) →
        (∀ k, Finite (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range)) →
        ∏ k, Nat.card (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range) ≤ n →
        ∀ T : L, T ∉ S → ∃ q ∈ Λ, (∀ i, (T - q.1) / q.2 - a i ≠ 0) ∧
          ∀ k, ∃ y : U, y ^ b k = algebraMap L U (∏ i, ((T - q.1) / q.2 - a i) ^ c k i) :=
  prop_3_1_char_zero_kummer_proof hm a n

/-! ## §4 Positive characteristic -/

/-- Lemma 4.1, scalar case: a function on an additive group whose value is a polynomial of total
degree at most `b` in additive coordinates has difference degree at most `b`. -/
theorem lemma_4_1_scalar {V U σ : Type} [AddCommGroup V] [CommRing U] (ℓ : V →+ (σ → U))
    (Q : MvPolynomial σ U) (b : ℕ) (hQ : Q.totalDegree ≤ b) :
    Deg b (fun h => MvPolynomial.eval (ℓ h) Q) :=
  lemma_4_1_scalar_proof ℓ Q b hQ

/-- Lemma 4.1, last sentence: the difference degree bound holds after composition with an additive
homomorphism (for instance an additive quotient). -/
theorem lemma_4_1_comp {V C C' : Type} [AddCommMonoid V] [AddCommGroup C] [AddCommGroup C']
    (g : C →+ C') (f : V → C) (d : ℕ) (hf : Deg d f) : Deg d (fun h => g (f h)) :=
  lemma_4_1_comp_proof g f d hf

/-- Lemma 4.1 (Witt vectors): a function to length-`e` Witt vectors over `U` whose coordinates are
polynomials of total degree at most `b` in additive coordinates has difference degree at most
`b p^e`, a bound in terms of `p`, `e` and `b` alone. -/
theorem lemma_4_1_witt {V U σ : Type} [AddCommGroup V] [CommRing U] (p : ℕ) [Fact p.Prime]
    (e b : ℕ) (ℓ : V →+ (σ → U)) (Q : Fin e → MvPolynomial σ U)
    (hQ : ∀ i, (Q i).totalDegree ≤ b) :
    Deg (b * p ^ e) (fun h => TruncatedWittVector.mk p (fun i => MvPolynomial.eval (ℓ h) (Q i))) :=
  lemma_4_1_witt_proof p e b ℓ Q hQ

/-- Lemma 4.2, proof, the cube identity: if `f` has difference degree at most `d` and takes the
value `b` at every nonempty subset sum of `d + 1` or more vectors, then `f 0 = b`. No division in
the target is used. -/
theorem lemma_4_2_cube {V C ι : Type} [AddCommMonoid V] [AddCommGroup C] (v : ι → V) (d : ℕ)
    (f : V → C) (hd : Deg d f) (s : Finset ι) (hs : d < s.card) (b : C)
    (hc : ∀ t ⊆ s, t.Nonempty → f (∑ a ∈ t, v a) = b) : f 0 = b :=
  lemma_4_2_cube_proof v d f hd s hs b hc

/-- Lemma 4.2 (the two colorings). Let `m ≥ 1`, `d ≥ 0` and a bound `n` be fixed, and write
`V₀ = 𝔽_p^N`. For all sufficiently large `N` the following holds. Let tuples `w ∈ V₀^m` carry a
coloring `χ` with at most `n` colors, and for each `i` and `w` let `P_{i,w} : V₀ → C_i` have
`P_{i,w}(0) = 0` and difference degree at most `d`, with `C_i` finite abelian of order at most
`n`. Then there is a linearly independent tuple `(x_1, …, x_m, h)` with
`χ(x - e_i h) = χ(x)` and `P_{i, x - e_i h}(h) = 0` for all `i`, display (8). -/
theorem lemma_4_2 (p : ℕ) [Fact p.Prime] (m d n : ℕ) (hm : 1 ≤ m) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ n →
      ∀ (χ : (Fin m → Fin N → ZMod p) → κ) (C : Fin m → Type) [∀ i, AddCommGroup (C i)]
        [∀ i, Fintype (C i)], (∀ i, Fintype.card (C i) ≤ n) →
      ∀ P : (i : Fin m) → (Fin m → Fin N → ZMod p) → (Fin N → ZMod p) → C i,
        (∀ i w, P i w 0 = 0) → (∀ i w, Deg d (P i w)) →
        ∃ (x : Fin m → Fin N → ZMod p) (h : Fin N → ZMod p),
          LinearIndependent (ZMod p) (Fin.snoc (α := fun _ => Fin N → ZMod p) x h) ∧
          ∀ i, χ (x - Pi.single i h) = χ x ∧ P i (x - Pi.single i h) h = 0 :=
  lemma_4_2_proof p m d n hm

/-- §4.3, the substitution `z = D_T(x)/ℓ(h)` with `D_T(w) = T + ∑_j a_j ℓ(w_j)`: then
`z - a_i = D_T(x - e_i h)/ℓ(h)` and `1/(z - a_i) = ℓ(h)/D_T(x - e_i h)`. -/
theorem sec_4_3_identities {K V : Type} [Field K] [AddCommGroup V] {m : ℕ} (a : Fin m → K)
    (ℓ : V →+ K) (T : K) (x : Fin m → V) (h : V) (hh : ℓ h ≠ 0) (i : Fin m) :
    (T + ∑ j, a j * ℓ (x j)) / ℓ h - a i = (T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j)) / ℓ h ∧
      (T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j) ≠ 0 →
        1 / ((T + ∑ j, a j * ℓ (x j)) / ℓ h - a i) =
          ℓ h / (T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j))) :=
  sec_4_3_identities_proof a ℓ T x h hh i

/-- Proposition 3.1 in characteristic `p`, §3.1 and §4.3. Let `L` be an infinite field of
characteristic `p` with points `a_1, …, a_m`; fix finitely many wild terms `V^j[α/(z - a_i)^{m'}]`
of (7), with Witt length `e > j` and `m' ≥ 1`, and a bound `n`. There are a finite list of affine
maps `z = sT + u` with `s ≠ 0` and a finite set `S ⊂ L` such that the following holds for every
field `U` of characteristic `p` containing `L`, with the power-class groups `Uˣ/Uˣ^{b_k}` of the
Kummer equations (6) finite with product of orders at most `n`, and each group
`W_e(U)/(Fr - 1)W_e(U)` finite of order at most `n`: for every `T ∈ L \ S` some entry gives `z`
with all `z - a_i ≠ 0`, every Kummer right side `∏_i (z - a_i)^{c_{k,i}}` (with `∑_i c_{k,i} = 0`)
a `b_k`-th power in `U`, and every wild term in `(Fr - 1)W_e(U)`. The list depends neither on `U`
nor on the Kummer equations. -/
theorem prop_3_1_char_p (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [CharP L p] [Infinite L]
    {m : ℕ} (hm : 1 ≤ m) (a : Fin m → L) {Ω : Type} [Fintype Ω] (pole : Ω → Fin m)
    (len sh pw : Ω → ℕ) (α : Ω → L) (hsh : ∀ ω, sh ω < len ω) (hpw : ∀ ω, 1 ≤ pw ω) (n : ℕ) :
    ∃ (Λ : Finset (L × L)) (S : Finset L), (∀ q ∈ Λ, q.1 ≠ 0) ∧
      ∀ (U : Type) [Field U] [Algebra L U] [CharP U p] (K : Type) [Fintype K] (b : K → ℕ)
        (c : K → Fin m → ℤ), (∀ k, 0 < b k) → (∀ k, ∑ i, c k i = 0) →
        (∀ k, Finite (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range)) →
        ∏ k, Nat.card (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range) ≤ n →
        (∀ ω, Finite (TruncatedWittVector p (len ω) U ⧸ aswSubgroup p (len ω) U)) →
        (∀ ω, Nat.card (TruncatedWittVector p (len ω) U ⧸ aswSubgroup p (len ω) U) ≤ n) →
        ∀ T : L, T ∉ S → ∃ q ∈ Λ, (∀ i, q.1 * T + q.2 - a i ≠ 0) ∧
          (∀ k, ∃ y : U, y ^ b k = algebraMap L U (∏ i, (q.1 * T + q.2 - a i) ^ c k i)) ∧
          ∀ ω, WittVector.truncate (len ω)
            ((⇑(WittVector.verschiebung : WittVector p U →+ WittVector p U))^[sh ω]
              (WittVector.teichmuller p
                (algebraMap L U (α ω / (q.1 * T + q.2 - a (pole ω)) ^ pw ω))))
            ∈ aswSubgroup p (len ω) U :=
  prop_3_1_char_p_proof p hm a pole len sh pw α hsh hpw n

/-! ## §5 Separating conjugate fibres -/

/-- Lemma 5.1, choice of `y`: over an infinite field `k`, finitely many conditions
`γ(y) - γ'(y) = c` with `γ ≠ γ'` can be avoided simultaneously. -/
theorem lemma_5_1_choice {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L]
    (s : Finset ((L →ₐ[k] L) × (L →ₐ[k] L) × L)) (hs : ∀ q ∈ s, q.1 ≠ q.2.1) :
    ∃ y : L, ∀ q ∈ s, q.1 y - q.2.1 y ≠ q.2.2 :=
  lemma_5_1_choice_proof s hs

/-! ## §6 Free Galois orbits -/

/-- §6.2, individual movement: let `q_h` be vectors of a `ℚ`-vector space and `W` a subspace. If for
each `h` an additive map `σ_h` fixes `W` and every `q_{h'}` with `h' ≠ h` pointwise and moves `q_h`
(`σ_h q_h - q_h ≠ 0`), then the `q_h` are independent modulo `W`. -/
theorem sec_6_2_independent {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (W : Submodule ℚ V) (q : ι → V) (σ : ι → V →+ V) (hW : ∀ h, ∀ w ∈ W, σ h w = w)
    (hfix : ∀ h h', h' ≠ h → σ h (q h') = q h') (hmove : ∀ h, σ h (q h) - q h ≠ 0) :
    ∀ c : ι → ℚ, ∑ h, c h • q h ∈ W → ∀ h, c h = 0 :=
  sec_6_2_independent_proof W q σ hW hfix hmove

/-- §6.2, orbit sums: sums of an independent family (modulo `W`) over disjoint nonempty blocks, such
as cosets, are again independent modulo `W`. -/
theorem sec_6_2_block_sums {V ι κ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ]
    [DecidableEq κ] (W : Submodule ℚ V) (q : ι → V)
    (hq : ∀ c : ι → ℚ, ∑ h, c h • q h ∈ W → ∀ h, c h = 0) (blk : ι → κ)
    (hblk : Function.Surjective blk) :
    ∀ c : κ → ℚ, ∑ j, c j • (∑ h ∈ Finset.univ.filter (fun h => blk h = j), q h) ∈ W →
      ∀ j, c j = 0 :=
  sec_6_2_block_sums_proof W q hq blk hblk

/-- §6.2, the sequence (2): if each new finite family is independent modulo the span of `W₀` and all
earlier families, the whole indexed family is independent. -/
theorem sec_6_2_sequence {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (W₀ : Submodule ℚ V) (fam : ℕ → ι → V)
    (hnew : ∀ n (c : ι → ℚ), ∑ h, c h • fam n h ∈
      W₀ ⊔ Submodule.span ℚ {v | ∃ k < n, ∃ h, v = fam k h} → ∀ h, c h = 0) :
    LinearIndependent ℚ (fun q : ℕ × ι => fam q.1 q.2) :=
  sec_6_2_sequence_proof W₀ fam hnew

/-! ## §7 Uniformity in the fixed field -/

/-- Remark after (3) and §7, generators of an open subgroup: if a topological group has a dense
subgroup generated by `s`, then an open subgroup `H` of finite index has a dense subgroup generated
by at most `[G : H] · |s|` elements. -/
theorem eq_3_open_subgroup {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (s : Finset G) (hs : Dense (Subgroup.closure (s : Set G) : Set G)) (H : Subgroup G)
    (hH : IsOpen (H : Set G)) [H.FiniteIndex] :
    ∃ t : Finset H, t.card ≤ H.index * s.card ∧ Dense (Subgroup.closure (t : Set H) : Set H) :=
  eq_3_open_subgroup_proof s hs H hH

/-- §7, counting characters: if `s` generates a dense subgroup, there are at most `b ^ |s|`
continuous homomorphisms to the discrete group `ℤ/b` (`encard`: in particular finitely many). -/
theorem sec_7_character_count {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (s : Finset G) (hs : Dense (Subgroup.closure (s : Set G) : Set G)) (b : ℕ) (hb : 0 < b) :
    {f : G →* Multiplicative (ZMod b) | ∀ y, IsOpen (f ⁻¹' {y})}.encard ≤ (b ^ s.card : ℕ) :=
  sec_7_character_count_proof s hs b hb

/-- §7.1, the independent set: a finite graph with `v` vertices and `e` edges has an independent
set of size at least `v² / (v + 2e)`. -/
theorem sec_7_1_independent_set {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
    ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
      (Fintype.card α : ℝ) ^ 2 / (Fintype.card α + 2 * G.edgeFinset.card) ≤ s.card :=
  sec_7_1_independent_set_proof G

/-- §7.1, display (13): a graph with at least `X - K √X log X` vertices and at most
`K X^{3/2} log X` edges has an independent set of size `≫ √X / log X`. -/
theorem eq_13 (K : ℝ) :
    ∃ c > 0, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      X - K * Real.sqrt X * Real.log X ≤ Fintype.card α →
      (G.edgeFinset.card : ℝ) ≤ K * X ^ (3 / 2 : ℝ) * Real.log X →
      ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
        c * (Real.sqrt X / Real.log X) ≤ s.card :=
  eq_13_proof K

/-- §7.3, the canonical quadratic form inequality: for a nonnegative quadratic form,
`Q(∑_{i ∈ s} x_i) ≤ |s| ∑_{i ∈ s} Q(x_i)`. -/
theorem sec_7_3_quadratic {V ι : Type} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)
    (hQ : ∀ x, 0 ≤ Q x) (s : Finset ι) (x : ι → V) :
    Q (∑ i ∈ s, x i) ≤ s.card * ∑ i ∈ s, Q (x i) :=
  sec_7_3_quadratic_proof Q hQ s x

/-- §7.3, the choice `X = ⌊exp(H_max/(2C₃))⌋`: then `C₃ log X + C₄ ≤ H_max`, and for any fixed
`0 < c < 1/(4C₃)` the bound `c₁ √X / log X` from (13) is at least `exp(c H_max)` for all
sufficiently large `H_max`. -/
theorem sec_7_3_choice (C₃ C₄ c₁ c : ℝ) (hC₃ : 0 < C₃) (hC₄ : 0 ≤ C₄) (hc₁ : 0 < c₁) (hc : 0 < c)
    (hc' : c < 1 / (4 * C₃)) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ X : ℕ, X = ⌊Real.exp (H / (2 * C₃))⌋₊ →
      C₃ * Real.log X + C₄ ≤ H ∧ Real.exp (c * H) ≤ c₁ * (Real.sqrt X / Real.log X) :=
  sec_7_3_choice_proof C₃ C₄ c₁ c hC₃ hC₄ hc₁ hc hc'

/-- §7.2: let a finite group `J` act additively on a `ℚ`-vector space, with normal subgroups `J_t`
that pairwise generate `J` (pairwise disjoint Galois fields). If `v_t` is fixed by `J_t` and
`∑_t v_t = 0`, then every `v_t` is fixed by all of `J`. -/
theorem sec_7_2_invariant {J V T : Type} [Group J] [Fintype J] [AddCommGroup V] [Module ℚ V]
    [DistribMulAction J V] [Fintype T] (Jt : T → Subgroup J) (hnorm : ∀ t, (Jt t).Normal)
    (hdisj : ∀ t t', t ≠ t' → Jt t ⊔ Jt t' = ⊤) (v : T → V)
    (hfix : ∀ t, ∀ g ∈ Jt t, g • v t = v t) (hsum : ∑ t, v t = 0) :
    ∀ t (g : J), g • v t = v t :=
  sec_7_2_invariant_proof Jt hnorm hdisj v hfix hsum

/-! ## §8 Consequences for curves -/

/-- §8.2: an additive function taking one value on `v₁`, `v₂` and `v₁ + v₂` takes the value zero
there. -/
theorem sec_8_2_three_vectors {V C : Type} [AddCommGroup V] [AddCommGroup C] (f : V →+ C)
    (v₁ v₂ : V) (b : C) (h₁ : f v₁ = b) (h₂ : f v₂ = b) (h₃ : f (v₁ + v₂) = b) : b = 0 :=
  sec_8_2_three_vectors_proof f v₁ v₂ b h₁ h₂ h₃

end LarsenRank
