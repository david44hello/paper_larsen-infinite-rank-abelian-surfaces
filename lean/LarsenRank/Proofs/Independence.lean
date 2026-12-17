-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.GroupTheory.CosetCover
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Algebra.Hom

@[expose] public section

namespace LarsenRank

open scoped Pointwise

/-! ## Lemma 5.1, choice of `y`

Each condition `γ y - γ' y = c` cuts out a coset of the kernel of the `k`-linear map `γ - γ'`,
which is a proper subspace since `γ ≠ γ'`. By B. H. Neumann's coset-cover lemma, if finitely
many such cosets covered `L`, one kernel would have finite index; but a nonzero quotient of `L`
is a nonzero vector space over the infinite field `k`, hence infinite. -/

/-- Lemma 5.1, choice of `y`: over an infinite field `k`, finitely many conditions
`γ(y) - γ'(y) = c` with `γ ≠ γ'` can be avoided simultaneously. -/
theorem lemma_5_1_choice_proof {k L : Type} [Field k] [Infinite k] [Field L] [Algebra k L]
    (s : Finset ((L →ₐ[k] L) × (L →ₐ[k] L) × L)) (hs : ∀ q ∈ s, q.1 ≠ q.2.1) :
    ∃ y : L, ∀ q ∈ s, q.1 y - q.2.1 y ≠ q.2.2 := by
  classical
  by_contra! hcon
  obtain ⟨f, hf⟩ : ∃ f : ((L →ₐ[k] L) × (L →ₐ[k] L) × L) → L →ₗ[k] L,
      ∀ q y, f q y = q.1 y - q.2.1 y :=
    ⟨fun q => q.1.toLinearMap - q.2.1.toLinearMap, fun q y => by
      simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply]⟩
  have hsol : ∀ q : (L →ₐ[k] L) × (L →ₐ[k] L) × L,
      ∃ z : L, (∃ y, q.1 y - q.2.1 y = q.2.2) → q.1 z - q.2.1 z = q.2.2 := by
    intro q
    by_cases h : ∃ y, q.1 y - q.2.1 y = q.2.2
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hsol
  have hcovers : ⋃ q ∈ s, g q +ᵥ ((LinearMap.ker (f q)).toAddSubgroup : Set L) = Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨q, hq, hy⟩ := hcon y
    have hgq := hg q ⟨y, hy⟩
    refine Set.mem_iUnion₂.mpr ⟨q, hq, Set.mem_vadd_set.mpr ⟨y - g q, ?_, ?_⟩⟩
    · rw [SetLike.mem_coe, Submodule.mem_toAddSubgroup, LinearMap.mem_ker, map_sub, hf, hf,
        hy, hgq, sub_self]
    · rw [vadd_eq_add, add_sub_cancel]
  obtain ⟨q, hq, hfi⟩ := AddSubgroup.exists_finiteIndex_of_leftCoset_cover hcovers
  have hne : LinearMap.ker (f q) ≠ ⊤ := by
    intro htop
    apply hs q hq
    refine AlgHom.ext fun y => ?_
    have hy : y ∈ LinearMap.ker (f q) := htop ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, hf, sub_eq_zero] at hy
  have : Finite (L ⧸ LinearMap.ker (f q)) := AddSubgroup.finite_quotient_of_finiteIndex
  have : Nontrivial (L ⧸ LinearMap.ker (f q)) := Submodule.Quotient.nontrivial_iff.mpr hne
  have : Infinite (L ⧸ LinearMap.ker (f q)) := Module.Free.infinite k _
  exact not_finite (L ⧸ LinearMap.ker (f q))

/-! ## §6.2, the sequence (2)

By induction on `n`: a vanishing combination of the families `fam 0, …, fam n` expresses the
`fam n`-part as minus the earlier part, which lies in the span of the earlier families; the
hypothesis kills the `fam n` coefficients, and the induction hypothesis the rest. -/

/-- Inductive core of `sec_6_2_sequence_proof`, for combinations of the first `n` families. -/
theorem sec_6_2_sequence_aux_core {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (W₀ : Submodule ℚ V) (fam : ℕ → ι → V)
    (hnew : ∀ n (c : ι → ℚ), ∑ h, c h • fam n h ∈
      W₀ ⊔ Submodule.span ℚ {v | ∃ k < n, ∃ h, v = fam k h} → ∀ h, c h = 0) :
    ∀ (n : ℕ) (G : ℕ × ι → ℚ), ∑ k ∈ Finset.range n, ∑ h, G (k, h) • fam k h = 0 →
      ∀ k < n, ∀ h, G (k, h) = 0 := by
  intro n
  induction n with
  | zero => exact fun _ _ k hk => absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    intro G hG
    rw [Finset.sum_range_succ] at hG
    have hmem : ∑ h, G (n, h) • fam n h ∈
        W₀ ⊔ Submodule.span ℚ {v | ∃ k < n, ∃ h, v = fam k h} := by
      rw [eq_neg_of_add_eq_zero_right hG]
      refine Submodule.mem_sup_right (Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk =>
        Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)))
      exact ⟨k, Finset.mem_range.mp hk, h, rfl⟩
    have htop : ∀ h, G (n, h) = 0 := hnew n (fun h => G (n, h)) hmem
    have hrest : ∑ k ∈ Finset.range n, ∑ h, G (k, h) • fam k h = 0 := by
      simpa only [htop, zero_smul, Finset.sum_const_zero, add_zero] using hG
    intro k hk h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih G hrest k hk h
    · exact htop h

/-- §6.2, the sequence (2): if each new finite family is independent modulo the span of `W₀` and all
earlier families, the whole indexed family is independent. -/
theorem sec_6_2_sequence_proof {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (W₀ : Submodule ℚ V) (fam : ℕ → ι → V)
    (hnew : ∀ n (c : ι → ℚ), ∑ h, c h • fam n h ∈
      W₀ ⊔ Submodule.span ℚ {v | ∃ k < n, ∃ h, v = fam k h} → ∀ h, c h = 0) :
    LinearIndependent ℚ (fun q : ℕ × ι => fam q.1 q.2) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hl
  obtain ⟨N, hbound⟩ : ∃ N, ∀ i ∈ l.support, i.1 < N :=
    ⟨l.support.sup Prod.fst + 1, fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hi)⟩
  have hsub : l.support ⊆ Finset.range N ×ˢ Finset.univ := fun i hi =>
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hbound i hi), Finset.mem_univ _⟩
  have hsum : ∑ k ∈ Finset.range N, ∑ h, l (k, h) • fam k h = 0 := by
    have hext : ∑ i ∈ l.support, l i • fam i.1 i.2 =
        ∑ i ∈ Finset.range N ×ˢ Finset.univ, l i • fam i.1 i.2 :=
      Finset.sum_subset hsub fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    rw [Finset.sum_product] at hext
    rw [← hext]
    exact hl
  refine Finsupp.ext fun i => ?_
  rw [Finsupp.coe_zero, Pi.zero_apply]
  by_cases hi : i ∈ l.support
  · exact sec_6_2_sequence_aux_core W₀ fam hnew N l hsum i.1 (hbound i hi) i.2
  · exact Finsupp.notMem_support_iff.mp hi

end LarsenRank
