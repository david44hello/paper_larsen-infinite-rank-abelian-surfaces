-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.GroupTheory.GroupAction.Basic

/-! # Isolating one summand under pairwise disjointness -/

@[expose] public section
namespace LarsenRank

/-- Sum over a subgroup after acting by `g`. The subgroup fixing `v` absorbs one
factor of `g`, and the other factor permutes the summation variable. -/
private lemma sumAfterAction {J V : Type} [Group J] [AddCommGroup V] [DistribMulAction J V]
    (H K : Subgroup J) [Fintype H] [K.Normal] (h : H ⊔ K = ⊤)
    (v : V) (hv : ∀ k ∈ K, k • v = v) (g : J) :
    ∑ a : H, (a : J) • (g • v) = ∑ a : H, (a : J) • v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (show g ∈ H ⊔ K by rw [h]; exact Subgroup.mem_top _)
  rw [mul_smul, hv z hz]
  simp_rw [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulRight (⟨y, hy⟩ : H)) (fun a : H => (a : J) • v)

theorem sec_7_2_invariant_proof {J V T : Type} [Group J] [Fintype J] [AddCommGroup V] [Module ℚ V]
    [DistribMulAction J V] [Fintype T] (Jt : T → Subgroup J) (hnorm : ∀ t, (Jt t).Normal)
    (hdisj : ∀ t t', t ≠ t' → Jt t ⊔ Jt t' = ⊤) (v : T → V)
    (hfix : ∀ t, ∀ g ∈ Jt t, g • v t = v t) (hsum : ∑ t, v t = 0) :
    ∀ t (g : J), g • v t = v t := by
  classical
  intro t g
  let H := Jt t
  let : Fintype H := Fintype.ofFinite _
  let : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  let D := fun j => ∑ a : H, ((a : J) • (g • v j) - (a : J) • v j)
  have hz : ∑ j, D j = 0 := by
    unfold D
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro a _
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← Finset.smul_sum,
      hsum, smul_zero, smul_zero, sub_self]
  have hoff : ∀ j, j ≠ t → D j = 0 := by
    intro j hj
    let : (Jt j).Normal := hnorm j
    unfold D
    rw [Finset.sum_sub_distrib, sumAfterAction H (Jt j) (hdisj t j hj.symm) _ (hfix j), sub_self]
  have hd : D t = 0 := by
    rw [Finset.sum_eq_single t (fun j _ hj => hoff j hj) (by simp)] at hz
    exact hz
  have hmain (a : H) : (a : J) • (g • v t) = g • v t := by
    have h := hfix t _ ((hnorm t).conj_mem' (a : J) a.property g)
    calc
      _ = g • ((g⁻¹ * (a : J) * g) • v t) := by simp [← mul_smul, mul_assoc]
      _ = _ := by rw [h]
  have hD : D t = Fintype.card H • (g • v t - v t) := by
    unfold D
    simp_rw [hmain, show ∀ a : H, (a : J) • v t = v t from fun a => hfix t a a.property]
    rw [Finset.sum_const, Finset.card_univ]
  rw [hD] at hd
  exact sub_eq_zero.mp ((nsmul_right_injective (Fintype.card_pos (α := H)).ne')
    (by simpa using hd : Fintype.card H • (g • v t - v t) = Fintype.card H • (0 : V)))

end LarsenRank
