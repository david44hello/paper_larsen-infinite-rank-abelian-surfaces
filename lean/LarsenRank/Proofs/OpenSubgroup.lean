-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.GroupTheory.Schreier
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

namespace LarsenRank

/-- Schreier's lemma applied inside the dense subgroup `K = ⟨s⟩`, then transported to `H`:
the subgroup `K ∩ H` is dense in the open subgroup `H`. -/
theorem eq_3_open_subgroup_proof {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (s : Finset G) (hs : Dense (Subgroup.closure (s : Set G) : Set G)) (H : Subgroup G)
    (hH : IsOpen (H : Set G)) [H.FiniteIndex] :
    ∃ t : Finset H, t.card ≤ H.index * s.card ∧ Dense (Subgroup.closure (t : Set H) : Set H) := by
  classical
  set K := Subgroup.closure (s : Set G) with hK
  -- generators of `K` as a group in its own right
  let S : Finset K := s.preimage ((↑) : K → G) Subtype.val_injective.injOn
  have hScard : S.card ≤ s.card := by
    refine Finset.card_le_card_of_injOn ((↑) : K → G) ?_ Subtype.val_injective.injOn
    intro x hx
    simpa [S] using hx
  have hS : Subgroup.closure (S : Set K) = ⊤ := by
    have hSeq : (S : Set K) = ((↑) : K → G) ⁻¹' (s : Set G) := by
      ext x
      simp [S]
    rw [hSeq, hK]
    exact Subgroup.closure_closure_coe_preimage
  obtain ⟨T, hTcard, hT⟩ := Subgroup.exists_finset_card_le_mul (H.subgroupOf K) hS
  have hidx : (H.subgroupOf K).index ≤ H.index := by
    have hne : H.relIndex ⊤ ≠ 0 := by
      rw [Subgroup.relIndex_top_right]
      exact Subgroup.FiniteIndex.index_ne_zero
    have := Subgroup.relIndex_le_of_le_right (H := H) (le_top : K ≤ ⊤) hne
    rwa [Subgroup.relIndex_top_right] at this
  -- the inclusion `K ∩ H → H`
  let φ : H.subgroupOf K →* H :=
    (K.subtype.comp (H.subgroupOf K).subtype).codRestrict H
      (fun x => Subgroup.mem_subgroupOf.mp x.2)
  refine ⟨T.image φ, ?_, ?_⟩
  · calc (T.image φ).card ≤ T.card := Finset.card_image_le
      _ ≤ (H.subgroupOf K).index * S.card := hTcard
      _ ≤ H.index * s.card := Nat.mul_le_mul hidx hScard
  · have hcl : Subgroup.closure ((T.image φ : Finset H) : Set H) = φ.range := by
      rw [Finset.coe_image, ← MonoidHom.map_closure, hT, ← MonoidHom.range_eq_map]
    rw [hcl]
    refine (hs.preimage hH.isOpenMap_subtype_val).mono ?_
    intro h hh
    rw [SetLike.mem_coe, MonoidHom.mem_range]
    refine ⟨⟨⟨h, hh⟩, ?_⟩, ?_⟩
    · rw [Subgroup.mem_subgroupOf]
      exact h.2
    · exact Subtype.ext rfl

/-- Restriction to `s` is injective on continuous characters, since two continuous maps to a
discrete set agreeing on the dense subgroup `⟨s⟩` agree everywhere. -/
theorem sec_7_character_count_proof {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G]
    (s : Finset G) (hs : Dense (Subgroup.closure (s : Set G) : Set G)) (b : ℕ) (hb : 0 < b) :
    {f : G →* Multiplicative (ZMod b) | ∀ y, IsOpen (f ⁻¹' {y})}.encard ≤ (b ^ s.card : ℕ) := by
  classical
  have : NeZero b := ⟨hb.ne'⟩
  let Φ : (G →* Multiplicative (ZMod b)) → (s → ZMod b) := fun f x => Multiplicative.toAdd (f x)
  have hinj : Set.InjOn Φ {f : G →* Multiplicative (ZMod b) | ∀ y, IsOpen (f ⁻¹' {y})} := by
    intro f₁ hf₁ f₂ hf₂ heq
    have h₁ : ∀ y, IsOpen (f₁ ⁻¹' {y}) := hf₁
    have h₂ : ∀ y, IsOpen (f₂ ⁻¹' {y}) := hf₂
    have hon : Set.EqOn f₁ f₂ (s : Set G) := by
      intro y hy
      exact Multiplicative.toAdd.injective (congrFun heq ⟨y, hy⟩)
    have hcl := MonoidHom.eqOn_closure hon
    ext g
    obtain ⟨k, ⟨hk₁, hk₂⟩, hkK⟩ :=
      hs.inter_open_nonempty _ ((h₁ (f₁ g)).inter (h₂ (f₂ g))) ⟨g, rfl, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk₁ hk₂
    rw [← hk₁, ← hk₂]
    exact hcl hkK
  calc _ ≤ (Set.univ : Set (s → ZMod b)).encard :=
        Set.encard_le_encard_of_injOn (Set.mapsTo_univ _ _) hinj
    _ = (b ^ s.card : ℕ) := by
        rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fun, ZMod.card,
          Fintype.card_coe]

end LarsenRank
