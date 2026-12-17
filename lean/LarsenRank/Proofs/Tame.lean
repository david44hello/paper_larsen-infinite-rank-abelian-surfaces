-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FieldSimp

/-! # Hales–Jewett and the simultaneous Kummer equations -/

@[expose] public section
namespace LarsenRank

open Finset

theorem prop_3_1_char_zero_proof {L : Type} [Field L] [CharZero L] {m : ℕ} (hm : 1 ≤ m) (a : Fin m → L)
    (n : ℕ) :
    ∃ (Λ : Finset (L × ℕ)) (S : Finset L),
      (∀ q ∈ Λ, 0 < q.2 ∧ q.1 ∈ AddSubmonoid.closure (Set.range a)) ∧
      ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ n → ∀ (c : L → κ) (T : L), T ∉ S →
        ∃ q ∈ Λ, (∀ i, T - q.1 - q.2 * a i ≠ 0) ∧
          ∀ i j, c (T - q.1 - q.2 * a i) = c (T - q.1 - q.2 * a j) := by
  classical
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨J, _, hJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin m) (Fin n)
  let fixed := fun (w : J → Option (Fin m)) => ∑ j, ((w j).map a).getD 0
  let wild := fun (w : J → Option (Fin m)) => univ.filter (fun j => w j = none)
  let data := fun w => (fixed w, (wild w).card)
  let Λ := (univ.filter (fun w => (wild w).Nonempty)).image data
  let S := univ.image (fun w : J → Fin m => ∑ j, a (w j))
  refine ⟨Λ, S, ?_, ?_⟩
  · intro q hq
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hq
    refine ⟨card_pos.mpr (mem_filter.mp hw).2, ?_⟩
    change fixed w ∈ _
    apply AddSubmonoid.sum_mem
    intro j _
    cases hj : w j with
    | none => exact zero_mem _
    | some k => exact AddSubmonoid.subset_closure (Set.mem_range_self k)
  intro κ inst hk c T ht
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := κ) (β := Fin n) (by simpa using hk)
  obtain ⟨l, col, hl⟩ := hJ (fun w => e (c (T - ∑ j, a (w j))))
  have hlive : (wild l.idxFun).Nonempty := by
    obtain ⟨j, hj⟩ := l.proper
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
  refine ⟨data l.idxFun, mem_image.mpr ⟨l.idxFun, mem_filter.mpr ⟨mem_univ _, hlive⟩, rfl⟩, ?_⟩
  have sumLine (i : Fin m) : ∑ j, a (l i j) = fixed l.idxFun + (wild l.idxFun).card * a i := by
    rw [← nsmul_eq_mul, ← sum_const]
    unfold fixed wild
    rw [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    cases hj : l.idxFun j <;> simp [hj]
  have line (i : Fin m) :
      T - (data l.idxFun).1 - (data l.idxFun).2 * a i = T - ∑ j, a (l i j) := by
    rw [sub_sub, sumLine]
  constructor
  · intro i
    rw [line, sub_ne_zero]
    exact fun hi => ht (mem_image.mpr ⟨l i, mem_univ _, hi.symm⟩)
  · intro i j
    rw [line, line]
    exact e.injective ((hl i).trans (hl j).symm)

theorem kummerProduct {U : Type} [Field U] {m : ℕ} (j : Fin m) (b : ℕ)
    (c : Fin m → ℤ) (hc : ∑ i, c i = 0) (x : Fin m → Uˣ)
    (h : ∀ i, QuotientGroup.mk' (powMonoidHom b : Uˣ →* Uˣ).range (x i) =
      QuotientGroup.mk' (powMonoidHom b : Uˣ →* Uˣ).range (x j)) :
    ∃ y : U, y ^ b = ∏ i, (x i : U) ^ c i := by
  let π := QuotientGroup.mk' (powMonoidHom b : Uˣ →* Uˣ).range
  have hz : ∀ s : Finset (Fin m), ∏ i ∈ s, π (x j) ^ c i = π (x j) ^ (∑ i ∈ s, c i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, zpow_add]
  have hprod : π (∏ i, x i ^ c i) = 1 := by
    rw [map_prod]
    calc
      _ = ∏ i, π (x j) ^ c i := prod_congr rfl (fun i _ => by rw [map_zpow, show π (x i) = π (x j) from h i])
      _ = 1 := by rw [hz, hc, zpow_zero]
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff (N := (powMonoidHom b : Uˣ →* Uˣ).range) _).mp hprod
  change y ^ b = ∏ i, x i ^ c i at hy
  refine ⟨y, ?_⟩
  have := congrArg (Units.coeHom U) hy
  rw [map_pow, map_prod] at this
  simpa using this

theorem prop_3_1_char_zero_kummer_proof {L : Type} [Field L] [CharZero L] {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → L) (n : ℕ) :
    ∃ (Λ : Finset (L × ℕ)) (S : Finset L), (∀ q ∈ Λ, 0 < q.2) ∧
      ∀ (U : Type) [Field U] [Algebra L U] (K : Type) [Fintype K] (b : K → ℕ)
        (c : K → Fin m → ℤ), (∀ k, 0 < b k) → (∀ k, ∑ i, c k i = 0) →
        (∀ k, Finite (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range)) →
        ∏ k, Nat.card (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range) ≤ n →
        ∀ T : L, T ∉ S → ∃ q ∈ Λ, (∀ i, (T - q.1) / q.2 - a i ≠ 0) ∧
          ∀ k, ∃ y : U, y ^ b k = algebraMap L U (∏ i, ((T - q.1) / q.2 - a i) ^ c k i) := by
  classical
  obtain ⟨Λ, S, hΛ, hS⟩ := prop_3_1_char_zero_proof hm a n
  refine ⟨Λ, S, fun q hq => (hΛ q hq).1, ?_⟩
  intro U instU alg K instK b c _hb hc hfin hcard T hT
  let Q := fun k => Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range
  let π := fun k => QuotientGroup.mk' (powMonoidHom (b k) : Uˣ →* Uˣ).range
  let : ∀ k, Fintype (Q k) := fun k => @Fintype.ofFinite _ (hfin k)
  have hκ : Fintype.card (∀ k, Q k) ≤ n := by
    rw [Fintype.card_pi]
    simpa only [Q, Nat.card_eq_fintype_card] using hcard
  let unit := fun t : L => if ht : t ≠ 0 then
    Units.map (algebraMap L U).toMonoidHom (Units.mk0 t ht) else 1
  have hu (t : L) (ht : t ≠ 0) : (unit t : U) = algebraMap L U t := by simp [unit, ht]
  obtain ⟨q, hq, hz, hcol⟩ := hS _ hκ (fun t k => π k (unit t)) T hT
  have hs : (q.2 : L) ≠ 0 := Nat.cast_ne_zero.mpr (hΛ q hq).1.ne'
  let x := fun i => unit (T - q.1 - q.2 * a i) / unit q.2
  have hx (i : Fin m) : (x i : U) = algebraMap L U ((T - q.1) / q.2 - a i) := by
    rw [show (T - q.1) / q.2 - a i = (T - q.1 - q.2 * a i) / q.2 by field_simp, map_div₀]
    simp [x, hu _ (hz i), hu _ hs]
  refine ⟨q, hq, ?_, ?_⟩
  · intro i he
    exact (x i).ne_zero (by rw [hx, he, map_zero])
  intro k
  let j : Fin m := ⟨0, hm⟩
  have hπ (i : Fin m) : π k (x i) = π k (x j) := by
    unfold x
    rw [map_div, map_div, show π k (unit (T - q.1 - q.2 * a i)) =
      π k (unit (T - q.1 - q.2 * a j)) from congrFun (hcol i j) k]
  obtain ⟨y, hy⟩ := kummerProduct j (b k) (c k) (hc k) x hπ
  refine ⟨y, ?_⟩
  rw [hy, map_prod]
  exact prod_congr rfl fun i _ => by rw [map_zpow₀, hx]

end LarsenRank
