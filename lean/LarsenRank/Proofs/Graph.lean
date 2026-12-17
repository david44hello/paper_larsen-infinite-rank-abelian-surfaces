-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! # The graph bound via Turán applied to the complement -/

@[expose] public section
namespace LarsenRank

open SimpleGraph

theorem sec_7_1_independent_set_proof {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] :
    ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
      (Fintype.card α : ℝ) ^ 2 / (Fintype.card α + 2 * G.edgeFinset.card) ≤ s.card := by
  classical
  obtain ⟨s, hs, hcard⟩ := exists_isNIndepSet_indepNum (G := G)
  refine ⟨s, ?_, ?_⟩
  · intro x hx y hy
    by_cases he : x = y
    · exact fun h => h.ne he
    · exact hs hx hy he
  rw [hcard]
  cases isEmpty_or_nonempty α with
  | inl he => simp
  | inr hn =>
    have hpos : 1 ≤ G.indepNum := by
      obtain ⟨x⟩ := hn
      have h : G.IsIndepSet (({x} : Finset α) : Set α) := by
        simp [isIndepSet_iff]
      simpa using h.card_le_indepNum
    have cf : Gᶜ.CliqueFree (G.indepNum + 1) := by
      rw [cliqueFree_compl]
      rintro t ⟨hi, hc⟩
      exact (Nat.not_succ_le_self _) (hc ▸ hi.card_le_indepNum)
    have edges : Fintype.card α ^ 2 = Fintype.card α + 2 * G.edgeFinset.card +
        2 * Gᶜ.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges, ← Gᶜ.sum_degrees_eq_twice_card_edges]
      calc
        _ = ∑ _ : α, Fintype.card α := by simp [sq]
        _ = ∑ v : α, (1 + G.degree v + Gᶜ.degree v) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [G.degree_compl]
          have := G.degree_lt_card_verts v
          omega
        _ = _ := by simp [Finset.sum_add_distrib]
    have tu := (Nat.mul_le_mul_left (2 * G.indepNum) cf.card_edgeFinset_le).trans
      mul_turanNumber_le
    have tu' : 2 * (G.indepNum : ℝ) * Gᶜ.edgeFinset.card ≤
        (G.indepNum - (1 : ℝ)) * (Fintype.card α : ℝ) ^ 2 := by
      exact_mod_cast tu
    have edges' : (Fintype.card α : ℝ) ^ 2 = (Fintype.card α : ℝ) +
        2 * (G.edgeFinset.card : ℝ) + 2 * (Gᶜ.edgeFinset.card : ℝ) := by
      exact_mod_cast edges
    have hα : 0 < Fintype.card α := Fintype.card_pos
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card α + 2 * G.edgeFinset.card)).mpr
    linarith only [tu', congrArg (fun t : ℝ => (G.indepNum : ℝ) * t) edges']

end LarsenRank
