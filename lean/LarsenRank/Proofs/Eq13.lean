-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Proofs.Asymptotics
public import LarsenRank.Proofs.Graph

/-!
# Display (13)

The independent-set bound of §7.1 combined with the vertex and edge counts.
-/

@[expose] public section

namespace LarsenRank

/-- §7.1, display (13). -/
theorem eq_13_proof (K : ℝ) :
    ∃ c > 0, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      X - K * Real.sqrt X * Real.log X ≤ Fintype.card α →
      (G.edgeFinset.card : ℝ) ≤ K * X ^ (3 / 2 : ℝ) * Real.log X →
      ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
        c * (Real.sqrt X / Real.log X) ≤ s.card :=
  eq_13_of_independent_set (fun _ _ _ G _ => sec_7_1_independent_set_proof G) K

end LarsenRank
