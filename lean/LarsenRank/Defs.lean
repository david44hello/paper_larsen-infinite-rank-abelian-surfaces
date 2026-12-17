-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.Group.Defs

/-!
# Definitions

Shared definitions for the Lean statements of the paper
*Larsen's infinite-rank conjecture for abelian surfaces in every characteristic and the Galois
action on points of bounded degree*.

* `Deg d f` is the difference degree of §4.1: for a function `f` from an additive monoid to an
  additive group, `Deg d f` says that all iterated differences
  `Δ_{u_0} ⋯ Δ_{u_d} f`, with `Δ_u f (x) = f (x + u) - f x` and arbitrary increments, vanish.
  So `Deg 0 f` says that `f` is constant, and `Deg d f` is "difference degree at most `d`".
-/

@[expose] public section

namespace LarsenRank

variable {V C : Type*} [AddCommMonoid V] [AddCommGroup C]

/-- §4.1. Difference degree at most `d`: all mixed additive differences of length `d + 1`
vanish, with arbitrary increments. -/
def Deg : ℕ → (V → C) → Prop
  | 0, f => ∀ x h, f (x + h) - f x = 0
  | d + 1, f => ∀ h, Deg d (fun x => f (x + h) - f x)

end LarsenRank
