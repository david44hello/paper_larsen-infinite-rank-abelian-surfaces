-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Frobenius

/-!
# Definitions for Witt vectors

* `aswSubgroup p e U` is the Artin–Schreier–Witt subgroup `(Fr - 1) W_e(U)` of §3.1: the image of
  `Fr - 1` on Witt vectors over `U`, truncated to length `e`. Here `Fr` is Mathlib's Witt vector
  Frobenius, which in characteristic `p` raises every coordinate to the `p`-th power
  (`WittVector.coeff_frobenius_charP`); since truncation is surjective, the image is then
  `(Fr - 1)` applied to the length-`e` Witt vectors. The quotient by it is the group of classes in
  §3.1 and §4.3.
-/

@[expose] public section

namespace LarsenRank

/-- §3.1. The Artin–Schreier–Witt subgroup `(Fr - 1) W_e(U)` of the length-`e` Witt vectors. -/
noncomputable def aswSubgroup (p : ℕ) [Fact p.Prime] (e : ℕ) (U : Type*) [CommRing U] :
    AddSubgroup (TruncatedWittVector p e U) :=
  ((WittVector.truncate e).toAddMonoidHom.comp
    (WittVector.frobenius.toAddMonoidHom - AddMonoidHom.id (WittVector p U))).range

end LarsenRank
