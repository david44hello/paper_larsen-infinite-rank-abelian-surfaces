-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# H4: display (13) of §7.1, assuming the Caro–Wei type independent-set bound

The graph-theoretic input (an independent set of size at least `v² / (v + 2e)`) is taken as
the hypothesis `hcw`. What remains is real analysis: with `t = X^{1/4}` we have `√X = t²`,
`X^{3/2} = t⁶` and `log X = 4 log t ≤ 4 t`, which reduces everything to polynomial
inequalities in `t`, `log t`, the vertex count `n` and the edge count `e`.
-/

@[expose] public section

namespace LarsenRank

/-- The real inequality behind display (13), written in the variable `t = X^{1/4}`. -/
theorem eq_13_aux_key (K t n e : ℝ) (ht1 : Real.exp 1 ≤ t) (htK : 8 * |K| ≤ t)
    (hn : t ^ 4 - K * t ^ 2 * (4 * Real.log t) ≤ n) (he0 : 0 ≤ e)
    (he : e ≤ K * t ^ 6 * (4 * Real.log t)) :
    1 / (16 * (|K| + 1)) * (t ^ 2 / (4 * Real.log t)) ≤ n ^ 2 / (n + 2 * e) := by
  have hK0 : 0 ≤ |K| := abs_nonneg K
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have ht2 : (2 : ℝ) ≤ t := le_trans hexp2 ht1
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog1 : 1 ≤ Real.log t := by
    have := Real.log_le_log (Real.exp_pos 1) ht1
    rwa [Real.log_exp] at this
  have hlogt : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos ht0
    linarith
  -- name the constant `c` and the logarithm `L`
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / (16 * (|K| + 1)) := ⟨_, rfl⟩
  obtain ⟨L, hL_def⟩ : ∃ L : ℝ, L = Real.log t := ⟨_, rfl⟩
  rw [← hc_def, ← hL_def]
  rw [← hL_def] at hn he hlog1 hlogt
  have hL1 : 1 ≤ L := hlog1
  have hL0 : 0 < L := by linarith
  have hLt : L ≤ t := hlogt
  -- constants
  have hc0 : 0 < c := by rw [hc_def]; positivity
  have hc_mul : c * (16 * (|K| + 1)) = 1 := by
    rw [hc_def]
    exact one_div_mul_cancel (by positivity)
  have hcK0 : 0 ≤ c * |K| := mul_nonneg hc0.le hK0
  have hc1 : c ≤ 1 := by linarith
  have hcK : 16 * c * |K| ≤ 1 := by linarith
  -- the vertex count is at least `t⁴ / 2`
  have hKabs_v : K * t ^ 2 * (4 * L) ≤ |K| * t ^ 2 * (4 * L) := by
    have hpos : 0 ≤ t ^ 2 * (4 * L) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self K) hpos
    linarith
  have hv1 : |K| * t ^ 2 * (4 * L) ≤ |K| * t ^ 2 * (4 * t) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hv2 : |K| * t ^ 2 * (4 * t) ≤ t ^ 4 / 2 := by
    have := mul_le_mul_of_nonneg_right htK (by positivity : (0 : ℝ) ≤ t ^ 3)
    linarith
  have hn_half : t ^ 4 / 2 ≤ n := by linarith
  have hn0 : 0 < n := by
    have : 0 < t ^ 4 / 2 := by positivity
    linarith
  -- the edge count is at most `|K| t⁶ (4 L)`
  have hKabs_e : K * t ^ 6 * (4 * L) ≤ |K| * t ^ 6 * (4 * L) := by
    have hpos : 0 ≤ t ^ 6 * (4 * L) := by positivity
    have := mul_le_mul_of_nonneg_right (le_abs_self K) hpos
    linarith
  have he' : e ≤ |K| * t ^ 6 * (4 * L) := le_trans he hKabs_e
  -- reduce to a product inequality
  have hden : 0 < n + 2 * e := by linarith
  have h4L : 0 < 4 * L := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ h4L hden]
  -- vertex part
  have hA1 : c * t ^ 2 ≤ t ^ 2 := mul_le_of_le_one_left (by positivity) hc1
  have ht24 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hnLn : 2 * n ≤ 2 * L * n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hL1) hn0.le]
  have hA2 : c * t ^ 2 ≤ 2 * L * n := by linarith
  have hA : c * t ^ 2 * n ≤ 2 * L * n * n := mul_le_mul_of_nonneg_right hA2 hn0.le
  -- edge part
  have hB1 : c * t ^ 2 * (2 * e) ≤ c * t ^ 2 * (2 * (|K| * t ^ 6 * (4 * L))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB2 : c * t ^ 2 * (2 * (|K| * t ^ 6 * (4 * L))) = (16 * c * |K|) * (L * t ^ 8 / 2) := by
    ring
  have hB3 : (16 * c * |K|) * (L * t ^ 8 / 2) ≤ L * t ^ 8 / 2 :=
    mul_le_of_le_one_left (by positivity) hcK
  have hn2 : t ^ 8 / 4 ≤ n ^ 2 := by
    calc t ^ 8 / 4 = (t ^ 4 / 2) ^ 2 := by ring
      _ ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hn_half 2
  have hB4 : L * t ^ 8 / 2 ≤ 2 * L * n ^ 2 := by
    have := mul_le_mul_of_nonneg_left hn2 hL0.le
    linarith
  have hsplit : c * t ^ 2 * (n + 2 * e) = c * t ^ 2 * n + c * t ^ 2 * (2 * e) := by ring
  have hfin : n ^ 2 * (4 * L) = 2 * L * n * n + 2 * L * n ^ 2 := by ring
  rw [hsplit, hfin]
  linarith

/-- `X^{3/2} = t⁶` when `X = t⁴` and `t ≥ 0`. -/
theorem eq_13_aux_rpow (t : ℝ) (ht : 0 ≤ t) : (t ^ 4) ^ (3 / 2 : ℝ) = t ^ 6 := by
  have h4 : (t ^ 4 : ℝ) = t ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast t 4).symm
  have h6 : (t ^ 6 : ℝ) = t ^ ((6 : ℕ) : ℝ) := (Real.rpow_natCast t 6).symm
  rw [h4, h6, ← Real.rpow_mul ht]
  norm_num

/-- Display (13), given the independent-set bound `v² / (v + 2e)` as the hypothesis `hcw`. -/
theorem eq_13_of_independent_set
    (hcw : ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
        (Fintype.card α : ℝ) ^ 2 / (Fintype.card α + 2 * G.edgeFinset.card) ≤ s.card)
    (K : ℝ) :
    ∃ c > 0, ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ (α : Type) [Fintype α] [DecidableEq α]
      (G : SimpleGraph α) [DecidableRel G.Adj],
      X - K * Real.sqrt X * Real.log X ≤ Fintype.card α →
      (G.edgeFinset.card : ℝ) ≤ K * X ^ (3 / 2 : ℝ) * Real.log X →
      ∃ s : Finset α, (∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y) ∧
        c * (Real.sqrt X / Real.log X) ≤ s.card := by
  refine ⟨1 / (16 * (|K| + 1)), by positivity, (max (Real.exp 1) (8 * |K|)) ^ 4, ?_⟩
  intro X hX α _ _ G _ hv he
  obtain ⟨s, hs, hcard⟩ := hcw α G
  refine ⟨s, hs, le_trans ?_ hcard⟩
  -- pass to `t = X^{1/4} = √√X`
  have hT0 : 0 < max (Real.exp 1) (8 * |K|) :=
    lt_of_lt_of_le (Real.exp_pos 1) (le_max_left _ _)
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  obtain ⟨t, ht_def⟩ : ∃ t, t = Real.sqrt (Real.sqrt X) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht_def]; exact Real.sqrt_nonneg _
  have hsq : Real.sqrt X = t ^ 2 := by
    rw [ht_def, Real.sq_sqrt (Real.sqrt_nonneg X)]
  have hXt : X = t ^ 4 := by
    calc X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX0).symm
      _ = t ^ 4 := by rw [hsq]; ring
  have hlog : Real.log X = 4 * Real.log t := by
    rw [hXt, Real.log_pow]
    norm_num
  have hrpow : X ^ (3 / 2 : ℝ) = t ^ 6 := by
    rw [hXt]
    exact eq_13_aux_rpow t ht0
  have hTt : max (Real.exp 1) (8 * |K|) ≤ t := by
    obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = max (Real.exp 1) (8 * |K|) := ⟨_, rfl⟩
    rw [← hT_def] at hX hT0 ⊢
    have hT2 : (0 : ℝ) ≤ T ^ 2 := by positivity
    have h1 : T ^ 2 ≤ Real.sqrt X := by
      have h4 : T ^ 4 = (T ^ 2) ^ 2 := by ring
      have := Real.sqrt_le_sqrt hX
      rwa [h4, Real.sqrt_sq hT2] at this
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq hT0.le, ← ht_def] at this
  rw [hsq, hlog, hXt] at hv
  rw [hrpow, hlog] at he
  rw [hsq, hlog]
  exact eq_13_aux_key K t _ _ (le_trans (le_max_left _ _) hTt)
    (le_trans (le_max_right _ _) hTt) hv (Nat.cast_nonneg _) he

end LarsenRank
