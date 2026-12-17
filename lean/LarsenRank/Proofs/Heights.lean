-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Helper H3: the two §7.3 targets

* `sec_7_3_quadratic_proof`: for a nonnegative quadratic form `Q`,
  `Q(∑ x_i) ≤ |s| ∑ Q(x_i)`. Route: `0 ≤ ∑_{i,j} Q(x_i - x_j)`, expand
  `Q(a - b) = Q a + Q b - polar Q a b`, and use `∑_{i,j} polar Q x_i x_j = 2 Q(∑ x_i)`.
* `sec_7_3_choice_proof`: with `y = H/(2C₃)` and `X = ⌊e^y⌋₊`, one has `log X ≤ y`,
  `X ≥ e^y / 2`, and `e^{εy} ≥ (εy)³/6` with `ε = 1 - 4cC₃ > 0`; this beats `y²` for large `y`.
-/

@[expose] public section

namespace LarsenRank

/-- `Q (a - b) = Q a + Q b - polar Q a b`. -/
private lemma sec_7_3_quadratic_aux_sub {V : Type} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (a b : V) :
    Q (a - b) = Q a + Q b - QuadraticMap.polar Q a b := by
  have h1 := QuadraticMap.polar_neg_right Q a b
  rw [QuadraticMap.polar, QuadraticMap.map_neg, ← sub_eq_add_neg] at h1
  linarith

/-- `∑_{i,j ∈ s} polar Q (x i) (x j) = 2 Q (∑_{i ∈ s} x i)`. -/
private lemma sec_7_3_quadratic_aux_polar_sum {V ι : Type} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V) (s : Finset ι) (x : ι → V) :
    ∑ i ∈ s, ∑ j ∈ s, QuadraticMap.polar Q (x i) (x j) = 2 * Q (∑ i ∈ s, x i) := by
  have h2 : QuadraticMap.polar Q (∑ i ∈ s, x i) (∑ j ∈ s, x j)
      = ∑ i ∈ s, ∑ j ∈ s, QuadraticMap.polar Q (x i) (x j) := by
    rw [← QuadraticMap.polarBilin_apply_apply, LinearMap.map_sum₂]
    simp_rw [map_sum, QuadraticMap.polarBilin_apply_apply]
  rw [← h2, QuadraticMap.polar_self, two_nsmul, two_mul]

/-- §7.3, the canonical quadratic form inequality. -/
theorem sec_7_3_quadratic_proof {V ι : Type} [AddCommGroup V] [Module ℝ V]
    (Q : QuadraticForm ℝ V)
    (hQ : ∀ x, 0 ≤ Q x) (s : Finset ι) (x : ι → V) :
    Q (∑ i ∈ s, x i) ≤ s.card * ∑ i ∈ s, Q (x i) := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, Q (x i - x j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hQ _
  simp only [sec_7_3_quadratic_aux_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h0
  rw [sec_7_3_quadratic_aux_polar_sum] at h0
  linarith

/-- `e^{εy} ≥ 2 y² / c₁²` once `c₁² ε³ y ≥ 12` (via `e^t ≥ t³/6`). -/
private lemma sec_7_3_choice_aux_exp {ε y c₁ : ℝ} (hε : 0 < ε) (hy : 0 ≤ y)
    (hK : 12 ≤ c₁ ^ 2 * ε ^ 3 * y) :
    2 * y ^ 2 ≤ c₁ ^ 2 * Real.exp (ε * y) := by
  have hpow := Real.pow_div_factorial_le_exp (x := ε * y) (mul_nonneg hε.le hy) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6, div_le_iff₀ (by norm_num)] at hpow
  have hc : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
  have p1 := mul_le_mul_of_nonneg_left hK (sq_nonneg y)
  have p2 := mul_le_mul_of_nonneg_left hpow hc
  nlinarith [p1, p2]

/-- §7.3, the choice `X = ⌊exp(H_max/(2C₃))⌋`. -/
theorem sec_7_3_choice_proof (C₃ C₄ c₁ c : ℝ) (hC₃ : 0 < C₃) (hC₄ : 0 ≤ C₄) (hc₁ : 0 < c₁)
    (hc : 0 < c)
    (hc' : c < 1 / (4 * C₃)) :
    ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H → ∀ X : ℕ, X = ⌊Real.exp (H / (2 * C₃))⌋₊ →
      C₃ * Real.log X + C₄ ≤ H ∧ Real.exp (c * H) ≤ c₁ * (Real.sqrt X / Real.log X) := by
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = 1 - 4 * c * C₃ := ⟨_, rfl⟩
  have hε : 0 < ε := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * C₃)).mp hc'
    rw [hε_def]
    linarith
  refine ⟨max (2 * C₄) (2 * C₃ * max 2 (12 / (c₁ ^ 2 * ε ^ 3))), ?_⟩
  intro H hH X hX
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = H / (2 * C₃) := ⟨_, rfl⟩
  have hHy : H = 2 * C₃ * y := by
    rw [hy]
    field_simp
  rw [← hy] at hX
  -- consequences of `H ≥ H₀`
  have hC4 : 2 * C₄ ≤ H := le_trans (le_max_left _ _) hH
  have hm : max 2 (12 / (c₁ ^ 2 * ε ^ 3)) ≤ y := by
    have h1 : 2 * C₃ * max 2 (12 / (c₁ ^ 2 * ε ^ 3)) ≤ 2 * C₃ * y := by
      rw [← hHy]
      exact le_trans (le_max_right _ _) hH
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hm
  have hK : 12 ≤ c₁ ^ 2 * ε ^ 3 * y := by
    have hd : 0 < c₁ ^ 2 * ε ^ 3 := mul_pos (pow_pos hc₁ 2) (pow_pos hε 3)
    have h := le_trans (le_max_right _ _) hm
    rw [div_le_iff₀ hd] at h
    linarith
  -- facts about `X = ⌊e^y⌋₊`
  have hE : y + 1 ≤ Real.exp y := Real.add_one_le_exp y
  have hXle : (X : ℝ) ≤ Real.exp y := by
    rw [hX]
    exact Nat.floor_le (Real.exp_pos y).le
  have hXgt : Real.exp y < (X : ℝ) + 1 := by
    rw [hX]
    exact Nat.lt_floor_add_one _
  have hX1 : 1 < (X : ℝ) := by linarith
  have hXpos : 0 < (X : ℝ) := by linarith
  have hlogpos : 0 < Real.log X := Real.log_pos hX1
  have hlogle : Real.log X ≤ y := by
    calc Real.log X ≤ Real.log (Real.exp y) := Real.log_le_log hXpos hXle
      _ = y := Real.log_exp y
  constructor
  · have hmul : C₃ * Real.log X ≤ C₃ * y := mul_le_mul_of_nonneg_left hlogle hC₃.le
    linarith
  · -- reduce to `(e^{cH} y / c₁)² ≤ X`
    have hsplit : Real.exp y = Real.exp (ε * y) * Real.exp (c * H) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [hε_def, hHy]
      ring
    have hexp := sec_7_3_choice_aux_exp hε (by linarith) hK
    have hsq : Real.exp (c * H) * y / c₁ ≤ Real.sqrt X := by
      have hnn : 0 ≤ Real.exp (c * H) * y / c₁ :=
        div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) hc₁.le
      rw [Real.le_sqrt hnn hXpos.le, div_pow, div_le_iff₀ (pow_pos hc₁ 2)]
      have h3 : Real.exp y ≤ 2 * (X : ℝ) := by linarith
      have p1 := mul_le_mul_of_nonneg_left hexp (sq_nonneg (Real.exp (c * H)))
      have p2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg c₁)
      rw [hsplit] at p2
      nlinarith [p1, p2]
    rw [← mul_div_assoc, le_div_iff₀ hlogpos]
    calc Real.exp (c * H) * Real.log X ≤ Real.exp (c * H) * y :=
          mul_le_mul_of_nonneg_left hlogle (Real.exp_pos _).le
      _ = c₁ * (Real.exp (c * H) * y / c₁) := by
          field_simp
      _ ≤ c₁ * Real.sqrt X := mul_le_mul_of_nonneg_left hsq hc₁.le

end LarsenRank
