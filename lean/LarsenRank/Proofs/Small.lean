-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.NoZeroSMulDivisors.Basic

/-!
# Short algebraic steps

Numerical steps of Lemma 2.1, the first step of Lemma 2.3, the additive part of Lemma 4.1, the
identities of §4.3, the independence steps of §6.2, and the three-vector identity of §8.2.
-/

@[expose] public section

namespace LarsenRank

/-- Lemma 2.1: `χ² = 1`, `2χ = 𝓛²`, `𝓛² > 0` give `χ = 1`, `𝓛² = 2`. -/
theorem lemma_2_1_chi_proof (χ L2 : ℤ) (hsq : χ ^ 2 = 1) (hrr : 2 * χ = L2) (hpos : 0 < L2) :
    χ = 1 ∧ L2 = 2 := by
  have h1 : 1 ≤ χ := by omega
  have h2 : χ ≤ 1 := by nlinarith
  constructor <;> omega

/-- Lemma 2.1: a divisor with `Θ² = 2` whose components have self-intersection at least two and
meet nonnegatively is a single reduced component. -/
theorem lemma_2_1_theta_proof {ι : Type} [Fintype ι] [Nonempty ι] (n : ι → ℕ)
    (hn : ∀ i, 1 ≤ n i) (I : ι → ι → ℤ) (hself : ∀ i, 2 ≤ I i i)
    (hcross : ∀ i j, i ≠ j → 0 ≤ I i j) (hθ : ∑ i, ∑ j, (n i : ℤ) * n j * I i j = 2) :
    (∀ i j : ι, i = j) ∧ ∀ i, n i = 1 := by
  classical
  have hrow : ∀ i, 2 * ((n i : ℤ) ^ 2) ≤ ∑ j, (n i : ℤ) * n j * I i j := by
    intro i
    have hterm : ∀ j ∈ Finset.univ, 0 ≤ (n i : ℤ) * n j * I i j := by
      intro j _
      by_cases hij : i = j
      · rw [← hij]; exact mul_nonneg (by positivity) (by linarith [hself i])
      · exact mul_nonneg (by positivity) (hcross i j hij)
    have hdiag := Finset.single_le_sum hterm (Finset.mem_univ i)
    have hii : 2 * ((n i : ℤ) ^ 2) ≤ (n i : ℤ) * n i * I i i := by
      have := hself i
      nlinarith [sq_nonneg (n i : ℤ)]
    linarith
  have hsum : ∑ i, 2 * ((n i : ℤ) ^ 2) ≤ 2 :=
    (Finset.sum_le_sum fun i _ => hrow i).trans hθ.le
  have hsq : ∀ i, 1 ≤ ((n i : ℤ) ^ 2) := by
    intro i
    have : (1 : ℤ) ≤ n i := by exact_mod_cast hn i
    nlinarith
  have hnn : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ 2 * ((n j : ℤ) ^ 2) := fun j _ => by positivity
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_contra hij
    have hpair := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i, j})
      (fun k hk _ => hnn k hk)
    rw [Finset.sum_pair hij] at hpair
    have := hsq i
    have := hsq j
    linarith
  · have hle := (Finset.single_le_sum hnn (Finset.mem_univ i)).trans hsum
    have h1 : (n i : ℤ) ≤ 1 := by nlinarith [hsq i]
    have h2 : n i ≤ 1 := by exact_mod_cast h1
    have := hn i
    omega

/-- Lemma 2.3: constant differences give a homomorphism, and `[|B|] φ` is invariant. -/
theorem lemma_2_3_step_proof {B X A : Type} [Group B] [Fintype B] [MulAction B X] [Nonempty X]
    [AddCommGroup A] (φ : X → A) (c : B → A) (hc : ∀ (δ : B) (P : X), φ (δ • P) - φ P = c δ) :
    (∀ δ δ', c (δ * δ') = c δ + c δ') ∧
      ∀ (δ : B) (P : X), Fintype.card B • φ (δ • P) = Fintype.card B • φ P := by
  obtain ⟨P₀⟩ := ‹Nonempty X›
  have hmul : ∀ δ δ' : B, c (δ * δ') = c δ + c δ' := by
    intro δ δ'
    have h1 := hc (δ * δ') P₀
    have h2 := hc δ (δ' • P₀)
    have h3 := hc δ' P₀
    rw [mul_smul] at h1
    rw [← h1, ← h2, ← h3]
    abel
  have hone : c 1 = 0 := by
    have := hc 1 P₀
    rw [one_smul, sub_self] at this
    exact this.symm
  refine ⟨hmul, fun δ P => ?_⟩
  have hpow : ∀ k : ℕ, c (δ ^ k) = k • c δ := by
    intro k
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, hmul, ih, succ_nsmul]
  have hδ : Fintype.card B • c δ = 0 := by rw [← hpow, pow_card_eq_one, hone]
  have hP : φ (δ • P) = φ P + c δ := by rw [← hc δ P]; abel
  rw [hP, smul_add, hδ, add_zero]

/-- Lemma 4.1, last sentence: difference degree survives an additive homomorphism. -/
theorem lemma_4_1_comp_proof {V C C' : Type} [AddCommMonoid V] [AddCommGroup C]
    [AddCommGroup C'] (g : C →+ C') (f : V → C) (d : ℕ) (hf : Deg d f) :
    Deg d (fun h => g (f h)) := by
  induction d generalizing f with
  | zero =>
    simp only [Deg] at hf ⊢
    intro x h
    rw [← map_sub, hf x h, map_zero]
  | succ d ih =>
    simp only [Deg] at hf ⊢
    intro h
    simpa only [map_sub] using ih (fun x => f (x + h) - f x) (hf h)

/-- §4.3: the substitution identities. -/
theorem sec_4_3_identities_proof {K V : Type} [Field K] [AddCommGroup V] {m : ℕ} (a : Fin m → K)
    (ℓ : V →+ K) (T : K) (x : Fin m → V) (h : V) (hh : ℓ h ≠ 0) (i : Fin m) :
    (T + ∑ j, a j * ℓ (x j)) / ℓ h - a i =
        (T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j)) / ℓ h ∧
      (T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j) ≠ 0 →
        1 / ((T + ∑ j, a j * ℓ (x j)) / ℓ h - a i) =
          ℓ h / (T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j))) := by
  classical
  have hsingle : ∑ j, a j * ℓ ((Pi.single i h : Fin m → V) j) = a i * ℓ h := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have key : T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j) =
      (T + ∑ j, a j * ℓ (x j)) - a i * ℓ h := by
    simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib, hsingle]
    ring
  have p1 : (T + ∑ j, a j * ℓ (x j)) / ℓ h - a i =
      (T + ∑ j, a j * ℓ ((x - Pi.single i h : Fin m → V) j)) / ℓ h := by
    rw [key, sub_div, mul_div_cancel_right₀ _ hh]
  exact ⟨p1, fun _ => by rw [p1, one_div_div]⟩

/-- §6.2: individual movement gives independence modulo `W`. -/
theorem sec_6_2_independent_proof {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    (W : Submodule ℚ V) (q : ι → V) (σ : ι → V →+ V) (hW : ∀ h, ∀ w ∈ W, σ h w = w)
    (hfix : ∀ h h', h' ≠ h → σ h (q h') = q h') (hmove : ∀ h, σ h (q h) - q h ≠ 0) :
    ∀ c : ι → ℚ, ∑ h, c h • q h ∈ W → ∀ h, c h = 0 := by
  classical
  intro c hc h
  have h1 : σ h (∑ h', c h' • q h') = ∑ h', c h' • q h' := hW h _ hc
  have h2 : σ h (∑ h', c h' • q h') = (∑ h', c h' • q h') + c h • (σ h (q h) - q h) := by
    rw [map_sum]
    simp_rw [map_rat_smul]
    rw [← Finset.add_sum_erase _ (fun h' => c h' • σ h (q h')) (Finset.mem_univ h),
      ← Finset.add_sum_erase _ (fun h' => c h' • q h') (Finset.mem_univ h)]
    have hrest : ∑ h' ∈ Finset.univ.erase h, c h' • σ h (q h') =
        ∑ h' ∈ Finset.univ.erase h, c h' • q h' :=
      Finset.sum_congr rfl fun h' hh' => by rw [hfix h h' (Finset.ne_of_mem_erase hh')]
    rw [hrest, smul_sub]
    abel
  have h3 : c h • (σ h (q h) - q h) = 0 := by
    have := h2.symm.trans h1
    simpa using this
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact h4
  · exact absurd h4 (hmove h)

/-- §6.2: sums over disjoint nonempty blocks of an independent family are independent. -/
theorem sec_6_2_block_sums_proof {V ι κ : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι]
    [Fintype κ] [DecidableEq κ] (W : Submodule ℚ V) (q : ι → V)
    (hq : ∀ c : ι → ℚ, ∑ h, c h • q h ∈ W → ∀ h, c h = 0) (blk : ι → κ)
    (hblk : Function.Surjective blk) :
    ∀ c : κ → ℚ, ∑ j, c j • (∑ h ∈ Finset.univ.filter (fun h => blk h = j), q h) ∈ W →
      ∀ j, c j = 0 := by
  intro c hc j
  have hre : ∑ j, c j • (∑ h ∈ Finset.univ.filter (fun h => blk h = j), q h) =
      ∑ h, c (blk h) • q h := by
    rw [← Finset.sum_fiberwise Finset.univ blk (fun h => c (blk h) • q h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [(Finset.mem_filter.mp hh).2]
  rw [hre] at hc
  obtain ⟨h, rfl⟩ := hblk j
  exact hq (fun h => c (blk h)) hc h

/-- §8.2: an additive function with one value on `v₁`, `v₂`, `v₁ + v₂` has that value zero. -/
theorem sec_8_2_three_vectors_proof {V C : Type} [AddCommGroup V] [AddCommGroup C] (f : V →+ C)
    (v₁ v₂ : V) (b : C) (h₁ : f v₁ = b) (h₂ : f v₂ = b) (h₃ : f (v₁ + v₂) = b) : b = 0 := by
  rw [map_add, h₁, h₂] at h₃
  simpa using h₃

end LarsenRank
