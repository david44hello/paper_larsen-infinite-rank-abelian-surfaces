-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Defs
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.Ring

/-! # Mixed additive differences of scalar polynomials -/

@[expose] public section
namespace LarsenRank

open MvPolynomial

section
variable {V U σ : Type*} [AddCommGroup V] [CommRing U] {f g : V → U} {d : ℕ}

private lemma degConst (b : ℕ) (a : U) : Deg b (fun _ : V => a) := by
  induction b generalizing a with
  | zero => intro x h; exact sub_self _
  | succ b ih => intro h; simpa using ih (a - a)

private lemma degAdd (hf : Deg d f) (hg : Deg d g) : Deg d (fun x => f x + g x) := by
  induction d generalizing f g with
  | zero =>
    intro x h
    rw [add_sub_add_comm, hf x h, hg x h, add_zero]
  | succ d ih =>
    intro h
    simpa only [add_sub_add_comm] using ih (hf h) (hg h)

private lemma degShiftMul (hf : Deg d f) (t : V) (a : U) :
    Deg d (fun x => f (x + t) * a) := by
  induction d generalizing f with
  | zero =>
    intro x h
    dsimp only
    rw [add_right_comm x h t, ← sub_mul, hf (x + t) h, zero_mul]
  | succ d ih =>
    intro h
    simpa only [add_right_comm _ h t, sub_mul] using ih (hf h)

/-- The product rule for a linear factor over any commutative ring. -/
private lemma degMulLinear (hf : Deg d f) (hg : ∀ x h, g (x + h) = g x + g h) :
    Deg (d + 1) (fun x => f x * g x) := by
  induction d generalizing f with
  | zero =>
    intro h
    have e : (fun x => f (x + h) * g (x + h) - f x * g x) =
        (fun x => f (x + h) * g h) := by
      funext x
      rw [hg x h, sub_eq_zero.mp (hf x h)]
      ring
    rw [e]
    exact degShiftMul hf h (g h)
  | succ d ih =>
    intro h
    have e : (fun x => f (x + h) * g (x + h) - f x * g x) =
        (fun x => (f (x + h) - f x) * g x + f (x + h) * g h) := by
      funext x
      rw [hg]
      ring
    rw [e]
    exact degAdd (ih (hf h)) (degShiftMul hf h (g h))

private lemma degMono (hf : Deg d f) {b : ℕ} (hle : d ≤ b) : Deg b f := by
  induction d generalizing f b with
  | zero =>
    obtain _ | b := b
    · exact hf
    intro h
    simp_rw [show ∀ x, f (x + h) - f x = 0 from fun x => hf x h]
    exact degConst _ _
  | succ d ih =>
    obtain _ | b := b
    · omega
    intro h
    exact ih (hf h) (Nat.le_of_succ_le_succ hle)

private lemma degMonomial (ℓ : V →+ (σ → U)) (s : σ →₀ ℕ) (a : U) :
    Deg (s.sum (fun _ n => n)) (fun h => eval (ℓ h) (monomial s a)) := by
  classical
  induction s using Finsupp.induction with
  | zero =>
    simpa [← C_apply] using degConst (V := V) 0 a
  | @single_add i k s _ hk ih =>
    clear hk
    rw [add_comm, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (by rfl)]
    simp_rw [monomial_add_single, map_mul, map_pow, eval_X]
    induction k with
    | zero => simpa using ih
    | succ k ihk =>
      simp_rw [pow_succ, ← mul_assoc]
      exact degMulLinear ihk (fun x h => by simp)

end

theorem lemma_4_1_scalar_proof {V U σ : Type} [AddCommGroup V] [CommRing U] (ℓ : V →+ (σ → U))
    (Q : MvPolynomial σ U) (b : ℕ) (hQ : Q.totalDegree ≤ b) :
    Deg b (fun h => MvPolynomial.eval (ℓ h) Q) := by
  classical
  have sumDeg (t : Finset (σ →₀ ℕ)) (ht : t ⊆ Q.support) :
      Deg b (fun h => eval (ℓ h) (∑ s ∈ t, monomial s (Q.coeff s))) := by
    induction t using Finset.induction_on with
    | empty => simpa using degConst (V := V) b (0 : U)
    | @insert s t hs ih =>
      simp_rw [Finset.sum_insert hs, map_add]
      exact degAdd (degMono (degMonomial ℓ s (Q.coeff s))
        ((le_totalDegree (ht (Finset.mem_insert_self _ _))).trans hQ))
        (ih (fun _ hx => ht (Finset.mem_insert_of_mem hx)))
  simpa only [← Q.as_sum] using sumDeg Q.support (Finset.Subset.refl _)

end LarsenRank
