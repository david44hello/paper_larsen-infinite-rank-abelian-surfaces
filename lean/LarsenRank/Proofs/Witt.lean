-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Proofs.Scalar
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.Algebra.MvPolynomial.Counit

/-! # Difference degree for Witt vectors via the universal coefficient ring -/

@[expose] public section
namespace LarsenRank

open MvPolynomial

/-! A lift to polynomials over the integers preserves the total-degree bound.
There, the first `e` ghost components detect vanishing through length `e`.
Only after forming differences do we specialize back to the original ring. -/

section Transfer

variable {M N D : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup D]
  {d : ℕ} {f : N → D}

private lemma degPull (l : M →+ N) (hf : Deg d f) : Deg d (fun x => f (l x)) := by
  induction d generalizing f with
  | zero =>
    intro x h
    simpa using hf (l x) (l h)
  | succ d ih =>
    intro h
    simpa using ih (hf (l h))

private lemma degDescend (l : M →+ N) (hl : Function.Surjective l)
    (hf : Deg d (fun x => f (l x))) : Deg d f := by
  induction d generalizing f with
  | zero =>
    intro x h
    obtain ⟨y, rfl⟩ := hl x
    obtain ⟨u, rfl⟩ := hl h
    simpa using hf y u
  | succ d ih =>
    intro h
    obtain ⟨u, rfl⟩ := hl h
    apply ih
    simpa using hf u

end Transfer

section Ghost

variable {p : ℕ} [Fact p.Prime] {R U : Type} [CommRing R] [CommRing U]

private lemma ghostFormula (x : WittVector p R) (n : ℕ) :
    WittVector.ghostComponent n x =
      ∑ i ∈ Finset.range (n+1), (p : R) ^ i * x.coeff i ^ (p ^ (n-i)) := by
  rw [WittVector.ghostComponent_apply, wittPolynomial_eq_sum_C_mul_X_pow]
  simp [map_sum]

private lemma coeffZero [IsDomain R] (hp : (p : R) ≠ 0)
    (x : WittVector p R) (e : ℕ) (hx : ∀ j < e, WittVector.ghostComponent j x = 0) :
    ∀ j < e, x.coeff j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have he := hx j hj
    rw [ghostFormula, Finset.sum_range_succ] at he
    have hz : ∑ i ∈ Finset.range j, (p : R) ^ i * x.coeff i ^ (p ^ (j-i)) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hpow : p ^ (j - i) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      rw [ih i hi' (hi'.trans hj), zero_pow hpow, mul_zero]
    rw [hz, zero_add, Nat.sub_self, pow_zero, pow_one] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hp)

private lemma degGhost [IsDomain R] (hp : (p : R) ≠ 0) (φ : R →+* U) (e : ℕ)
    {M : Type} [AddCommGroup M] {d : ℕ} (F : M → WittVector p R)
    (hf : ∀ j < e, Deg d (fun x => WittVector.ghostComponent j (F x))) :
    Deg d (fun x => WittVector.truncate e (WittVector.map φ (F x))) := by
  induction d generalizing F with
  | zero =>
    intro x h
    dsimp only
    rw [← map_sub, ← map_sub]
    apply (WittVector.mem_ker_truncate e _).mpr
    intro j hj
    have hghost : ∀ k < e, WittVector.ghostComponent k (F (x+h) - F x) = 0 := by
      intro k hk
      rw [map_sub]
      exact hf k hk x h
    rw [WittVector.map_coeff, coeffZero hp _ e hghost j hj, map_zero]
  | succ d ih =>
    intro h
    have step := ih (fun x => F (x+h) - F x) (by
      intro j hj
      simp only [map_sub]
      exact hf j hj h)
    simpa only [map_sub] using step

end Ghost

/-- Lift coefficients individually so that no new monomial can appear. -/
private lemma liftPolynomial {σ U : Type} [CommRing U] (Q : MvPolynomial σ U) :
    ∃ F : MvPolynomial σ (MvPolynomial U ℤ),
      MvPolynomial.map (counit U) F = Q ∧ F.totalDegree ≤ Q.totalDegree := by
  refine ⟨∑ s ∈ Q.support, monomial s (X (Q.coeff s)), ?_, ?_⟩
  · simp only [map_sum, map_monomial, counit_X]
    exact Q.as_sum.symm
  · apply totalDegree_finsetSum_le
    intro s hs
    exact (totalDegree_monomial_le _ _).trans (le_totalDegree hs)

private lemma liftedWitt {σ R U : Type} [CommRing R] [IsDomain R] [CommRing U]
    {p : ℕ} [Fact p.Prime] (hp : (p : R) ≠ 0) (φ : R →+* U)
    (e b : ℕ) (Q : ℕ → MvPolynomial σ R) (hQ : ∀ i, (Q i).totalDegree ≤ b) :
    Deg (b * p ^ e) (fun x : σ → R =>
      WittVector.truncate e (WittVector.map φ (WittVector.mk p (fun i => eval x (Q i))))) := by
  apply degGhost hp
  intro j hj
  let G := ∑ i ∈ Finset.range (j+1), C ((p : R) ^ i) * Q i ^ (p ^ (j-i))
  have hg : G.totalDegree ≤ b * p ^ e := by
    apply totalDegree_finsetSum_le
    intro i _
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add, mul_comm b]
    apply (totalDegree_pow _ _).trans
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (Fact.out : p.Prime).pos
      ((Nat.sub_le j i).trans hj.le)) (hQ i)
  simpa only [ghostFormula, WittVector.coeff_mk, G, map_sum, map_mul, map_pow,
    eval_C, AddMonoidHom.id_apply] using
      lemma_4_1_scalar_proof (AddMonoidHom.id (σ → R)) G (b * p ^ e) hg

/-- Lemma 4.1 for arbitrary truncated Witt vectors, with explicit bound. -/
theorem lemma_4_1_witt_proof {V U σ : Type} [AddCommGroup V] [CommRing U]
    (p : ℕ) [Fact p.Prime] (e b : ℕ) (ℓ : V →+ (σ → U))
    (Q : Fin e → MvPolynomial σ U) (hQ : ∀ i, (Q i).totalDegree ≤ b) :
    Deg (b * p ^ e) (fun h => TruncatedWittVector.mk p
      (fun i => MvPolynomial.eval (ℓ h) (Q i))) := by
  classical
  apply degPull ℓ (f := fun x => TruncatedWittVector.mk p (fun i => eval x (Q i)))
  let R := MvPolynomial U ℤ
  let φ := counit U
  let l : (σ → R) →+ (σ → U) :=
    { toFun := fun x => φ ∘ x
      map_zero' := by ext; exact map_zero φ
      map_add' := by intro x y; ext; exact map_add φ _ _ }
  have hl : Function.Surjective l := fun x => ⟨fun i => X (x i), by ext i; exact counit_X _⟩
  apply degDescend l hl
  choose F hF hdeg using fun i => liftPolynomial (Q i)
  let G := fun i : ℕ => if hi : i < e then F ⟨i, hi⟩ else 0
  have hg : ∀ i, (G i).totalDegree ≤ b := by
    intro i
    unfold G
    split
    · exact (hdeg _).trans (hQ _)
    · simp
  have hp : (p : R) ≠ 0 := by
    have hz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    simpa [R] using (show (C (p : ℤ) : MvPolynomial U ℤ) ≠ 0 by simpa using hz)
  have he : (fun x : σ → R => TruncatedWittVector.mk p (fun i => eval (l x) (Q i))) =
      (fun x : σ → R => WittVector.truncate e
        (WittVector.map φ (WittVector.mk p (fun i => eval x (G i))))) := by
    funext x
    apply TruncatedWittVector.ext
    intro i
    simp only [TruncatedWittVector.coeff_mk, WittVector.coeff_truncate,
      WittVector.map_coeff, WittVector.coeff_mk, map_eval]
    simp [G, i.isLt, φ, hF, l]
  rw [he]
  exact liftedWitt hp φ e b G hg

end LarsenRank
