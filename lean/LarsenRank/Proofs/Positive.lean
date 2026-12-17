-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import LarsenRank.Proofs.Wild
public import LarsenRank.Proofs.Tame
public import LarsenRank.DefsWitt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LarsenRank.Proofs.Witt
public import LarsenRank.Proofs.Small
public import Mathlib.RingTheory.WittVector.Verschiebung
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Finite affine lists in positive characteristic -/

@[expose] public section
namespace LarsenRank

private theorem weight (L : Type) [Field L] [Infinite L] (p : ℕ) [Fact p.Prime]
    [CharP L p] (N : ℕ) :
    ∃ ℓ : (Fin N → ZMod p) →+ L, Function.Injective ℓ := by
  classical
  let : Algebra (ZMod p) L := ZMod.algebra L p
  let I := Module.Basis.ofVectorSpaceIndex (ZMod p) L
  let B := Module.Basis.ofVectorSpace (ZMod p) L
  have hI : Infinite I := by
    by_contra! h
    let : Fintype I := Fintype.ofFinite _
    have : Finite L := Finite.of_injective B.repr B.repr.injective
    exact not_finite L
  let a : Fin N → I := fun i => Infinite.natEmbedding I i.val
  have ha : Function.Injective a := (Infinite.natEmbedding I).injective.comp Fin.val_injective
  have hli := B.linearIndependent.comp a ha
  exact ⟨(Fintype.linearCombination (ZMod p) (B ∘ a)).toAddMonoidHom,
    linearIndependent_iff_injective_fintypeLinearCombination.mp hli⟩

private theorem degRatio {L A : Type} [Field L] [AddCommGroup A] {d : ℕ}
    {g : L → A} (hg : Deg d g) {V : Type} [AddCommGroup V] (ℓ : V →+ L) (u : L) :
    Deg d (fun h => g (ℓ h / u)) := by
  induction d generalizing g with
  | zero =>
    intro x h
    simpa [add_div] using hg (ℓ x / u) (ℓ h / u)
  | succ d ih =>
    intro h
    simpa [add_div] using ih (hg (ℓ h / u))

/-- The finite list for any bounded-degree additive obstructions on reciprocal
distances. The obstructions, targets and coloring may all vary after the list is fixed. -/
private theorem classList {L : Type} [Field L] [Infinite L] (p : ℕ) [Fact p.Prime]
    [CharP L p] {m : ℕ} (hm : 1 ≤ m) (a : Fin m → L) (d n : ℕ) :
    ∃ (Λ : Finset (L × L)) (S : Finset L), (∀ q ∈ Λ, q.2 ≠ 0) ∧
      ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ n → ∀ (c : L → κ)
        (A : Fin m → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)],
        (∀ i, Fintype.card (A i) ≤ n) → ∀ (g : ∀ i, L → A i),
          (∀ i, g i 0 = 0) → (∀ i, Deg d (g i)) →
          ∀ T : L, T ∉ S → ∃ q ∈ Λ, ∀ i,
            T + q.1 - q.2 * a i ≠ 0 ∧ c (T + q.1 - q.2 * a i) = c (T + q.1) ∧
            g i (q.2 / (T + q.1 - q.2 * a i)) = 0 := by
  classical
  obtain ⟨N, hN⟩ := lemma_4_2_proof p m d n hm
  obtain ⟨ℓ, hinj⟩ := weight L p N
  let V := Fin N → ZMod p
  let u := fun w : Fin m → V => ∑ j, a j * ℓ (w j)
  let nums := Finset.univ.image u
  let dens := (Finset.univ.image ℓ).erase 0
  refine ⟨nums ×ˢ dens, nums.image Neg.neg, fun q hq =>
    (Finset.mem_erase.mp (Finset.mem_product.mp hq).2).1, ?_⟩
  intro κ _ hκ c A _ _ ha g hz hd T hT
  let D := fun w => T + u w
  have hD (w) : D w ≠ 0 := by
    intro h
    have heq : T = -u w := eq_neg_of_add_eq_zero_left h
    exact hT (Finset.mem_image.mpr ⟨u w, Finset.mem_image_of_mem _ (Finset.mem_univ w), heq.symm⟩)
  obtain ⟨x, h, hli, hc⟩ := hN N le_rfl κ hκ (c ∘ D) A ha
    (fun i w h => g i (ℓ h / D w)) (by simp [hz]) (fun i w => degRatio (hd i) ℓ (D w))
  have hne : h ≠ 0 := by simpa using hli.ne_zero (Fin.last m)
  have hl : ℓ h ≠ 0 := fun h0 => hne (hinj (h0.trans (map_zero ℓ).symm))
  refine ⟨(u x, ℓ h), Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_erase.mpr ⟨hl, Finset.mem_image_of_mem _ (Finset.mem_univ h)⟩⟩, ?_⟩
  intro i
  have heq : T + u x - ℓ h * a i = D (x - Pi.single i h) := by
    unfold D u
    simp only [Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]
    have hs : ∑ j, a j * ℓ ((Pi.single i h : Fin m → V) j) = a i * ℓ h := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    rw [hs]
    ring
  dsimp only
  rw [heq]
  exact ⟨hD _, hc i⟩

private theorem degFamily {V J : Type} [AddCommGroup V] {A : J → Type}
    [∀ j, AddCommGroup (A j)] {d : ℕ} (f : V → ∀ j, A j)
    (hf : ∀ j, Deg d (fun x => f x j)) : Deg d f := by
  induction d generalizing f with
  | zero =>
    intro x h
    funext j
    exact hf j x h
  | succ d ih =>
    intro h
    exact ih _ (fun j => hf j h)

private theorem shiftedCoeff {p : ℕ} [Fact p.Prime] {U : Type} [CommRing U] (a : U)
    (j i : ℕ) :
    ((WittVector.verschiebung^[j]) (WittVector.teichmuller p a)).coeff i =
      if i = j then a else 0 := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp
    | succ i => simp [WittVector.teichmuller_coeff_pos p a _ (Nat.succ_pos _)]
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => simp
    | succ i => simp [WittVector.verschiebung_coeff_succ, ih]

/-- A pole of order `k` gives an additive obstruction of controlled degree
after any homomorphism out of the truncated Witt group. -/
private theorem atomDegree {L U A : Type} [AddCommGroup L] [Field U] [AddCommGroup A]
    {p : ℕ} [Fact p.Prime] {e : ℕ} (j k : ℕ) (a : U) (l : L →+ U)
    (q : TruncatedWittVector p e U →+ A) :
    Deg (k * p ^ e) (fun x => q (WittVector.truncate e
      ((WittVector.verschiebung^[j]) (WittVector.teichmuller p (a * (l x) ^ k))))) := by
  apply lemma_4_1_comp_proof
  let y : L →+ (Unit → U) :=
    { toFun := fun x _ => l x
      map_zero' := by ext; exact map_zero l
      map_add' := by intros; ext; exact map_add l _ _ }
  let P : Fin e → MvPolynomial Unit U := fun i =>
    if i.val = j then MvPolynomial.C a * MvPolynomial.X () ^ k else 0
  have hP (i : Fin e) : (P i).totalDegree ≤ k := by
    unfold P
    split
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · simp
  have hv (x : L) : WittVector.truncate e
      ((WittVector.verschiebung^[j]) (WittVector.teichmuller p (a * (l x) ^ k))) =
      TruncatedWittVector.mk p (fun i => MvPolynomial.eval (y x) (P i)) := by
    apply TruncatedWittVector.ext
    intro i
    rw [WittVector.coeff_truncate, shiftedCoeff, TruncatedWittVector.coeff_mk]
    by_cases hi : i.val = j <;> simp [P, hi, y]
  simp_rw [hv]
  exact lemma_4_1_witt_proof p e k y P hP

private theorem raiseDegree {M A : Type} [AddCommGroup M] [AddCommGroup A]
    {f : M → A} {d D : ℕ} (hdeg : Deg d f) (hle : d ≤ D) : Deg D f := by
  induction d generalizing D f with
  | zero =>
    cases D with
    | zero => exact hdeg
    | succ D =>
      intro h
      simp_rw [show ∀ x, f (x+h) - f x = 0 from fun x => hdeg x h]
      suffices ∀ b : ℕ, Deg b (fun _ : M => (0 : A)) from this D
      intro b
      induction b with
      | zero => intro x v; exact sub_self _
      | succ b ih => intro v; simpa using ih
  | succ d ih =>
    cases D with
    | zero => omega
    | succ D =>
      intro h
      exact ih (hdeg h) (Nat.le_of_succ_le_succ hle)

private theorem classTerms {L : Type} [Field L] [Infinite L] (p : ℕ) [Fact p.Prime]
    [CharP L p] {m : ℕ} (hm : 1 ≤ m) (a : Fin m → L) (d n : ℕ) :
    ∃ (Λ : Finset (L × L)) (S : Finset L), (∀ q ∈ Λ, q.2 ≠ 0) ∧
      ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ n → ∀ (c : L → κ)
        (U : Type) [Field U] [Algebra L U]
        (J : Fin m → Type) [∀ i, Fintype (J i)]
        (e : ∀ i, J i → ℕ) (j : ∀ i t, Fin (e i t)) (k : ∀ i, J i → ℕ) (α : ∀ i, J i → U)
        (A : ∀ i, J i → Type) [∀ i t, AddCommGroup (A i t)] [∀ i t, Fintype (A i t)]
        (π : ∀ i t, TruncatedWittVector p (e i t) U →+ A i t),
        (∀ i, ∏ t, Fintype.card (A i t) ≤ n) →
        (∀ i t, 0 < k i t) → (∀ i t, k i t * p ^ e i t ≤ d) →
        ∀ T : L, T ∉ S → ∃ q ∈ Λ, ∀ i,
          T + q.1 - q.2 * a i ≠ 0 ∧ c (T + q.1 - q.2 * a i) = c (T + q.1) ∧
          ∀ t, π i t (WittVector.truncate (e i t)
            ((WittVector.verschiebung^[j i t]) (WittVector.teichmuller p
              (α i t * (algebraMap L U (1 / ((T + q.1) / q.2 - a i))) ^ k i t)))) = 0 := by
  classical
  obtain ⟨Λ, S, hΛ, hS⟩ := classList p hm a d n
  refine ⟨Λ, S, hΛ, ?_⟩
  intro κ _ hκ c U _ _ J _ e j k α A _ _ π hA hk hd T hT
  let g := fun i (x : L) (t : J i) => π i t (WittVector.truncate (e i t)
    ((WittVector.verschiebung^[j i t]) (WittVector.teichmuller p
      (α i t * (algebraMap L U x) ^ k i t))))
  have hzero (i) : g i 0 = 0 := by
    funext t
    simp [g, zero_pow (hk i t).ne', Function.iterate_fixed (map_zero WittVector.verschiebung)]
  have hdeg (i) : Deg d (g i) := by
    apply degFamily
    intro t
    exact raiseDegree (atomDegree (j i t) (k i t) (α i t) (algebraMap L U).toAddMonoidHom
      (π i t)) (hd i t)
  obtain ⟨q, hq, hgood⟩ := hS κ hκ c (fun i => ∀ t, A i t)
    (fun i => by simpa only [Fintype.card_pi] using hA i) g hzero hdeg T hT
  refine ⟨q, hq, ?_⟩
  intro i
  obtain ⟨hn, hc, hg⟩ := hgood i
  refine ⟨hn, hc, ?_⟩
  intro t
  have he : (T + q.1) / q.2 - a i = (T + q.1 - q.2 * a i) / q.2 := by
    have := hΛ q hq
    field_simp
  rw [he, one_div, inv_div]
  exact congrFun hg t

/-- Proposition 3.1. Test every wild term at every pole. This slightly larger
palette avoids the need to index a separate family of terms at each pole. -/
theorem prop_3_1_char_p_proof (p : ℕ) [Fact p.Prime] {L : Type} [Field L] [CharP L p] [Infinite L]
    {m : ℕ} (hm : 1 ≤ m) (a : Fin m → L) {Ω : Type} [Fintype Ω] (pole : Ω → Fin m)
    (len sh pw : Ω → ℕ) (α : Ω → L) (hsh : ∀ ω, sh ω < len ω) (hpw : ∀ ω, 1 ≤ pw ω) (n : ℕ) :
    ∃ (Λ : Finset (L × L)) (S : Finset L), (∀ q ∈ Λ, q.1 ≠ 0) ∧
      ∀ (U : Type) [Field U] [Algebra L U] [CharP U p] (K : Type) [Fintype K] (b : K → ℕ)
        (c : K → Fin m → ℤ), (∀ k, 0 < b k) → (∀ k, ∑ i, c k i = 0) →
        (∀ k, Finite (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range)) →
        ∏ k, Nat.card (Uˣ ⧸ (powMonoidHom (b k) : Uˣ →* Uˣ).range) ≤ n →
        (∀ ω, Finite (TruncatedWittVector p (len ω) U ⧸ aswSubgroup p (len ω) U)) →
        (∀ ω, Nat.card (TruncatedWittVector p (len ω) U ⧸ aswSubgroup p (len ω) U) ≤ n) →
        ∀ T : L, T ∉ S → ∃ q ∈ Λ, (∀ i, q.1 * T + q.2 - a i ≠ 0) ∧
          (∀ k, ∃ y : U, y ^ b k = algebraMap L U (∏ i, (q.1 * T + q.2 - a i) ^ c k i)) ∧
          ∀ ω, WittVector.truncate (len ω)
            ((⇑(WittVector.verschiebung : WittVector p U →+ WittVector p U))^[sh ω]
              (WittVector.teichmuller p
                (algebraMap L U (α ω / (q.1 * T + q.2 - a (pole ω)) ^ pw ω))))
            ∈ aswSubgroup p (len ω) U := by
  classical
  let d := Finset.univ.sup (fun ω => pw ω * p ^ len ω)
  let N := max n (n ^ Fintype.card Ω)
  obtain ⟨Λ, S, hΛ, hs⟩ := classTerms p hm a d N
  let affine := fun q : L × L => (q.2⁻¹, q.1 / q.2)
  refine ⟨Λ.image affine, S, ?_, ?_⟩
  · intro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact inv_ne_zero (hΛ r hr)
  intro U _ _ _ K _ b c _ hb hfin hcard hfin' hcard' T hT
  let Q := fun r => Uˣ ⧸ (powMonoidHom (b r) : Uˣ →* Uˣ).range
  let π := fun r => QuotientGroup.mk' (powMonoidHom (b r) : Uˣ →* Uˣ).range
  let : ∀ r, Fintype (Q r) := fun r => @Fintype.ofFinite _ (hfin r)
  have hκ : Fintype.card (∀ r, Q r) ≤ N := by
    apply le_trans _ (le_max_left _ _)
    rw [Fintype.card_pi]
    simpa only [Q, Nat.card_eq_fintype_card] using hcard
  let A := fun ω => TruncatedWittVector p (len ω) U ⧸ aswSubgroup p (len ω) U
  let ρ := fun ω => QuotientAddGroup.mk' (aswSubgroup p (len ω) U)
  let : ∀ ω, Fintype (A ω) := fun ω => @Fintype.ofFinite _ (hfin' ω)
  have ha : ∏ ω, Fintype.card (A ω) ≤ N := by
    apply le_trans _ (le_max_right _ _)
    calc
      _ ≤ ∏ _ : Ω, n := Finset.prod_le_prod (fun ω _ => by
        simpa only [A, Nat.card_eq_fintype_card] using hcard' ω)
      _ = n ^ Fintype.card Ω := by simp
  let unit := fun t : L => if ht : t ≠ 0 then
    Units.map (algebraMap L U).toMonoidHom (Units.mk0 t ht) else 1
  have hu (t : L) (ht : t ≠ 0) : (unit t : U) = algebraMap L U t := by simp [unit, ht]
  obtain ⟨q, hq, hgood⟩ := hs _ hκ (fun t r => π r (unit t)) U (fun _ => Ω)
    (fun _ => len) (fun _ ω => ⟨sh ω, hsh ω⟩) (fun _ => pw) (fun _ ω => algebraMap L U (α ω))
    (fun _ => A) (fun _ => ρ) (fun _ => ha) (fun _ => hpw)
    (fun _ ω => Finset.le_sup (f := fun ω => pw ω * p ^ len ω) (Finset.mem_univ ω)) T hT
  have hq' := hΛ q hq
  let x := fun i => unit (T + q.1 - q.2 * a i) / unit q.2
  have hx (i : Fin m) : (x i : U) = algebraMap L U ((T + q.1) / q.2 - a i) := by
    rw [show (T + q.1) / q.2 - a i = (T + q.1 - q.2 * a i) / q.2 by field_simp, map_div₀]
    simp [x, hu _ (hgood i).1, hu _ hq']
  refine ⟨affine q, Finset.mem_image_of_mem _ hq, ?_⟩
  have heq : (affine q).1 * T + (affine q).2 = (T + q.1) / q.2 := by
    simp [affine, add_mul, div_eq_mul_inv, mul_comm]
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · intro i he
    exact (x i).ne_zero (by rw [hx, he, map_zero])
  · intro r
    let i₀ : Fin m := ⟨0, hm⟩
    have hπ (i : Fin m) : π r (x i) = π r (x i₀) := by
      unfold x
      rw [map_div, map_div, show π r (unit (T + q.1 - q.2 * a i)) =
        π r (unit (T + q.1 - q.2 * a i₀)) from
          congrFun ((hgood i).2.1.trans (hgood i₀).2.1.symm) r]
    obtain ⟨y, hy⟩ := kummerProduct i₀ (b r) (c r) (hb r) x hπ
    refine ⟨y, ?_⟩
    rw [hy, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, hx]
  · intro ω
    have hw := (hgood (pole ω)).2.2 ω
    have hterm (u : L) : algebraMap L U (α ω / u ^ pw ω) =
        algebraMap L U (α ω) * (algebraMap L U (1 / u)) ^ pw ω := by
      simp [div_eq_mul_inv, inv_pow]
    rw [hterm]
    exact (QuotientAddGroup.eq_zero_iff (N := aswSubgroup p (len ω) U) _).mp hw

end LarsenRank
