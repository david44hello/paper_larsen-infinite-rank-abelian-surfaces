-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Basic
public import LarsenRank.Defs

/-!
# A Hales–Jewett argument for simultaneous mixed-difference constraints

In a coloring of pairs (tuple, direction), give one coordinate of the direction the
value one. Hales–Jewett on the remaining coordinates supplies an affine box of
constant color. Its free directions all have zero in the distinguished coordinate.
The color chooses which entry of the tuple to shift before recursing inside the box.
-/

@[expose] public section
namespace LarsenRank

/-- A constant on a punctured cube of dimension above the degree extends
to the missing vertex, even when the target has torsion. -/
theorem lemma_4_2_cube_proof {V C ι : Type} [AddCommMonoid V] [AddCommGroup C] (v : ι → V) (d : ℕ)
    (f : V → C) (hd : Deg d f) (s : Finset ι) (hs : d < s.card) (b : C)
    (hc : ∀ t ⊆ s, t.Nonempty → f (∑ a ∈ t, v a) = b) : f 0 = b := by
  classical
  induction d generalizing f s b with
  | zero =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hs
    have h₁ := hc {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _)
    have h₂ := sub_eq_zero.mp ((show ∀ x h, f (x + h) - f x = 0 from hd) 0 (v a))
    simpa [← show f 0 = f (v a) by simpa using h₂.symm] using h₁
  | succ d ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hs)
    have h₁ : f (v a) = b := by
      simpa using hc {a} (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty _)
    have h₂ : d < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
    have h₃ : f (0 + v a) - f 0 = 0 := by
      apply ih _ (hd (v a)) _ h₂ 0
      intro t ht ht'
      have hat : a ∉ t := fun h => Finset.notMem_erase _ _ (ht h)
      have hts := ht.trans (Finset.erase_subset _ _)
      change f ((∑ j ∈ t, v j) + v a) - f (∑ j ∈ t, v j) = 0
      rw [add_comm, ← Finset.sum_insert hat, hc _ (Finset.insert_subset ha hts)
        (Finset.insert_nonempty _ _), hc t hts ht', sub_self]
    simpa [h₁] using (sub_eq_zero.mp h₃).symm



open Combinatorics

variable {K I J T A B V : Type*} [Field K] [DecidableEq I]

/-- Direction in one coordinate of the tuple. -/
private def poke [Zero V] (i : I) (h : V) : I → V := fun j => if j = i then h else 0

/-- Fill the variable blocks of a combinatorial subspace, using zero for
the extra prefix coordinates and every fixed letter. -/
private def fill (K : Type*) [Field K] (R : Type*) (l : Combinatorics.Subspace J A T) :
    (J → K) →ₗ[K] (R ⊕ T → K) where
  toFun f := Sum.elim 0 (fun t => (l.idxFun t).elim (fun _ => 0) f)
  map_add' f g := by
    ext (r | t)
    · simp
    · cases eq : l.idxFun t <;> simp [eq]
  map_smul' c f := by
    ext (r | t)
    · simp
    · cases eq : l.idxFun t <;> simp [eq]

private theorem fill_inj (K : Type*) [Field K] (R : Type*) (l : Combinatorics.Subspace J A T) :
    Function.Injective (fill K R l) := by
  intro f g h
  funext j
  obtain ⟨t, ht⟩ := l.proper j
  simpa [fill, ht] using congrFun h (Sum.inr t)

private theorem boxStep (K I B J : Type) [Field K] [Finite K] [Finite I] [Finite B] [Finite J] :
    ∃ (R : Type) (_ : Fintype R),
      ∀ C : (I → R → K) → (R → K) → B,
        ∃ (x : I → R → K) (h : R → K) (e : (J → K) →ₗ[K] (R → K)) (b : B),
          Function.Injective e ∧ (∀ g, h + e g ≠ 0) ∧
          ∀ (y : I → J → K) g, C (x + e ∘ y) (h + e g) = b := by
  obtain ⟨T, _, hT⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension ((I → K) × K) B J
  refine ⟨Unit ⊕ T, inferInstance, ?_⟩
  intro C
  let X := fun (u : T → (I → K) × K) i => Sum.elim (0 : Unit → K) (fun t => (u t).1 i)
  let H := fun (u : T → (I → K) × K) => Sum.elim (fun _ : Unit => (1 : K)) (fun t => (u t).2)
  obtain ⟨l, b, hc⟩ := hT (fun u => C (X u) (H u))
  refine ⟨X (l 0), H (l 0), fill K Unit l, b, fill_inj K Unit l, ?_, ?_⟩
  · intro g eq
    exact (one_ne_zero : (1 : K) ≠ 0) (by simpa [H, fill] using congrFun eq (Sum.inl ()))
  intro y g
  let z := fun j => ((fun i => y i j), g j)
  have hx : X (l 0) + fill K Unit l ∘ y = X (l z) := by
    ext i (u | t)
    · simp [X, fill]
    · cases eq : l.idxFun t <;> simp [X, fill, z, Combinatorics.Subspace.apply_def, eq]
  have hh : H (l 0) + fill K Unit l g = H (l z) := by
    ext (u | t)
    · simp [H, fill]
    · cases eq : l.idxFun t <;> simp [H, fill, z, Combinatorics.Subspace.apply_def, eq]
  rw [hx, hh]
  exact hc z

/-- Along a nonempty subset sum, a color selected by one of the indices
is seen at the corresponding shift from a *single* final tuple. -/
private theorem paths (K I B : Type) [Field K] [Finite K] [Finite I] [DecidableEq I]
    [Finite B] (idx : B → I) (n : ℕ) :
    ∃ (J : Type) (_ : Fintype J), ∀ C : (I → J → K) → (J → K) → B,
      ∃ (w : I → J → K) (v : ℕ → J → K) (b : ℕ → B),
        ∀ s ⊆ Finset.range n, s.Nonempty →
          (∑ j ∈ s, v j) ≠ 0 ∧
          ∃ j ∈ s, C (w + poke (idx (b j)) (∑ t ∈ s, v t)) (∑ t ∈ s, v t) = b j := by
  classical
  induction n with
  | zero =>
    refine ⟨Empty, inferInstance, fun C => ⟨0, 0, fun _ => C 0 0, ?_⟩⟩
    intro s hs hne
    exact False.elim (hne.ne_empty (by simpa using hs))
  | succ n ih =>
    obtain ⟨J, _, hJ⟩ := ih
    obtain ⟨R, _, hR⟩ := boxStep K I B J
    refine ⟨R, inferInstance, ?_⟩
    intro C
    obtain ⟨x, h, e, c, he, hnz, hmono⟩ := hR C
    let base := x - poke (idx c) h
    obtain ⟨w, v, b, hp⟩ := hJ (fun y g => C (base + e ∘ y) (e g))
    let u := Function.update (e ∘ v) n h
    let a := Function.update b n c
    refine ⟨base + e ∘ w, u, a, ?_⟩
    have hsum : ∀ s ⊆ Finset.range n, ∑ j ∈ s, u j = e (∑ j ∈ s, v j) := by
      intro s hs
      rw [map_sum]
      exact Finset.sum_congr rfl fun j hj => by
        simp [u, (Finset.mem_range.mp (hs hj)).ne]
    intro s hs hne
    rw [Finset.range_add_one] at hs
    by_cases hns : n ∈ s
    · have hsub : s.erase n ⊆ Finset.range n := by
        intro j hj
        exact (Finset.mem_insert.mp (hs (Finset.mem_of_mem_erase hj))).resolve_left
          (Finset.ne_of_mem_erase hj)
      rw [← Finset.add_sum_erase s u hns, hsum _ hsub, show u n = h by simp [u]]
      refine ⟨hnz _, n, hns, ?_⟩
      rw [show a n = c by simp [a]]
      let g := ∑ j ∈ s.erase n, v j
      have hx : base + e ∘ w + poke (idx c) (h + e g) = x + e ∘ (w + poke (idx c) g) := by
        funext i
        by_cases hi : i = idx c <;> simp [base, poke, hi]
        abel
      rw [hx]
      exact hmono _ _
    · have hsub : s ⊆ Finset.range n := by
        intro j hj
        exact (Finset.mem_insert.mp (hs hj)).resolve_left (by rintro rfl; contradiction)
      rw [hsum _ hsub]
      obtain ⟨hn, j, hj, hc⟩ := hp s hsub hne
      refine ⟨fun hz => hn (he (by rw [hz, map_zero])), j, hj, ?_⟩
      rw [show a j = b j by simp [a, (Finset.mem_range.mp (hsub hj)).ne]]
      let g := ∑ t ∈ s, v t
      have hx : base + e ∘ w + poke (idx (b j)) (e g) =
          base + e ∘ (w + poke (idx (b j)) g) := by
        funext i
        by_cases hi : i = idx (b j) <;> simp [poke, hi]
        abel
      rw [hx]
      exact hc

/-- Once the tame color is constant, the wild constraints have a common
nonzero direction. The ambient dimension is chosen before the groups and maps. -/
private theorem wildHit (K I : Type) [Field K] [Finite K] [Finite I] [Nonempty I]
    [DecidableEq I] (r d : ℕ) :
    ∃ (J : Type) (_ : Fintype J),
      ∀ (A : I → Type) [∀ i, AddCommGroup (A i)] (_ : ∀ i, A i ↪ Fin r)
        (P : ∀ i : I, (I → J → K) → (J → K) → A i),
      (∀ i w, P i w 0 = 0) → (∀ i w, Deg d (P i w)) →
      ∃ (x : I → J → K) (h : J → K), h ≠ 0 ∧ ∀ i, P i (x - poke i h) h = 0 := by
  classical
  let := Fintype.ofFinite I
  let n := Fintype.card (I × Fin r) * d + 1
  obtain ⟨J, _, hJ⟩ := paths K I (I × Fin r) Prod.fst n
  refine ⟨J, inferInstance, ?_⟩
  intro A inst enc P hzero hdeg
  by_contra! hbad
  have badChoice : ∀ x h, ∃ i, h ≠ 0 → P i (x - poke i h) h ≠ 0 := by
    intro x h
    by_cases hh : h = 0
    · exact ⟨Classical.arbitrary I, fun hn => (hn hh).elim⟩
    obtain ⟨i, hi⟩ := hbad x h hh
    exact ⟨i, fun _ => hi⟩
  choose bad badVal using badChoice
  let col := fun x h => (bad x h, enc (bad x h) (P (bad x h) (x - poke (bad x h) h) h))
  obtain ⟨w, v, b, hp⟩ := hJ col
  obtain ⟨⟨i, z⟩, _, hs⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.range n) (t := Finset.univ) (f := b) (n := d)
    (fun j _ => Finset.mem_univ (b j)) (by simp [n])
  let s := (Finset.range n).filter (fun j => b j = (i, z))
  have hs' : d < s.card := hs
  have hne : s.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hs')
  have info : ∀ t ⊆ s, t.Nonempty →
      enc i (P i w (∑ j ∈ t, v j)) = z ∧ P i w (∑ j ∈ t, v j) ≠ 0 := by
    intro t ht ht'
    obtain ⟨hnz, j, hj, hcol⟩ := hp t (ht.trans (Finset.filter_subset _ _)) ht'
    rw [(Finset.mem_filter.mp (ht hj)).2] at hcol
    let g := ∑ k ∈ t, v k
    let x := w + poke i g
    have first : bad x g = i := congrArg Prod.fst hcol
    have second : enc (bad x g) (P (bad x g) (x - poke (bad x g) g) g) = z :=
      congrArg Prod.snd hcol
    have nz := badVal x g hnz
    rw [first] at second nz
    simpa [x, g] using And.intro second nz
  have hsinfo := info s (Finset.Subset.refl _) hne
  have hmissing : P i w 0 = P i w (∑ k ∈ s, v k) := by
    apply lemma_4_2_cube_proof v d (P i w) (hdeg i w) s hs'
    intro t ht ht'
    exact (enc i).injective ((info t ht ht').1.trans hsinfo.1.symm)
  exact hsinfo.2 (hmissing.symm.trans (hzero i w))

private theorem prefixIndependent [Fintype I] {U : Type*}
    (u : I → U) (x : I → U → K) (h : U → K)
    (hx : ∀ i j, x i (u j) = if i = j then 1 else 0)
    (hu : ∀ j, h (u j) = 0) (hh : h ≠ 0) :
    LinearIndependent K (Sum.elim x (fun _ : Unit => h)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fintype.sum_sum_type] at ha
  simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique] at ha
  have hz : ∀ j, a (Sum.inl j) = 0 := by
    intro j
    simpa [Finset.sum_apply, hx, hu] using congrFun ha (u j)
  rintro (j | ⟨⟩)
  · exact hz j
  · simpa [hz, smul_eq_zero, hh] using ha

private theorem tameBox (K I J : Type) [Field K] [Finite K] [Fintype I] [Nonempty I]
    [DecidableEq I] [Finite J] (r : ℕ) :
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → ∀ χ : (I → Fin N → K) → Fin r,
    ∃ (X : (I → J → K) → I → Fin N → K) (e : (J → K) →ₗ[K] (Fin N → K)),
      (∀ x h, h ≠ 0 → LinearIndependent K (Sum.elim (X x) (fun _ : Unit => e h))) ∧
      (∀ x i h, X (x - poke i h) = X x - Pi.single i (e h)) ∧
      ∀ x y, χ (X x) = χ (X y) := by
  classical
  obtain ⟨T, _, hT⟩ := Combinatorics.Subspace.exists_mono_in_high_dimension (I → K) (Fin r) J
  refine ⟨Fintype.card (I ⊕ T), ?_⟩
  intro N hN χ
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le
    (α := I ⊕ T) (β := Fin N) (by simpa using hN)
  let ρ := Function.invFun u
  have hu : ∀ i, ρ (u i) = i := Function.leftInverse_invFun u.injective
  let lift : (I ⊕ T → K) →ₗ[K] (Fin N → K) :=
    { toFun := (fun f => f ∘ ρ)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hlift : Function.Injective lift := by
    intro f g h
    funext i
    simpa [lift, hu] using congrFun h (u i)
  let Y := fun (z : T → I → K) (i : I) =>
    lift (Sum.elim (fun j => if i = j then 1 else 0) (fun t => z t i))
  obtain ⟨l, b, hc⟩ := hT (χ ∘ Y)
  let X := fun (x : I → J → K) => Y (l (fun j i => x i j))
  let e := lift.comp (fill K I l)
  refine ⟨X, e, ?_, ?_, fun x y => (hc _).trans (hc _).symm⟩
  · intro x h hh
    apply prefixIndependent (fun i => u (Sum.inl i))
    · intro i j
      simp [X, Y, lift, hu]
    · intro j
      simp [e, lift, fill, hu]
    · intro he
      apply hh
      exact (hlift.comp (fill_inj K I l)) (by simpa [e] using he)
  · intro x i h
    funext j a
    by_cases hij : j = i
    · subst j
      cases eq : ρ a with
      | inl k => simp [X, Y, e, lift, fill, eq]
      | inr t =>
        cases ht : l.idxFun t <;>
          simp [X, Y, e, lift, fill, eq, ht, Combinatorics.Subspace.apply_def, poke]
    · simp [Pi.single_eq_of_ne hij, X, Y, lift]
      cases eq : ρ a with
      | inl k => rfl
      | inr t =>
        cases ht : l.idxFun t <;>
          simp [Combinatorics.Subspace.apply_def, ht, poke, hij]

private theorem degComp {U W D : Type*} [AddCommGroup U] [AddCommGroup W] [AddCommGroup D]
    (e : U →+ W) {d : ℕ} {f : W → D} (hf : Deg d f) : Deg d (f ∘ e) := by
  induction d generalizing f with
  | zero =>
    intro x h
    simpa using hf (e x) (e h)
  | succ d ih =>
    intro h
    simpa [Function.comp_def] using ih (hf (e h))

/-- Simultaneous tame and wild specialization, Lemma 4.2. -/
private theorem simultaneous (K I : Type) [Field K] [Finite K] [Finite I] [Nonempty I]
    [DecidableEq I] (r d : ℕ) :
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N →
      ∀ (A : I → Type) [∀ i, AddCommGroup (A i)] (_ : ∀ i, A i ↪ Fin r)
        (χ : (I → Fin N → K) → Fin r)
        (P : ∀ i : I, (I → Fin N → K) → (Fin N → K) → A i),
      (∀ i w, P i w 0 = 0) → (∀ i w, Deg d (P i w)) →
      ∃ (x : I → Fin N → K) (h : Fin N → K),
      LinearIndependent K (Sum.elim x (fun _ : Unit => h)) ∧
      ∀ i, χ (x - Pi.single i h) = χ x ∧ P i (x - Pi.single i h) h = 0 := by
  let := Fintype.ofFinite I
  obtain ⟨J, _, hJ⟩ := wildHit K I r d
  obtain ⟨N₀, hN₀⟩ := tameBox K I J r
  refine ⟨N₀, ?_⟩
  intro N hN A inst enc χ P hzero hdeg
  obtain ⟨X, e, hli, hshift, hχ⟩ := hN₀ N hN χ
  obtain ⟨x, h, hn, hit⟩ := hJ A enc (fun i w => P i (X w) ∘ e)
    (by simp [hzero]) (fun i w => degComp e.toAddMonoidHom (hdeg i (X w)))
  refine ⟨X x, e h, hli x h hn, ?_⟩
  intro i
  rw [← hshift]
  exact ⟨hχ _ _, hit i⟩

theorem lemma_4_2_proof (p : ℕ) [Fact p.Prime] (m d n : ℕ) (hm : 1 ≤ m) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ (κ : Type) [Fintype κ], Fintype.card κ ≤ n →
      ∀ (χ : (Fin m → Fin N → ZMod p) → κ) (C : Fin m → Type) [∀ i, AddCommGroup (C i)]
        [∀ i, Fintype (C i)], (∀ i, Fintype.card (C i) ≤ n) →
      ∀ P : (i : Fin m) → (Fin m → Fin N → ZMod p) → (Fin N → ZMod p) → C i,
        (∀ i w, P i w 0 = 0) → (∀ i w, Deg d (P i w)) →
        ∃ (x : Fin m → Fin N → ZMod p) (h : Fin N → ZMod p),
          LinearIndependent (ZMod p) (Fin.snoc (α := fun _ => Fin N → ZMod p) x h) ∧
          ∀ i, χ (x - Pi.single i h) = χ x ∧ P i (x - Pi.single i h) h = 0 := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨N₀, hex⟩ := simultaneous (ZMod p) (Fin m) n d
  refine ⟨N₀, ?_⟩
  intro N hN κ instκ hk χ C instA instC hC P hzero hdeg
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin n) (by simpa using hk)
  have enc : ∀ i, Nonempty (C i ↪ Fin n) :=
    fun i => Function.Embedding.nonempty_of_card_le (by simpa using hC i)
  obtain ⟨x, h, hl, hh⟩ :=
    hex N hN C (fun i => Classical.choice (enc i)) (e ∘ χ) P hzero hdeg
  refine ⟨x, h, ?_, fun i => ⟨e.injective (hh i).1, (hh i).2⟩⟩
  let u : Fin (m+1) → Fin m ⊕ Unit :=
    Fin.snoc (α := fun _ => Fin m ⊕ Unit) Sum.inl (Sum.inr ())
  have hu : Function.Injective u := by
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases <;> simp [u]
  have he : Fin.snoc (α := fun _ => Fin N → ZMod p) x h =
      Sum.elim x (fun _ : Unit => h) ∘ u := by
    funext i
    cases i using Fin.lastCases <;> simp [u]
  rw [he]
  exact hl.comp u hu

end LarsenRank
