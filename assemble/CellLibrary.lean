import Coherent

/-!
Use a label for each cell. A coordinate of the label code is a count
of visits to a group of marker rows. Positive and negative visits can
be placed in separate coordinates. Only the numbers of visits have to
be common to all realizations. The groups themselves may depend on the
skeleton. A strict increase in a sum forces an increase in one row.
-/
namespace Reversal
open Finset Dasef.Joint
open scoped Classical
noncomputable section

variable {Z I X V Y C J : Type} [DecidableEq X] {s K L : ℕ}

theorem stock_after {T : Finset X} {m : ℕ} (e : Fin m ↪ ↥T) (a : ℕ) :
    T.card ≤ (remaining e a).card + a := by
  let B := univ.filter (fun j : Fin m => j.val < a)
  have small : B.card ≤ a := by
    rw [← card_range a]
    exact card_le_card_of_injOn Fin.val (fun _ h => mem_range.mpr (mem_filter.mp h).2)
      Fin.val_injective.injOn
  have sub : T ⊆ remaining e a ∪ B.image (fun j => (e j).val) := by
    intro x hx
    by_cases h : ∀ j : Fin m, j.val < a → (e j).val ≠ x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    push Not at h
    obtain ⟨j,hj,equal⟩ := h
    exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ j,hj⟩,equal⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans small) _))

variable (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)
    (label : V → C) (code : C → J → ℕ) (group : Z → J → Finset I)

theorem group_ahead
    (limit : ∀ c j, code c j ≤ K)
    (profile : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∑ i ∈ group z j, (A v z).time i = code (label v) j)
    (stock : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∀ i ∈ group z j, K + L ≤ (S z i).card)
    {u v : V} {j : J} (less : code (label u) j < code (label v) j) :
    ahead S (A u) (A v) K L := by
  rintro z ⟨ω,hu,hv⟩
  have changed : ∃ i ∈ group z j, (A u z).time i < (A v z).time i := by
    by_contra no
    push Not at no
    have le := sum_le_sum no
    rw [profile z ω v hv j,profile z ω u hu j] at le
    exact less.not_ge le
  obtain ⟨i,hi,inc⟩ := changed
  have steps : (A v z).time i ≤ K := by
    have le := single_le_sum (f:=(A v z).time) (fun _ _ => Nat.zero_le _) hi
    rw [profile z ω v hv j] at le
    exact le.trans (limit _ _)
  have enough := stock z ω u hu j i hi
  have remain := stock_after (ω i) ((A u z).time i)
  rw [hu.2 i] at remain
  exact ⟨i,inc,by omega,by omega,by omega⟩

variable (unique : ∀ z (ω : MarkerDraw (S z)) u v,
  (A u z).hit ω → (A v z).hit ω → label u = label v → u = v)

include unique in
theorem cell_pairs (inj : Function.Injective code) (limit : ∀ c j, code c j ≤ K)
    (profile : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∑ i ∈ group z j, (A v z).time i = code (label v) j)
    (stock : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∀ i ∈ group z j, K + L ≤ (S z i).card) :
    ∀ u v, u ≠ v → ahead S (A u) (A v) K L ∨ ahead S (A v) (A u) K L := by
  intro u v ne
  by_cases eq : label u = label v
  · left
    rintro z ⟨ω,hu,hv⟩
    exact (ne (unique z ω u v hu hv eq)).elim
  have diff : ∃ j, code (label u) j ≠ code (label v) j := by
    by_contra no
    push Not at no
    exact eq (inj (funext no))
  obtain ⟨j,neq⟩ := diff
  rcases lt_or_gt_of_ne neq with h|h
  · exact Or.inl (group_ahead S A label code group limit profile stock h)
  exact Or.inr (group_ahead S A label code group limit profile stock h)

variable [Fintype V] [Fintype C]

include unique in
theorem cell_cap (few : Fintype.card C ≤ s) (z : Z) (ω : MarkerDraw (S z)) :
    (univ.filter (fun v => (A v z).hit ω)).card ≤ s := by
  have sub : Set.InjOn label (↑(univ.filter (fun v => (A v z).hit ω)) : Set V) :=
    fun u hu v hv => unique z ω u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  rw [← card_image_iff.mpr sub]
  exact (card_le_univ _).trans few

variable [Fintype Z] [Fintype I] [DecidableEq I] [PartialOrder Y] {r : ℕ} {ε κ D : ℝ}

/-- Reduce realization of a simultaneous library to the marginal bound,
cell visit counts, stock and the two order comparisons. -/
theorem cell_library (rounds : Rounds s ε κ)
    (P : Z → ℝ) (S : Z → I → Finset X) (A : V → Z → MarkerEvent I X)
    (tile : V → Finset (Fin r → Y))
    (nn : ∀ z, 0 ≤ P z) (tot : ∑ z, P z ≤ 1) (hd : 0 < D)
    (marginal : ∀ v, 1/D ≤ markerMass P S (fun z ω => (A v z).hit ω))
    (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (label : V → C) (code : C → J → ℕ) (group : Z → J → Finset I)
    (few : Fintype.card C ≤ s) (inj : Function.Injective code) (limit : ∀ c j, code c j ≤ K)
    (unique : ∀ z (ω : MarkerDraw (S z)) u v,
      (A u z).hit ω → (A v z).hit ω → label u = label v → u = v)
    (profile : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∑ i ∈ group z j, (A v z).time i = code (label v) j)
    (stock : ∀ z (ω : MarkerDraw (S z)) v, (A v z).hit ω →
      ∀ j, ∀ i ∈ group z j, K + L ≤ (S z i).card)
    (nested : ∀ z (ω : MarkerDraw (S z)) u v, (A u z).hit ω → (A v z).hit ω →
      ∀ f ∈ tile u, ∀ g ∈ tile v, ∀ j, f j ≤ g j ∨ g j ≤ f j)
    (ordered : ∀ z (ω : MarkerDraw (S z)) u v, (A u z).hit ω → (A v z).hit ω →
      ∀ f ∈ tile u, ∀ g ∈ tile v, ∀ j k, j < k → f j ≤ g k) :
    ∃ F : Finset (Finset Y), (F.card : ℝ) ≤ (1+ε)*D ∧
      (∀ C ∈ F, whole C) ∧ ∀ v, ∃ C ∈ F, serves C (tile v) :=
  library_at rounds P S A tile nn tot hd marginal hl small
    (cell_pairs S A label code group unique inj limit profile stock)
    (cell_cap S A label unique few)
    (fun z ω => coherent tile (fun v => (A v z).hit ω) (nested z ω) (ordered z ω))

#print axioms stock_after
#print axioms group_ahead
#print axioms cell_pairs
#print axioms cell_cap
#print axioms cell_library
end
end Reversal
