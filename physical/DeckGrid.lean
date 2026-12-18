import DeckPlan
import WindowTable
import Mathlib.Algebra.Group.Fin.Basic

/-!
Allocation of finite site families for the deck. The only size cost is
the sum of the ordinary and marker blocks. Unused sites stay untouched.
A bijection of row tags with the residue group gives a total decoder.
-/
namespace Tickets.Deck
open Finset LocalFlags Reversal Reversal.Walk
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} [Fintype X] [Fintype β] [Fintype S]
  [Nonempty β] [Nonempty S]

namespace Space

structure Prepared {A : Deck rank r} [AddCommGroup H]
    (B : Space A X β S H K) (b m w : ℕ) (ℓ : Fin r → ℤ) : Prop where
  rows : ∀ i, (B.row i).card = b
  marks : ∀ i, (B.mark i).card = m
  onto : ∀ j, Function.Surjective (B.encode j)
  width : B.span = w
  level : B.level = ℓ
  ordered : B.table.Ordered
  balanced : B.table.Balanced
  terminal : B.table.Terminal
  coherent : B.experiment.Coherent Subtype.val
  ranked : B.experiment.Ranked w ℓ

theorem grid [Fintype H] [AddCommGroup H] (A : Deck rank r)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1) (hk : 0 < K)
    (b m w : ℕ) (ℓ : Fin r → ℤ)
    (names : Fintype.card H = Fintype.card β * (A.D * Fintype.card S))
    (room : Fintype.card β * b + r * Fintype.card H * m ≤ Fintype.card X) :
    ∃ B : Space A X β S H K, B.Prepared b m w ℓ := by
  let Y := (β × Fin b) ⊕ ((Fin r × H) × Fin m)
  have fits : Fintype.card Y ≤ Fintype.card X := by
    simpa only [Y,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] using room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le fits
  let enc : β × (Fin A.D × S) ≃ H :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,names])
  let row (i : β) := univ.image (fun j : Fin b => e (.inl (i,j)))
  let mark (i : Fin r × H) := univ.image (fun j : Fin m => e (.inr (i,j)))
  have apart : ∀ i j, i ≠ j → Disjoint (row i) (row j) := by
    intro i j ne
    rw [disjoint_left]
    intro x hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,eq⟩ := mem_image.mp hj
    exact ne (congrArg Prod.fst (Sum.inl.inj (e.injective eq.symm)))
  have separate : ∀ i j, i ≠ j → Disjoint (mark i) (mark j) := by
    intro i j ne
    rw [disjoint_left]
    intro x hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,eq⟩ := mem_image.mp hj
    exact ne (congrArg Prod.fst (Sum.inr.inj (e.injective eq.symm)))
  have free : ∀ i j, Disjoint (row i) (mark j) := by
    intro i j
    rw [disjoint_left]
    intro x hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,eq⟩ := mem_image.mp hj
    cases e.injective eq
  obtain ⟨T,ord,bal,term⟩ := BandSampler.window_table S X
  let B : Space A X β S H K :=
    ⟨hk,row,mark,apart,separate,free,w,ℓ,fun _ => enc.toEmbedding,T⟩
  refine ⟨B,?_,?_,fun _ => enc.surjective,rfl,rfl,ord,bal,term,B.coherent,B.ranked step⟩
  · intro i
    change (row i).card = b
    unfold row
    rw [card_image_of_injective,card_univ,Fintype.card_fin]
    exact fun a c h => congrArg Prod.snd (Sum.inl.inj (e.injective h))
  intro i
  change (mark i).card = m
  unfold mark
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  exact fun a c h => congrArg Prod.snd (Sum.inr.inj (e.injective h))

#print axioms grid
end Space

theorem grid_of_tests [BoundedOrder P] [Nontrivial P]
    (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) (pass : Tests (fun x => (rank x:ℝ)) r) :
    ∃ A : Deck rank r, ∀ (X β S : Type) [Fintype X] [Fintype β] [Fintype S]
      [Nonempty β] [Nonempty S] (K : ℕ), 0 < K →
      ∀ (b m w : ℕ) (ℓ : Fin r → ℤ),
        Fintype.card β * b + r * (Fintype.card β * (A.D * Fintype.card S)) * m ≤ Fintype.card X →
        ∃ (H : Type) (_hf : Fintype H) (_hg : AddCommGroup H),
          Fintype.card H = Fintype.card β * (A.D * Fintype.card S) ∧
          ∃ B : Space A X β S H K, B.Prepared b m w ℓ := by
  obtain ⟨A⟩ := (deck_iff rank step hr).mp pass
  refine ⟨A,?_⟩
  intro X β S _ _ _ _ _ K hk b m w ℓ room
  let n := Fintype.card β * (A.D * Fintype.card S)
  have : NeZero n := ⟨(Nat.mul_pos Fintype.card_pos (Nat.mul_pos A.pos Fintype.card_pos)).ne'⟩
  refine ⟨Fin n,inferInstance,inferInstance,Fintype.card_fin _,?_⟩
  exact Space.grid A step hk b m w ℓ (Fintype.card_fin _) (by rw [Fintype.card_fin]; exact room)

#print axioms grid_of_tests
end
end Tickets.Deck
