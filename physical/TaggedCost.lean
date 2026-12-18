import Tagged
import Repair

/-! The comparison cost is the smallest actual library of tagged
chains. It covers every word, including a repeated observation.
Forgetting cut labels gives an ordinary strict-flag cover. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {P X : Type} [PartialOrder P] {r : ℕ}

def supports (R : (X → W r P) → Prop) (F : Finset (Finset (X → Fin r × P))) :=
  (∀ C ∈ F, Chain C) ∧ ∀ z, R z → ∃ C ∈ F, ∀ j, tagged z j ∈ C

def amount (R : (X → W r P) → Prop) : ℕ :=
  sInf {n : ℕ | ∃ F, supports R F ∧ F.card = n}

def allCost (P X : Type) [PartialOrder P] (r : ℕ) : ℕ :=
  amount (fun _ : X → W r P => True)

theorem supports.bound {R : (X → W r P) → Prop} {F} (h : supports R F) :
    amount R ≤ F.card := Nat.sInf_le ⟨F,h,rfl⟩

variable [Fintype P] [Fintype X]

theorem realize (R : (X → W r P) → Prop) :
    ∃ F, supports R F ∧ F.card = amount R := by
  let piece (y : X → W r P) := univ.image (tagged y)
  let F := univ.image piece
  have valid : supports R F := by
    constructor
    · intro C hC f hf g hg
      obtain ⟨z,_,rfl⟩ := mem_image.mp hC
      obtain ⟨i,_,rfl⟩ := mem_image.mp hf
      obtain ⟨j,_,rfl⟩ := mem_image.mp hg
      rcases le_total i j with h|h
      · exact Or.inl (fun x => ⟨h,(z x).property h⟩)
      exact Or.inr (fun x => ⟨h,(z x).property h⟩)
    exact fun z _ => ⟨piece z,mem_image_of_mem piece (mem_univ z),
      fun j => mem_image_of_mem _ (mem_univ j)⟩
  exact Nat.sInf_mem (s := {n : ℕ | ∃ U, supports R U ∧ U.card = n}) ⟨F.card,F,valid,rfl⟩

theorem untag (P X : Type) [PartialOrder P] [Fintype P] [Fintype X] (r : ℕ) :
    History.minimum r (X → P) ≤ allCost P X r := by
  obtain ⟨F,h,size⟩ := realize (fun _ : X → W r P => True)
  obtain ⟨U,le,valid⟩ := forget_tagged F h.1 (fun z => h.2 z trivial)
  exact (History.minimum_le valid).trans (le.trans_eq size)

#print axioms supports.bound
#print axioms realize
#print axioms untag
end
end Tickets.Deck.Space
