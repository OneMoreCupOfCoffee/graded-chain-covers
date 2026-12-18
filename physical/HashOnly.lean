import RowSalt
import DeckAnchor

/-! A collision depends only on marker letters, even though the
criterion that decides eligibility reads the whole word. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords Dasef.Joint
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K L b m w : ℕ} {A : Deck rank r}
  [Fintype X] [Fintype S] [Fintype H]
  [Nonempty β] [Nonempty S] [AddCommGroup H]
  {B : Space A X β S H K} {ℓ : Fin r → ℤ} {ε e κ : ℝ}

def fixed (B : Space A X β S H K) (x : X) := ∃ i, x ∈ B.mark i
abbrev Marked (B : Space A X β S H K) := {x : X // B.fixed x}
abbrev Rest (B : Space A X β S H K) := {x : X // ¬B.fixed x}

def splitSites (B : Space A X β S H K) : X ≃ B.Marked ⊕ B.Rest :=
  (Equiv.sumCompl B.fixed).symm

theorem Prepared.marked_size (h : B.Prepared b m w ℓ) :
    Fintype.card B.Marked = r * Fintype.card H * m := by
  have eq : univ.filter B.fixed = univ.biUnion B.mark := by
    ext x
    simp [fixed]
  rw [Fintype.card_subtype,eq,card_biUnion]
  · simp only [h.marks,sum_const,card_univ,smul_eq_mul,Fintype.card_prod,Fintype.card_fin]
  intro i _ j _ ne
  exact B.separate i j ne

theorem Prepared.rest_size (h : B.Prepared b m w ℓ) :
    Fintype.card B.Rest = Fintype.card X - r * Fintype.card H * m := by
  have eq := Fintype.card_congr B.splitSites
  rw [Fintype.card_sum,h.marked_size] at eq
  omega

def fixedPart (B : Space A X β S H K) (y : X → W r P) (i : B.Marked) := y i.val

def fill (B : Space A X β S H K) (y : X → W r P) (v : B.Marked → W r P) (x : X) :=
  if h : B.fixed x then v ⟨x,h⟩ else y x

omit [Fintype S] [Fintype H]

theorem fixed_decoding (B : Space A X β S H K) (y z : X → W r P)
    (same : B.fixedPart y = B.fixedPart z) : B.decoded y = B.decoded z := by
  funext j
  unfold decoded
  apply congrArg (B.unpack j)
  change ((∑ x, B.score x (y x)) j).2 = ((∑ x, B.score x (z x)) j).2
  rw [Finset.sum_apply,Finset.sum_apply,Prod.snd_sum,Prod.snd_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : B.fixed x
  · rw [show y x = z x from congrFun same ⟨x,h⟩]
  have zero : B.residue x = 0 := dite_eq_right h
  simp [score,zero]

theorem fill_distinct (B : Space A X β S H K) (y z : X → W r P) :
    B.distinctRows (B.fill y (B.fixedPart z)) ↔ B.distinctRows z := by
  have same : B.fixedPart (B.fill y (B.fixedPart z)) = B.fixedPart z := by
    funext i
    exact dite_eq_left i.property
  rw [distinctRows,distinctRows,B.fixed_decoding _ _ same]

#print axioms Prepared.marked_size
#print axioms Prepared.rest_size
#print axioms fixed_decoding
#print axioms fill_distinct
end
end Tickets.Deck.Space
