import BinomialPeak
import BoxAverageBase

/-! One pair of legal weak flags for every cut, over an arbitrary
bounded partial order. The labels coincide away from that cut. -/
namespace Tickets.Deck.Space.Free
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {X P : Type} {r : ℕ}

def low (P : Type) [PartialOrder P] [BoundedOrder P] (j : Fin r) : W r P :=
  ⟨fun k => if j < k then ⊤ else ⊥, by
    intro a b ab
    by_cases h : j < a
    · simp [h,h.trans_le ab]
    · simp [h]⟩

def high (P : Type) [PartialOrder P] [BoundedOrder P] (j : Fin r) : W r P :=
  ⟨fun k => if j ≤ k then ⊤ else ⊥, by
    intro a b ab
    by_cases h : j ≤ a
    · simp [h,h.trans ab]
    · simp [h]⟩

variable [PartialOrder P] [BoundedOrder P]

theorem different (P : Type) [PartialOrder P] [BoundedOrder P] [Nontrivial P]
    (j : Fin r) : low P j ≠ high P j := by
  intro e
  have eq := congrArg (fun v : W r P => v.val j) e
  simp [low,high] at eq

theorem same {j k : Fin r} (ne : j ≠ k) : (low P j).val k = (high P j).val k := by
  rcases lt_or_gt_of_ne ne with h|h
  · simp [low,high,h,h.le]
  · simp [low,high,h.not_ge,h.not_gt]

def pair (j : Fin r) (u : W r P) : Prop := u = low P j ∨ u = high P j

def down (j : Fin r) (u : W r P) := if pair j u then low P j else u
def up (j : Fin r) (u : W r P) := if pair j u then high P j else u

theorem freeze {j k : Fin r} (ne : j ≠ k) (u : W r P) :
    (down j u).val k = u.val k ∧ (up j u).val k = u.val k := by
  unfold down up
  by_cases h : pair j u
  · rw [ite_eq_left h,ite_eq_left h]
    rcases h with rfl|rfl
    · exact ⟨rfl,(same ne).symm⟩
    · exact ⟨same ne,rfl⟩
  rw [ite_eq_right h,ite_eq_right h]
  exact ⟨rfl,rfl⟩

theorem change_at (j k : Fin r) (u : W r P) :
    (down j u).val k ≤ (up j u).val k := by
  by_cases ne : j ≠ k
  · rw [(freeze ne u).1,(freeze ne u).2]
  obtain rfl := not_not.mp ne
  by_cases h : pair j u
  · simp [down,up,h,low,high]
  · simp [down,up,h]

theorem before (j : Fin r) (u : W r P) {k l : Fin r} (lt : k < l) :
    (up j u).val k ≤ (down j u).val l := by
  by_cases eq : j = k
  · subst k
    apply le_trans ((up j u).property lt.le)
    rw [(freeze lt.ne u).1,(freeze lt.ne u).2]
  rw [(freeze eq u).2,← (freeze eq u).1]
  exact (down j u).property lt.le

variable [Fintype X]
abbrev active (g : X → Fin r) (y : X → W r P) := BoxAverage.active g (low P) (high P) y
abbrev charge (g : X → Fin r) (y : X → W r P) := BoxAverage.charge g (low P) (high P) y

theorem active_iff (g : X → Fin r) (y : X → W r P) (k : Fin r) (x : X) :
    x ∈ active g y k ↔ g x = k ∧ pair k (y x) := BoxAverage.mem_active _ _ _ _ _ _

def box (g : X → Fin r) (y : X → W r P) : Rectangle X P r where
  band j := ⟨active g y j,0,(active g y j).card⟩
  valid _ := by simp [Piece.Window.valid]
  low j x := (down (g x) (y x)).val j
  high j x := (up (g x) (y x)).val j
  rise j x := change_at _ j _
  cross _ _ lt x := before _ _ lt

theorem box_strict [Nontrivial P] (g : X → Fin r) (y : X → W r P) :
    (box g y).strict := by
  intro j x hx
  obtain ⟨e,h⟩ := (active_iff g y j x).mp hx
  simp [box,e,down,up,h,low,high]

#print axioms different
#print axioms freeze
#print axioms before
#print axioms active_iff
#print axioms box_strict

end
end Tickets.Deck.Space.Free
