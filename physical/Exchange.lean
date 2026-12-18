import ExactHit

/-! The enumeration of a finite sample space and the decidable
equality on marker names do not affect the probability. -/
namespace Reversal.Screen
open Finset
open scoped Classical
noncomputable section
variable {I X W M G J β D S : Type} {p q : ℕ}
  (t : Screen I X W M J β D S p q)
  (a : Plan I X W G J β (D × S) (Finset X)) (R : Stock.Region M X W)
  [Fintype J] [Fintype M] [Fintype X] [Fintype W] [AddCommGroup G]
  [Fintype I] [Fintype β] [Fintype D] [Fintype S] [Nonempty D] [Nonempty S]

@[instance_reducible] private def index (I X W β D S : Type) [Fintype I] [Fintype X] [Fintype W]
    [Fintype β] [Fintype D] [Fintype S] : Fintype (Draws I X W β D S) := inferInstance

private def markEq (M : Type) : DecidableEq (M × Bool) := inferInstance

theorem on_space (eq : DecidableEq (M × Bool)) (fin : Fintype (Draws I X W β D S))
    (good : t.Fits a R) (slots : Fintype.card I ≤ Fintype.card β) (pos : 0 < a.layer.card) :
    @markerMass X (M × Bool) (Draws I X W β D S) _ eq fin a.weight (stock R)
      (fun z ω => (t.event a R z).hit ω) =
      (a.launch t.order).mass (designated t.row t.tag t.ends t.frame) := by
  have de : eq = markEq M := Subsingleton.elim _ _
  have fi : fin = index I X W β D S := Subsingleton.elim _ _
  rw [de,fi]
  exact t.exact_hit a R good slots pos

theorem total_on (fin : Fintype (Draws I X W β D S))
    (slots : Fintype.card I ≤ Fintype.card β) (pos : 0 < a.layer.card) :
    ∑ z ∈ @Finset.univ (Draws I X W β D S) fin, a.weight z ≤ 1 := by
  have fi : fin = index I X W β D S := Subsingleton.elim _ _
  rw [fi]
  exact a.normalized slots pos

#print axioms on_space
#print axioms total_on
end
end Reversal.Screen
