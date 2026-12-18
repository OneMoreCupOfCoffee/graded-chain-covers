import Mathlib.Order.UpperLower.Principal
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic

/-! A task state is a lower set of the prerequisite order. -/
abbrev DownSet (A : Type) [LE A] := LowerSet A

namespace Tasks
open scoped Classical

noncomputable instance finiteStates {A : Type} [LE A] [Fintype A] : Fintype (DownSet A) :=
  Fintype.ofInjective (fun s : LowerSet A => (s : Set A)) SetLike.coe_injective

instance distinctStates {A : Type} [PartialOrder A] [Nonempty A] : Nontrivial (DownSet A) := by
  obtain ⟨x⟩ := ‹Nonempty A›
  refine ⟨⊥,⊤,fun h => ?_⟩
  have hx : x ∈ (⊤ : DownSet A) := Set.mem_univ _
  rw [← h] at hx
  exact hx

noncomputable def rank {A : Type} [PartialOrder A] [Fintype A] (s : DownSet A) : ℝ :=
  ((Finset.univ.filter (fun a => a ∈ s)).card : ℝ)

#print axioms finiteStates
#print axioms distinctStates
#print axioms rank
end Tasks
