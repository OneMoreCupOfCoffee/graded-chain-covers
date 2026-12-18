import CellLibrary
import RowWalk

/-!
Concrete label code for a signed band walk. Two separate nonnegative
coordinates record the two possible directions at each cut. Orders at
a row may be visited repeatedly. Its whole multiplicity is counted once.
-/
namespace Reversal.Walk
open Finset
open scoped Classical
noncomputable section
variable {J G : Type} {K : ℕ}

abbrev Address (J : Type) (K : ℕ) := J → ↥(bands K)

def direction (t : ℤ) : Bool := decide (0 ≤ t)

def visitCode (c : Address J K) (p : J × Bool) : ℕ :=
  if p.2 = direction (c p.1).val then (c p.1).val.natAbs else 0

theorem signed_visit (c : Address J K) (j : J) :
    (visitCode c (j,true) : ℤ) - visitCode c (j,false) = (c j).val := by
  by_cases h : 0 ≤ (c j).val
  · simp [visitCode,direction,h]
  simp [visitCode,direction,h,abs_of_neg (lt_of_not_ge h)]

theorem visitCode_injective : Function.Injective (visitCode (J:=J) (K:=K)) := by
  intro c c' eq
  funext j
  apply Subtype.ext
  exact (signed_visit c j).symm.trans (by rw [eq,signed_visit])

theorem visitCode_le (c : Address J K) (p : J × Bool) : visitCode c p ≤ K := by
  unfold visitCode
  split
  · exact (marker_count (c p.1).property).1
  exact Nat.zero_le _

theorem address_count [Fintype J] [DecidableEq J] :
    Fintype.card (Address J K) = (2*K)^Fintype.card J := by
  unfold Address
  rw [Fintype.card_fun,Fintype.card_coe,bands_card]

variable [AddCommGroup G]

/-- The true list holds the promotion stock. The false list holds the
demotion stock. Every list starts before any visits have been made. -/
def rowTime (α : J → ℤ → G) (c : Address J K) (i : (J × G) × Bool) : ℕ :=
  if i.2 = direction (c i.1.1).val then visits (α i.1.1) (c i.1.1).val i.1.2 else 0

def visitGroup (G : Type) [Fintype G] (p : J × Bool) : Finset ((J × G) × Bool) :=
  univ.map ⟨fun m => ((p.1,m),p.2),by intro x y eq; exact congrArg (fun t => t.1.2) eq⟩

theorem visit_profile [Fintype G] (α : J → ℤ → G) (c : Address J K) (p : J × Bool) :
    (∑ i ∈ visitGroup G p, rowTime α c i) = visitCode c p := by
  rw [visitGroup,sum_map]
  by_cases h : p.2 = direction (c p.1).val
  · simp only [rowTime,Function.Embedding.coeFn_mk,visitCode,h,↓reduceIte,visits_total]
  rw [visitCode,ite_eq_right h]
  exact sum_eq_zero (fun _ _ => ite_eq_right h)

#print axioms signed_visit
#print axioms visitCode_injective
#print axioms visitCode_le
#print axioms address_count
#print axioms visit_profile
end
end Reversal.Walk
