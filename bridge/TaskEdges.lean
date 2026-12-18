import TaskSpace
import Mathlib.Order.Cover
import Mathlib.Data.Finset.Card

/-!
A cover of lower sets adds exactly one task. If a task has just been
added, adjoining it with all of its prerequisites already generates
the entire upper set of the cover. Applying this to two putative new
tasks forces each to precede the other.
-/
namespace Tasks
open scoped Classical
variable {A : Type} [PartialOrder A]

theorem added (x y : DownSet A) (h : x < y) : ∃ a : A, a ∈ y ∧ a ∉ x := by
  by_contra none
  apply h.not_ge
  intro a ha
  by_contra hx
  exact none ⟨a,ha,hx⟩

theorem generated (x y : DownSet A) (h : x ⋖ y) (a : A)
    (hy : a ∈ y) (hx : a ∉ x) : x ⊔ LowerSet.Iic a = y := by
  rcases h.eq_or_eq le_sup_left (sup_le h.le (LowerSet.Iic_le.mpr hy)) with eq | eq
  · have inc : LowerSet.Iic a ≤ x := le_sup_right.trans_eq eq
    exact False.elim (hx (LowerSet.Iic_le.mp inc))
  · exact eq

theorem one_point (x y : DownSet A) (h : x ⋖ y) :
    ∃ a : A, a ∉ x ∧ ∀ b : A, b ∈ y ↔ b = a ∨ b ∈ x := by
  obtain ⟨a,ha,hx⟩ := added x y h.lt
  refine ⟨a,hx,fun b => ⟨fun hb => ?_, ?_⟩⟩
  · by_cases bx : b ∈ x
    · exact Or.inr bx
    left
    have le (c d : A) (cy : c ∈ y) (dy : d ∈ y) (cx : c ∉ x) (dx : d ∉ x) : c ≤ d := by
      rw [← generated x y h d dy dx] at cy
      exact (show c ∈ x ∨ c ≤ d from cy).resolve_left cx
    exact le_antisymm (le b a hb ha bx hx) (le a b ha hb hx bx)
  · rintro (rfl | hb)
    · exact ha
    · exact h.le hb

theorem cover_of_one (x y : DownSet A) (a : A) (ha : a ∉ x)
    (hy : ∀ b : A, b ∈ y ↔ b = a ∨ b ∈ x) : x ⋖ y := by
  have ay : a ∈ y := (hy a).mpr (Or.inl rfl)
  have sub : x ≤ y := fun b hb => (hy b).mpr (Or.inr hb)
  refine ⟨lt_of_le_not_ge sub (fun h => ha (h ay)), ?_⟩
  intro u xu uy
  obtain ⟨b,bu,bx⟩ := added x u xu
  have eq := ((hy b).mp (uy.le bu)).resolve_right bx
  subst b
  apply uy.not_ge
  intro c hc
  rcases (hy c).mp hc with rfl | h
  · exact bu
  · exact xu.le h

theorem cover_iff_one (x y : DownSet A) :
    x ⋖ y ↔ ∃ a : A, a ∉ x ∧ ∀ b : A, b ∈ y ↔ b = a ∨ b ∈ x := by
  exact ⟨one_point x y,fun ⟨a,ha,hy⟩ => cover_of_one x y a ha hy⟩

variable [Fintype A]

theorem step (x y : DownSet A) (h : x ⋖ y) : rank y - rank x = 1 := by
  obtain ⟨a,ha,hy⟩ := one_point x y h
  have dis : a ∉ Finset.univ.filter (fun b => b ∈ x) := by simp [ha]
  have eq : Finset.univ.filter (fun b => b ∈ y) =
      insert a (Finset.univ.filter (fun b => b ∈ x)) := by
    ext b
    simp [hy]
  unfold rank
  rw [eq, Finset.card_insert_of_notMem dis, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

theorem strict : StrictMono (rank (A := A)) := by
  intro x y h
  obtain ⟨a,ay,ax⟩ := added x y h
  unfold rank
  apply Nat.cast_lt.mpr
  apply Finset.card_lt_card
  constructor
  · exact fun b hb => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,h.le (Finset.mem_filter.mp hb).2⟩
  · intro sub
    exact ax (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ay⟩))).2

#print axioms added
#print axioms generated
#print axioms one_point
#print axioms cover_of_one
#print axioms cover_iff_one
#print axioms step
#print axioms strict
end Tasks
