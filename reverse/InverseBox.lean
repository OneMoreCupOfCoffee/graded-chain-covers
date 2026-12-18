import EndpointMass
import Marker

/-!
For a fixed matching schedule, sum over every reconstructed starting
word. Each marker subset records the sites whose earlier status differs
from the observed status. An ordinary subset is the earlier high set.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X J M D S β : Type} [DecidableEq X] {p q : ℕ}

abbrev Band (M J : Type) (p q : ℕ) := M ⊕ Slot J p q

structure Box (M J X : Type) (p q : ℕ) [DecidableEq X] where
  sites : Band M J p q → Finset X
  other : M → Finset X
  separate : ∀ m, Disjoint (sites (.inl m)) (other m)
  steps : M → ℕ
  initial : J → ℕ
  pieces : J → ℕ

namespace Box

def width (r : Box M J X p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) : Band M J p q → ℕ :=
  Sum.elim r.steps (Sum.elim r.initial (Sum.elim
    (fun j => let i : Slot J p q := .inr (.inl j)
              (e.moved j (σ i)).start (w i).1)
    (fun j => let i : Slot J p q := .inr (.inr j)
              (e.kept j (σ i)).start (w i).1)))

def fits (r : Box M J X p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) : Prop :=
  (∀ j, let i : Slot J p q := .inr (.inl j)
        (r.sites (.inr i)).card = (e.moved j (σ i)).size (w i).1) ∧
  (∀ j, let i : Slot J p q := .inr (.inr j)
        (r.sites (.inr i)).card = (e.kept j (σ i)).size (w i).1)

def chance (r : Box M J X p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) : Band M J p q → Finset X → ℝ :=
  Sum.elim (fun m Y => marker (Y ∪ r.other m) (r.steps m) (r.other m))
    (Sum.elim (fun j _ => 1 / (r.pieces j : ℝ)) (Sum.elim
    (fun j _ => let i : Slot J p q := .inr (.inl j)
                (e.moved j (σ i)).prob (w i).1 (w i).2)
    (fun j _ => let i : Slot J p q := .inr (.inr j)
                (e.kept j (σ i)).prob (w i).1 (w i).2)))

variable [Fintype M] [Fintype J]

def starts (r : Box M J X p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) :=
  Fintype.piFinset (fun i => (r.sites i).powersetCard (r.width e σ w i))

def mark (r : Box M J X p q) : ℝ :=
  ∏ m : M, ((r.sites (.inl m)).card.choose (r.steps m):ℝ) /
    ((r.other m).card + r.steps m).choose (r.steps m)

def central (r : Box M J X p q) : ℝ :=
  ∏ j : J, ((r.sites (.inr (.inl j))).card.choose (r.initial j):ℝ) / r.pieces j

theorem mem_starts (r : Box M J X p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) (c : Band M J p q → Finset X) :
    c ∈ r.starts e σ w ↔ ∀ i, c i ⊆ r.sites i ∧ (c i).card = r.width e σ w i := by
  simp only [starts,Fintype.mem_piFinset,mem_powersetCard]

theorem box_sum (r : Box M J X p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) (h : r.fits e σ w) :
    (∑ c ∈ r.starts e σ w, ∏ i, r.chance e σ w i (c i)) =
      r.mark * r.central * e.factor σ w := by
  unfold starts
  rw [← prod_univ_sum _ (r.chance e σ w),Fintype.prod_sum_type,
    Fintype.prod_sum_type,Fintype.prod_sum_type,mul_assoc r.mark]
  congr 1
  · unfold mark
    exact prod_congr rfl fun m _ => marker_reverse_choices (r.separate m) (r.steps m)
  congr 1
  · apply prod_congr rfl
    intro j _
    simp only [chance,width,Sum.elim_inr,Sum.elim_inl,sum_const,card_powersetCard,
      nsmul_eq_mul,mul_one_div]
  unfold Ends.factor tailWeight
  congr 1
  · apply prod_congr rfl
    intro j _
    simp only [chance,width,Sum.elim_inr,Sum.elim_inl,sum_const,card_powersetCard,
      nsmul_eq_mul,Endpoint.mass,h.1 j]
  apply prod_congr rfl
  intro j _
  simp only [chance,width,Sum.elim_inr,sum_const,card_powersetCard,
    nsmul_eq_mul,Endpoint.mass,h.2 j]

#print axioms mem_starts
#print axioms box_sum
end Box
end
end Reversal
