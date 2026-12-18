import Blocks
import AnchorLaw

/-!
Recover the anchor score from the actual target word. For an inverse
marker the high letter is the source of the forward move. Hence a
promotion gives a negative inverse increment, including on each
repeated visit to that marker.
-/
namespace Reversal.Blocks
open Finset
open scoped Classical
noncomputable section
variable {I X W J M β D S G : Type} {p q : ℕ}
  (v : Piece.View I X W J β D S p q) {R : Stock.Region M X W}
  (h : Blocks v.T R) (σ : RowMap J β p q) (w : Slot J p q → D × S)
  (source : M → Bool) (steps : M → ℕ)

def shown : Band M J p q → Finset X :=
  Sum.elim (fun _ => ∅) (fun i => (v.ticket σ w i).high v.target)

/-- Signed ordinary movement, with a negative slot initially at its top. -/
def change (i : Slot J p q) : ℤ :=
  (v.shift σ w i : ℤ) -
    ((if (v.ticket σ w i).slot < 0 then (v.ticket σ w i).span else 0 : ℕ) : ℤ)

variable [DecidableEq X]

theorem shown_subset (i : Band M J p q) :
    shown v σ w i ⊆ (frame v h σ w source steps).sites i := by
  cases i with
  | inl m => exact empty_subset _
  | inr i => exact (v.ticket σ w i).high_subset v.target

theorem target :
    (frame v h σ w source steps).word (shown v σ w) = v.target := by
  let r := frame v h σ w source steps
  funext x
  by_cases hx : ∃ i, x ∈ r.sites i
  · obtain ⟨i,hi⟩ := hx
    change r.word (shown v σ w) x = v.target x
    rw [Frame.word,put_mem r.base r.sites r.lo r.hi r.dis _ hi]
    cases i with
    | inl m =>
      rw [ite_eq_right (show x ∉ shown v σ w (.inl m) from notMem_empty x)]
      exact ((R.stock_mem v.target m (!(source m)) x).mp hi).2.symm
    | inr i =>
      change x ∈ (v.ticket σ w i).active v.target at hi
      obtain ⟨inside,eq⟩ := mem_filter.mp hi
      split
      next hx =>
        change x ∈ (v.ticket σ w i).high v.target at hx
        exact (mem_filter.mp hx).2.symm
      next hx =>
        exact (eq.resolve_right (fun e => hx (mem_filter.mpr ⟨inside,e⟩))).symm
  exact put_out r.base r.sites r.lo r.hi _ hx

variable (legal : ∀ i, (v.ticket σ w i).fits v.target (v.shift σ w i))

include legal in
theorem difference (i : Slot J p q) :
    ((shown v σ w (.inr i : Band M J p q)).card : ℤ) -
      (frame v h σ w source steps).width v.ends σ w (.inr i) = change v σ w i := by
  rw [(ordinary v h σ w source steps legal).width]
  change (((v.ticket σ w i).high v.target).card : ℤ) - _ = _
  rw [(v.ticket σ w i).observed v.target (legal i),Piece.Ticket.start,change]
  unfold Piece.View.window
  push_cast
  abel

variable [AddCommGroup G] (a : Launch X W G J β (D × S) p q)
  (mark : M → G) (edge : Slot J p q → G)

def increments : Band M J p q → G :=
  Sum.elim (fun m => if source m then mark m else -mark m) edge

variable (hm : ∀ m, ∀ x ∈ R.sites m,
    a.score x (R.letter m true) - a.score x (R.letter m false) = mark m)
  (he : ∀ i, ∀ x ∈ (v.ticket σ w i).row,
    a.score x (v.ticket σ w i).hi - a.score x (v.ticket σ w i).lo = edge i)
include hm he

theorem step (i : Band M J p q) (x : X) (hx : x ∈ (frame v h σ w source steps).sites i) :
    a.score x ((frame v h σ w source steps).hi i) -
      a.score x ((frame v h σ w source steps).lo i) = increments source mark edge i := by
  cases i with
  | inl m =>
    have eq := hm m x ((R.stock_mem v.target m (!(source m)) x).mp hx).1
    change a.score x (R.letter m (source m)) - a.score x (R.letter m (!(source m))) =
      if source m then mark m else -mark m
    rw [← eq]
    cases source m <;> simp [neg_sub]
  | inr i =>
    change x ∈ (v.ticket σ w i).active v.target at hx
    exact he i x (mem_filter.mp hx).1

variable [Fintype M] [Fintype J] [Fintype X]
include legal

theorem recovered :
    a.recovered v.ends σ w (frame v h σ w source steps) (increments source mark edge) =
      a.total v.target + (∑ i, -(change v σ w i) • edge i) +
        ∑ m, steps m • (if source m then mark m else -mark m) := by
  let r := frame v h σ w source steps
  let d := increments source mark edge
  have gain := put_gain r.base r.sites r.lo r.hi r.dis a.score d
    (step v h σ w source steps a mark edge hm he)
    (shown_subset v h σ w source steps)
  change a.total (r.word (shown v σ w)) - a.total (r.word (fun _ => ∅)) =
    ∑ i : Band M J p q, (shown v σ w i).card • d i at gain
  rw [show r.word (shown v σ w) = v.target from target v h σ w source steps] at gain
  have backwards :
      a.recovered v.ends σ w r d = a.total v.target +
      ∑ i : Band M J p q, (r.width v.ends σ w i • d i - (shown v σ w i).card • d i) := by
    rw [Launch.recovered,sum_sub_distrib,← gain]
    abel
  change a.recovered v.ends σ w r d = _
  rw [backwards,Fintype.sum_sum_type,add_comm (∑ m : M, _),← add_assoc]
  refine congrArg₂ (· + ·) (congrArg (a.total v.target + ·) ?_) ?_
  · refine sum_congr rfl fun i _ => ?_
    rw [← difference v h σ w source steps legal i,neg_sub,sub_smul,natCast_zsmul,natCast_zsmul]
    rfl
  refine sum_congr rfl fun m _ => ?_
  change steps m • (if source m then mark m else -mark m) -
    (∅ : Finset X).card • d (.inl m) = _
  rw [card_empty,zero_smul,sub_zero]

#print axioms shown_subset
#print axioms target
#print axioms difference
#print axioms step
#print axioms recovered
end
end Reversal.Blocks
