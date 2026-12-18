import DeckPlan
import RealCost

/-!
A fully crossed positive slot must undo a promotion. Its source is the
observed high letter. A negative slot undoes a demotion from the low
letter. The observed source stock alone suffices to establish legality
and to rule out the dummy inverse endpoint in both cases.
-/
namespace Reversal.Piece
open Finset
open scoped Classical
noncomputable section
variable {X W S D : Type}

def Ticket.low (b : Ticket X W) (y : X → W) := b.row.filter (fun x => y x = b.lo)

theorem Ticket.population (b : Ticket X W) (y : X → W) :
    (b.active y).card = (b.low y).card + (b.high y).card := by
  have eq : b.active y = b.low y ∪ b.high y := by
    ext x
    simp only [active,low,high,mem_filter,mem_union,and_or_left]
  have sep : Disjoint (b.low y) (b.high y) := by
    rw [disjoint_left]
    intro x lo hi
    exact b.distinct ((mem_filter.mp lo).2.symm.trans (mem_filter.mp hi).2)
  rw [eq,card_union_of_disjoint sep]

theorem Table.shift (L : Table X S) (B : D → Ticket X W) (target : X → W)
    (c : ℤ) (d : D)
    (crosses : (0 ≤ (B d).slot ∧ (B d).slot < c) ∨
      (c < (B d).slot ∧ (B d).slot < 0))
    (stock : (B d).span ≤ if 0 ≤ (B d).slot then ((B d).high target).card
      else ((B d).low target).card) :
    shiftedCounts (L.endpoint B target c) d
      (if 0 ≤ (B d).slot then ((B d).high target).card else ((B d).low target).card)
      (if 0 ≤ (B d).slot then ((B d).low target).card else ((B d).high target).card)
      (B d).span := by
  have size := (B d).population target
  have fit : (B d).fits target ((B d).boundary c) := by
    rcases crosses with ⟨pos,gt⟩|⟨lt,neg⟩
    · rw [ite_eq_left pos] at stock
      simp only [Ticket.fits,Ticket.boundary,Ticket.upper,decide_eq_true_eq,gt,ite_true,
        Window.valid,Ticket.reversed]
      omega
    rw [ite_eq_right (not_le_of_gt neg)] at stock
    simp only [Ticket.fits,Ticket.boundary,Ticket.upper,decide_eq_true_eq,not_lt_of_ge lt.le,
      ite_false,Window.valid,Ticket.reversed]
    omega
  simp only [shiftedCounts,endpoint,fit,ite_true]
  simp only [Ticket.start,Ticket.reversed,Ticket.boundary,Ticket.upper,decide_eq_true_eq]
  rcases crosses with ⟨pos,gt⟩|⟨lt,neg⟩
  · simp only [pos,not_lt_of_ge pos,gt,ite_true,ite_false,add_zero]
    exact ⟨size.trans (Nat.add_comm _ _),Or.inl (by constructor <;> trivial)⟩
  simp only [neg,not_le_of_gt neg,not_lt_of_ge lt.le,ite_false,ite_true,Nat.sub_zero]
  exact ⟨size,Or.inr (by constructor <;> trivial)⟩

#print axioms Ticket.population
#print axioms Table.shift
end
end Reversal.Piece

namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Reversal.Walk
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (B : Space A X β S H K)

def count (y : X → W r P) (b : β) (x : W r P) :=
  ((B.row b).filter (fun i => y i = x)).card

theorem shift_at (i : Place (Fin r) K) (b : β) (y : X → W r P) (d : Fin A.D) (c : ℤ)
    (crosses : i.2.val ∈ traversed K c)
    (stock : B.span ≤ B.count y b (A.src i.1 (decide (0 ≤ i.2.val)) d)) :
    shiftedCounts (B.table.endpoint (B.ticket i b) y c) d
      (B.count y b (A.src i.1 (decide (0 ≤ i.2.val)) d))
      (B.count y b (A.dst i.1 (decide (0 ≤ i.2.val)) d)) B.span := by
  have src : B.count y b (A.src i.1 (decide (0 ≤ i.2.val)) d) =
      if 0 ≤ (B.ticket i b d).slot then ((B.ticket i b d).high y).card
      else ((B.ticket i b d).low y).card := by
    by_cases h : 0 ≤ i.2.val
    · simp only [Deck.src,decide_eq_true_eq,h,ite_true,ticket]
      exact congrArg Finset.card (Finset.ext fun x => by simp [Piece.Ticket.high])
    simp only [Deck.src,decide_eq_true_eq,h,ite_false,ticket]
    exact congrArg Finset.card (Finset.ext fun x => by simp [Piece.Ticket.low])
  have dst : B.count y b (A.dst i.1 (decide (0 ≤ i.2.val)) d) =
      if 0 ≤ (B.ticket i b d).slot then ((B.ticket i b d).low y).card
      else ((B.ticket i b d).high y).card := by
    by_cases h : 0 ≤ i.2.val
    · simp only [Deck.dst,decide_eq_true_eq,h,ite_true,ticket]
      exact congrArg Finset.card (Finset.ext fun x => by simp [Piece.Ticket.low])
    simp only [Deck.dst,decide_eq_true_eq,h,ite_false,ticket]
    exact congrArg Finset.card (Finset.ext fun x => by simp [Piece.Ticket.high])
  rw [src] at stock ⊢
  rw [dst]
  exact B.table.shift _ y c d (mem_filter.mp crosses).2 stock

variable (u : Request X (W r P) (Fin r) β (Fin A.D) S K)

def moved (j : Fin u.L.p) := u.L.order (.inr (.inl j))
def up (j : Fin u.L.p) := decide (0 ≤ (moved u j).2.val)
def source (j : Fin u.L.p) := A.src (moved u j).1 (up u j)
def destination (j : Fin u.L.p) := A.dst (moved u j).1 (up u j)

variable [Nonempty β] [Nonempty S] [AddCommGroup H]

theorem shifted (j : Fin u.L.p) (d : Fin A.D) (b : β)
    (stock : B.span ≤ B.count u.target b (source u j d)) :
    shiftedCounts ((u.view B.experiment).ends.moved j b) d
      (B.count u.target b (source u j d)) (B.count u.target b (destination u j d)) B.span :=
  B.shift_at (moved u j) b u.target d _ (u.L.traverses j) stock

theorem likelihood (j : Fin u.L.p) (d : Fin A.D) (b : β)
    (stock : B.span ≤ B.count u.target b (source u j d)) :
    ((u.view B.experiment).ends.moved j b).ratio d =
      binRatio (B.count u.target b (source u j d)) (B.count u.target b (destination u j d)) B.span :=
  counts_ratio _ _ stock (B.shifted u j d b stock)

theorem counts {ρ : ℝ} (data : ReverseData (W r P) β (Fin r) (Fin A.D) u.L.p)
    (law : data.ShiftLaw B.span ρ)
    (src : data.src = source u) (dst : data.dst = destination u)
    (counted : law.count = B.count u.target) :
    ∀ j d, ∀ i ∈ data.S, shiftedCounts ((u.view B.experiment).ends.moved j i) d
      (law.count i (data.src j d)) (law.count i (data.dst j d)) B.span := by
  intro j d i hi
  have stock := law.stock j d i hi
  rw [counted,src] at stock
  rw [counted,src,dst]
  exact B.shifted u j d i stock

#print axioms counts
#print axioms shift_at
#print axioms shifted
#print axioms likelihood
end
end Tickets.Deck.Space
