import DeckAffine
import LocalSize
import Prices

/-! Each available row is measured on the target itself. Normalize
it using the positive square root t of the common row size. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal Simultaneous
open scoped Classical
noncomputable section
variable {P X β S H : Type} [PartialOrder P] [Fintype P]
  {rank : P → ℕ} {r K : ℕ} {A : Deck rank r}
  (B : Space A X β S H K) (u : Request X (W r P) (Fin r) β (Fin A.D) S K)

def centered (t : ℝ) (i : β) (x : W r P) : ℝ :=
  B.count u.target i x / t - t / Fintype.card (W r P)

theorem counts_sum (i : β) : ∑ x, B.count u.target i x = (B.row i).card := by
  simp only [count,card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  simp

theorem balanced_row (t : ℝ) (_ht : 0 < t) (i : β) (size : ((B.row i).card:ℝ) = t^2)
    (hq : 0 < (Fintype.card (W r P):ℝ)) :
    ∑ x, B.centered u t i x = 0 := by
  rw [show B.centered u t i = (fun x => B.count u.target i x / t -
    t / Fintype.card (W r P)) from rfl, sum_sub_distrib,← sum_div,← Nat.cast_sum,
    B.counts_sum u i,size,sum_const,card_univ,nsmul_eq_mul]
  field_simp
  ring

theorem normalized_row (t : ℝ) (ht : 0 < t) (i : β) (x : W r P)
    (hq : 0 < (Fintype.card (W r P):ℝ)) :
    1 + (Fintype.card (W r P) / t) * B.centered u t i x =
      B.count u.target i x * ((Fintype.card (W r P) / t)^2 * (1 / (Fintype.card (W r P):ℝ))) := by
  unfold centered
  field_simp
  ring

variable [Nonempty β] [Nonempty S] [AddCommGroup H] {L : ℕ} {δ η : ℝ}

private theorem filtered (r : Finset X) (f : X → Prop) (a b : DecidablePred f) :
    @Finset.filter X f a r = @Finset.filter X f b r := by rw [Subsingleton.elim a b]

theorem source_stock (h : u.LocalSize B.experiment B.span L δ η)
    (j : Fin u.L.p) (d : Fin A.D) (i : β) :
    B.span ≤ B.count u.target i (source u j d) := by
  unfold source Deck.src
  split
  · exact (h.high (moved u j) i d).trans_eq
      (congrArg Finset.card (filtered _ _ _ _))
  exact (h.low (moved u j) i d).trans_eq
    (congrArg Finset.card (filtered _ _ _ _))

#print axioms counts_sum
#print axioms balanced_row
#print axioms normalized_row
#print axioms source_stock
end
end Tickets.Deck.Space
