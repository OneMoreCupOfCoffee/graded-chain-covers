import TaskEdges
import Branching

/-!
Complementation exchanges lower sets of the opposite prerequisite order
with lower sets of the original one. It reverses inclusions, changes
a rank k to |A|-k and negates the midpoint imbalance. Thus the upper
principal interval tests exclude a split by the lower-interval theorem
for the opposite order.
-/
namespace Tasks
open Finset
open scoped Classical
variable {A : Type} [PartialOrder A]

def opposite (s : DownSet A) : DownSet Aᵒᵈ :=
  ⟨{a | OrderDual.ofDual a ∉ s}, fun _ _ h ha hb => ha (s.lower h hb)⟩

theorem opposite_twice (s : DownSet A) : opposite (opposite s) = s := by
  apply SetLike.ext
  intro a
  exact not_not

theorem opposite_le {s t : DownSet A} (h : s ≤ t) : opposite t ≤ opposite s :=
  fun _ ha hb => ha (h hb)

def restore (s : DownSet Aᵒᵈ) : DownSet A := opposite s

def dualSections (b : DownSet Aᵒᵈ) :
    Set.Icc (⊥ : DownSet Aᵒᵈ) b ≃ Set.Icc (restore b) (⊤ : DownSet A) where
  toFun x := ⟨restore x.val,opposite_le x.property.2,le_top⟩
  invFun y := ⟨opposite y.val,bot_le,(opposite_le y.property.1).trans_eq (opposite_twice b)⟩
  left_inv x := Subtype.ext (opposite_twice x.val)
  right_inv y := Subtype.ext (opposite_twice y.val)

variable [Fintype A]

theorem rank_opposite (b : DownSet Aᵒᵈ) :
    rank b + rank (A:=A) (restore b) = (Fintype.card A : ℝ) := by
  have eq : (univ.filter (fun a => a ∈ b)).card =
      (univ.filter (fun a : A => OrderDual.toDual a ∈ b)).card := by
    apply card_equiv OrderDual.ofDual
    intro a
    simp
  have part := card_filter_add_card_filter_not (s := (univ : Finset A))
    (fun a => OrderDual.toDual a ∈ b)
  have other : (univ.filter (fun a : A => a ∈ restore b)) =
      univ.filter (fun a : A => OrderDual.toDual a ∉ b) := by
    ext a
    simp only [mem_filter]
    rfl
  unfold rank
  rw [eq,other,← Nat.cast_add]
  exact congrArg (Nat.cast : ℕ → ℝ) (part.trans card_univ)

theorem opposite_sum (b : DownSet Aᵒᵈ) :
    (∑ x : Set.Icc (⊥ : DownSet Aᵒᵈ) b, (rank (⊥ : DownSet Aᵒᵈ) + rank b - 2 * rank x.val)) =
    -(∑ y : Set.Icc (restore b) (⊤ : DownSet A),
      (rank (A:=A) (restore b) + rank (⊤ : DownSet A) - 2 * rank y.val)) := by
  rw [← Equiv.sum_comp (dualSections b), ← sum_neg_distrib]
  apply sum_congr rfl
  intro x _
  have zero : rank (⊥ : DownSet Aᵒᵈ) = 0 := by simp [rank]
  have full : rank (⊤ : DownSet A) = (Fintype.card A : ℝ) := by simp [rank]
  have point : (dualSections b x).val = restore x.val := rfl
  rw [point,zero,full]
  linarith only [rank_opposite b, rank_opposite x.val]

theorem no_split_of_sum (upper : ∀ s : DownSet A,
    (∑ y : Set.Icc s (⊤ : DownSet A), (rank s + rank (⊤ : DownSet A) - 2 * rank y.val)) = 0)
    (x a b : A) (ha : x ≤ a) (hb : x ≤ b) : a ≤ b ∨ b ≤ a := by
  have lower (s : DownSet Aᵒᵈ) :
      (∑ y : Set.Icc (⊥ : DownSet Aᵒᵈ) s, (rank (⊥ : DownSet Aᵒᵈ) + rank s - 2 * rank y.val)) = 0 := by
    rw [opposite_sum,upper,neg_zero]
  exact (no_merge_of_sum (A:=Aᵒᵈ) lower (OrderDual.toDual x)
    (OrderDual.toDual a) (OrderDual.toDual b) ha hb).symm

theorem no_split (upper : ∀ a : DownSet A, LocalFlags.Pass rank a ⊤)
    (x a b : A) (ha : x ≤ a) (hb : x ≤ b) : a ≤ b ∨ b ≤ a :=
  no_split_of_sum (fun t => pass_sum _ _ (upper t)) x a b ha hb

#print axioms opposite_twice
#print axioms opposite_le
#print axioms dualSections
#print axioms rank_opposite
#print axioms opposite_sum
#print axioms no_split_of_sum
#print axioms no_split
end Tasks
