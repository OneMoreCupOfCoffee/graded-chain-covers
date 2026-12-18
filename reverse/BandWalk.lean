import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
The double-sided schedule starts at the boundary between bands -1 and 0.
All band positions are integers. The initial and observed high counts
are natural numbers, and their difference is signed.
-/
namespace Reversal.Walk
open Finset

def bands (K : ℕ) : Finset ℤ := Ico (-(K:ℤ)) K

/-- At the start, negative slots are at their upper endpoint. -/
def initial (base : ℤ → ℕ) (w : ℕ) (a : ℤ) : ℕ :=
  base a + if a < 0 then w else 0

def observed (base : ℤ → ℕ) (w u : ℕ) (t a : ℤ) : ℕ :=
  base a + if a < t then w else if a = t then u else 0

def change (base : ℤ → ℕ) (w u : ℕ) (t a : ℤ) : ℤ :=
  (observed base w u t a : ℤ) - initial base w a

def traversed (K : ℕ) (t : ℤ) : Finset ℤ :=
  (bands K).filter fun a => (0 ≤ a ∧ a < t) ∨ (t < a ∧ a < 0)

def untouched (K : ℕ) (t : ℤ) : Finset ℤ :=
  ((bands K) \ traversed K t).erase t

variable {K : ℕ} {t a : ℤ}

theorem bands_card (K : ℕ) : (bands K).card = 2*K := by
  rw [bands,Int.card_Ico]
  omega

theorem traverse_card (ht : t ∈ bands K) :
    (traversed K t).card = if 0 ≤ t then t.toNat else (-t-1).toNat := by
  obtain ⟨l,h⟩ := mem_Ico.mp ht
  split
  · have eq : traversed K t = Ico 0 t := by
      ext a
      simp only [traversed,bands,mem_filter,mem_Ico]
      omega
    rw [eq,Int.card_Ico,sub_zero]
  have eq : traversed K t = Ioo t 0 := by
    ext a
    simp only [traversed,bands,mem_filter,mem_Ico,mem_Ioo]
    omega
  rw [eq,Int.card_Ioo,zero_sub]

theorem slot_count (ht : t ∈ bands K) :
    1 + (traversed K t).card + (untouched K t).card = 2*K ∧
    (traversed K t).card < K := by
  have top : (traversed K t).card < K := by
    rw [traverse_card ht]
    obtain ⟨l,h⟩ := mem_Ico.mp ht
    split <;> omega
  have current : t ∈ (bands K) \ traversed K t :=
    mem_sdiff.mpr ⟨ht,by simp [traversed]⟩
  refine ⟨?_,top⟩
  rw [untouched,card_erase_of_mem current,card_sdiff_of_subset
      (show traversed K t ⊆ bands K from filter_subset _ _),bands_card]
  omega

theorem distinguish (ha : a ∈ bands K) (ne : a ≠ t) :
    (a ∈ untouched K t ↔ a ∉ traversed K t) := by
  simp [untouched,ne,ha]

variable (base : ℤ → ℕ) (w u : ℕ)

theorem current_change (t : ℤ) :
    change base w u t t = if 0 ≤ t then (u:ℤ) else (u:ℤ) - w := by
  unfold change initial observed
  split_ifs <;> omega

theorem traversed_change (ha : a ∈ traversed K t) :
    change base w u t a = if 0 ≤ t then (w:ℤ) else -(w:ℤ) := by
  have sides := (mem_filter.mp ha).2
  unfold change initial observed
  split_ifs <;> omega

theorem untouched_change (ha : a ∈ untouched K t) :
    change base w u t a = 0 := by
  obtain ⟨ne,h⟩ := mem_erase.mp ha
  obtain ⟨hb,out⟩ := mem_sdiff.mp h
  have outside := mt (fun m => mem_filter.mpr ⟨hb,m⟩) out
  unfold change initial observed
  split_ifs <;> omega

theorem minus_one (ht : (-1:ℤ) ∈ bands K) :
    (traversed K (-1)).card = 0 ∧ change base w u (-1) (-1) = (u:ℤ) - w := by
  rw [traverse_card ht,current_change]
  simp

theorem count_change (a t : ℤ) :
    change base w u t a =
      ((if a < t then (w:ℤ) else 0) + (if a = t then (u:ℤ) else 0)) -
        (if a < 0 then (w:ℤ) else 0) := by
  unfold change initial observed
  split_ifs <;> omega

theorem prior_count (t : ℤ) (l : -(K:ℤ) ≤ t) (h : t ≤ K) :
    (∑ a ∈ bands K, if a < t then (w:ℤ) else 0) = (t+K)*w := by
  have eq : (bands K).filter (· < t) = Ico (-(K:ℤ)) t := by
    ext a
    simp only [bands,mem_filter,mem_Ico]
    omega
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,Int.card_Ico_of_le _ _ l,sub_neg_eq_add]

theorem ordinary_change (ht : t ∈ bands K) :
    (∑ a ∈ bands K, change base w u t a) = (w:ℤ)*t+u := by
  obtain ⟨l,h⟩ := mem_Ico.mp ht
  simp_rw [count_change]
  rw [sum_sub_distrib,sum_add_distrib,prior_count w t l h.le,
    prior_count w 0 (by omega) (by omega),sum_ite_eq',ite_eq_left ht]
  ring

def pSlots {J : Type} [Fintype J] (K : ℕ) (t : J → ℤ) : ℕ :=
  ∑ j, (traversed K (t j)).card

def qSlots {J : Type} [Fintype J] (K : ℕ) (t : J → ℤ) : ℕ :=
  ∑ j, (untouched K (t j)).card

/-- The particular cell changes the observed and discarded slot counts,
but the size of the full injection is the same in every cell. -/
theorem total_slots {J : Type} [Fintype J] (t : J → ℤ) (ht : ∀ j, t j ∈ bands K) :
    Fintype.card J + pSlots K t + qSlots K t = Fintype.card J * (2*K) ∧
      pSlots K t ≤ Fintype.card J * K := by
  have eq : (∑ j, (1 + (traversed K (t j)).card + (untouched K (t j)).card)) =
      ∑ _ : J, 2*K := sum_congr rfl fun j _ => (slot_count (ht j)).1
  have le : (∑ j, (traversed K (t j)).card) ≤ ∑ _ : J, K :=
    sum_le_sum fun j _ => (slot_count (ht j)).2.le
  simpa only [pSlots,qSlots,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
    using And.intro eq le

#print axioms total_slots
#print axioms bands_card
#print axioms traverse_card
#print axioms slot_count
#print axioms distinguish
#print axioms current_change
#print axioms traversed_change
#print axioms untouched_change
#print axioms minus_one
#print axioms count_change
#print axioms prior_count
#print axioms ordinary_change
end Reversal.Walk
