import FlagWords
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Cover
import Mathlib.Order.Preorder.Finite

/-!
Extension of a prescribed finite chain inside a product order.

Enlarge the chain until any point comparable to every member is
already present. A monotone natural-valued score increasing by at most
one on covers must then visit every value between its endpoints. In
a product, each cover changes exactly one coordinate. Applying this to
the sum of the scores gives a lower bound on the extended chain length.
-/

namespace FlagWords
universe u
variable {X P : Type u} {r n : ℕ}

theorem saturated_extension [PartialOrder X] [Fintype X]
    {S : Finset X} (hS : Chain S) :
    ∃ C : Finset X, Chain C ∧ S ⊆ C ∧
      ∀ z : X, (∀ a ∈ C, z ≤ a ∨ a ≤ z) → z ∈ C := by
  classical
  let A := (Finset.univ : Finset X).powerset.filter (fun C => Chain C ∧ S ⊆ C)
  have mem (C : Finset X) : C ∈ A ↔ Chain C ∧ S ⊆ C := by
    simp [A]
  obtain ⟨C,hC,hmax⟩ := A.exists_maximal ⟨S,(mem S).mpr ⟨hS, le_rfl⟩⟩
  obtain ⟨hc,sub⟩ := (mem C).mp hC
  refine ⟨C,hc,sub,?_⟩
  intro z hz
  have hi : Chain (insert z C) := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | ax <;>
      rcases Finset.mem_insert.mp hy with rfl | ay
    · exact Or.inl le_rfl
    · exact hz y ay
    · exact (hz x ax).symm
    · exact hc x ax y ay
  have hle := Finset.subset_insert z C
  have hin := (mem _).mpr ⟨hi,sub.trans hle⟩
  exact hmax hin hle (Finset.mem_insert_self z C)

section General
variable [PartialOrder X] [BoundedOrder X] {rank : X → ℕ}

/-- Any such maximal chain contains all score values from zero to the top.
The score is allowed to stay constant on some covers. -/
theorem full_rank_image {C : Finset X} (hc : Chain C)
    (closed : ∀ z : X, (∀ a ∈ C, z ≤ a ∨ a ≤ z) → z ∈ C)
    (hzero : rank ⊥ = 0) (hm : Monotone rank)
    (hstep : ∀ x y : X, x ⋖ y → rank y ≤ rank x + 1) :
    Finset.range (rank ⊤ + 1) ⊆ C.image rank := by
  classical
  have hb : (⊥ : X) ∈ C := closed _ (fun _ _ => Or.inl bot_le)
  have ht : (⊤ : X) ∈ C := closed _ (fun _ _ => Or.inr le_top)
  intro k hk
  have kt := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  by_cases k0 : k = 0
  · exact Finset.mem_image.mpr ⟨⊥,hb,hzero.trans k0.symm⟩
  let L := C.filter (fun x => rank x < k)
  let U := C.filter (fun x => k ≤ rank x)
  obtain ⟨x,hx,hmax⟩ := L.exists_maximal
    ⟨⊥,Finset.mem_filter.mpr ⟨hb,by omega⟩⟩
  obtain ⟨y,hy,hmin⟩ := U.exists_minimal ⟨⊤,Finset.mem_filter.mpr ⟨ht,kt⟩⟩
  obtain ⟨xC,rx⟩ := Finset.mem_filter.mp hx
  obtain ⟨yC,ry⟩ := Finset.mem_filter.mp hy
  have left (a : X) (ha : a ∈ L) : a ≤ x := by
    rcases hc a (Finset.mem_filter.mp ha).1 x xC with h | h
    · exact h
    · exact hmax ha h
  have right (a : X) (ha : a ∈ U) : y ≤ a := by
    rcases hc y yC a (Finset.mem_filter.mp ha).1 with h | h
    · exact h
    · exact hmin ha h
  have partition (a : X) (ha : a ∈ C) : a ≤ x ∨ y ≤ a := by
    rcases lt_or_ge (rank a) k with lo | hi
    · exact Or.inl (left _ (Finset.mem_filter.mpr ⟨ha,lo⟩))
    · exact Or.inr (right _ (Finset.mem_filter.mpr ⟨ha,hi⟩))
  have cov : x ⋖ y := by
    have no : ¬y ≤ x := fun le => rx.not_ge (ry.trans (hm le))
    refine ⟨lt_of_le_not_ge ((hc x xC y yC).resolve_right no) no, ?_⟩
    intro z xz zy
    have hz : z ∈ C := by
      apply closed
      intro a ha
      rcases partition a ha with l | u
      · exact Or.inr (l.trans xz.le)
      · exact Or.inl (zy.le.trans u)
    exact (partition z hz).elim xz.not_ge zy.not_ge
  have diff := hstep x y cov
  exact Finset.mem_image.mpr ⟨y,yC,by omega⟩

theorem extends_of_rank [Fintype X] (hzero : rank ⊥ = 0) (hm : Monotone rank)
    (hstep : ∀ x y : X, x ⋖ y → rank y ≤ rank x + 1) (hr : r ≤ rank ⊤ + 1) :
    Extends r X := by
  intro S hS _
  obtain ⟨C,hc,sub,closed⟩ := saturated_extension hS
  refine ⟨C,hc,sub,hr.trans ?_⟩
  have h := Finset.card_le_card (full_rank_image hc closed hzero hm hstep)
  rw [Finset.card_range] at h
  exact h.trans Finset.card_image_le
end General

section Product
variable [PartialOrder P] {rank : P → ℕ}

/-- A product cover leaves every coordinate but one unchanged. -/
theorem sum_cover_step (hstep : ∀ x y : P, x ⋖ y → rank y ≤ rank x + 1)
    {x y : Fin n → P} (h : x ⋖ y) :
    (∑ i, rank (y i)) ≤ (∑ i, rank (x i)) + 1 := by
  obtain ⟨i,hi,rest⟩ := Pi.covBy_iff.mp h
  have e : (∑ j ∈ Finset.univ.erase i, rank (y j)) =
      ∑ j ∈ Finset.univ.erase i, rank (x j) := by
    apply Finset.sum_congr rfl
    exact fun j hj => congrArg rank (rest j (Finset.mem_erase.mp hj).1).symm
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add _ (fun j => rank (x j)) (Finset.mem_univ i), e,
      Nat.add_assoc]
  exact Nat.add_le_add_left (hstep _ _ hi) _

variable [BoundedOrder P] [Fintype P]

/-- The sharp length threshold for a graded base with a normalized rank. -/
theorem product_extends_of_rank (hzero : rank ⊥ = 0) (hm : Monotone rank)
    (hstep : ∀ x y : P, x ⋖ y → rank y ≤ rank x + 1)
    (hr : r ≤ n * rank ⊤ + 1) : Extends r (Fin n → P) := by
  apply extends_of_rank (rank := fun x : Fin n → P => ∑ i, rank (x i))
  · simp [hzero]
  · intro x y h
    exact Finset.sum_le_sum (fun i _ => hm (h i))
  · exact fun _ _ h => sum_cover_step hstep h
  · simpa using hr

theorem product_strict_iff_words_of_rank
    (hzero : rank ⊥ = 0) (hm : Monotone rank)
    (hstep : ∀ x y : P, x ⋖ y → rank y ≤ rank x + 1)
    (hr : r ≤ n * rank ⊤ + 1) (F : Finset (Finset (Fin n → P))) :
    StrictCover r F ↔ WordCover r F :=
  strict_iff_words (product_extends_of_rank hzero hm hstep hr) F

variable [Nontrivial P]

/-- No grading is needed when r ≤ n+1. Mark the first departure
from the bottom in each coordinate. -/
theorem product_extends (hr : r ≤ n + 1) : Extends r (Fin n → P) := by
  classical
  let score : P → ℕ := fun x => if x = ⊥ then 0 else 1
  apply product_extends_of_rank (rank := score)
  · simp [score]
  · intro x y h
    by_cases eq : y = ⊥
    · have e : x = ⊥ := le_bot_iff.mp (eq ▸ h)
      simp [e,eq]
    · simp only [score,eq, ↓reduceIte]
      split <;> omega
  · intro x y _
    have bound : score y ≤ 1 := by
      unfold score
      split <;> omega
    omega
  · simpa [score, top_ne_bot] using hr

theorem product_strict_iff_words (hr : r ≤ n + 1)
    (F : Finset (Finset (Fin n → P))) : StrictCover r F ↔ WordCover r F :=
  strict_iff_words (product_extends hr) F

end Product

#print axioms saturated_extension
#print axioms full_rank_image
#print axioms extends_of_rank
#print axioms sum_cover_step
#print axioms product_extends_of_rank
#print axioms product_strict_iff_words_of_rank
#print axioms product_extends
#print axioms product_strict_iff_words

end FlagWords
