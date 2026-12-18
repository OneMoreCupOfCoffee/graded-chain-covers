import PhysicalHalf
import PieceJoin

/-! A single balanced, ordered table on all finite Boolean windows.
Choose the halves at the supplied peak. The upper half uses the
dual order. Beyond each finite half the repeated peak has no effect. -/
namespace BandSampler
open Finset Reversal.Piece
open scoped Classical
noncomputable section

variable {X : Type} [DecidableEq X] (S : Type) [Fintype S]
  (t : Window X) (valid : t.valid)

include valid

theorem lower_half : Nonempty (Half t S false) := by
  let n := t.peak - t.base
  let r (i : ℕ) := min (t.base+i) t.peak
  let L (i : ℕ) := Level t.sites (r i)
  have hp := mem_Icc.mp t.peak_mem
  have hv : t.base + t.span ≤ t.sites.card := valid
  have within (i : ℕ) : r i ≤ t.sites.card := by unfold r; omega
  have h (i : ℕ) : r i ≤ r (i+1) := by unfold r; omega
  let : ∀ i, Nonempty (L i) := fun i => level_live _ _ (within i)
  have kernel (i : ℕ) : ∃ K : Kernel (L (i+1)) (L i),
      ∀ x y, 0 < K.k x y → y.val ⊆ x.val := lower t.sites (h i) (within _)
  choose K order using kernel
  have inc (i : ℕ) (_ : i < n) : Fintype.card (L i) ≤ Fintype.card (L (i+1)) := by
    unfold L
    rw [level_card,level_card]
    exact t.up (by unfold r; omega) (h i) (by unfold r; omega)
  let F (i : ℕ) (x : L i) := x.val
  obtain ⟨p⟩ := partition (L:=L) F K (n:=n) (fun i _ x y => order i x y) S inc
  refine physical t false n r (fun A => A.card - t.base) id (fun _ _ h => h) ?_ ?_ ?_ ?_ p
  · unfold r n
    omega
  · simp [r,Window.level,hp.1]
  · intro A ha
    simp only [Window.half,Window.contains,Bool.false_eq_true,ite_false] at ha
    unfold n r
    omega
  · intro A eq
    rw [eq]

theorem upper_half : Nonempty (Half t S true) := by
  let n := t.base + t.span - t.peak
  let r (i : ℕ) := max (t.base+t.span-i) t.peak
  let L (i : ℕ) := Level t.sites (r i)
  have hp := mem_Icc.mp t.peak_mem
  have hv : t.base + t.span ≤ t.sites.card := valid
  have within (i : ℕ) : r i ≤ t.sites.card := by unfold r; omega
  have h (i : ℕ) : r (i+1) ≤ r i := by unfold r; omega
  let : ∀ i, Nonempty (L i) := fun i => level_live _ _ (within i)
  have kernel (i : ℕ) : ∃ K : Kernel (L (i+1)) (L i),
      ∀ x y, 0 < K.k x y → x.val ⊆ y.val := upper t.sites (h i) (within _)
  choose K order using kernel
  have inc (i : ℕ) (_ : i < n) : Fintype.card (L i) ≤ Fintype.card (L (i+1)) := by
    unfold L
    rw [level_card,level_card]
    exact t.down (by unfold r; omega) (h i) (by unfold r; omega)
  let F (i : ℕ) (x : L i) := OrderDual.toDual x.val
  obtain ⟨p⟩ := partition (L:=L) F K (n:=n) (fun i _ x y => order i x y) S inc
  refine physical t true n r (fun A => t.base + t.span - A.card)
    OrderDual.toDual (fun _ _ h => h) ?_ ?_ ?_ ?_ p
  · unfold r n
    omega
  · simp [r,Window.level,hp.2]
  · intro A ha
    simp only [Window.half,Window.contains,ite_true] at ha
    unfold n r
    omega
  · intro A eq
    rw [eq]

omit valid in
theorem window_table (X : Type) [DecidableEq X] :
    ∃ T : Table X S, T.Ordered ∧ T.Balanced ∧ T.Terminal := by
  apply Half.assemble
  intro t h u
  cases u
  · exact lower_half S t h
  exact upper_half S t h

#print axioms lower_half
#print axioms upper_half
#print axioms window_table
end
end BandSampler
