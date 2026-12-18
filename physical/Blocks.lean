import PieceView
import StockRead

/-!
Physical row separation constructs the inverse frame. An injection
chooses pairwise different ordinary rows. A marker uses the destination
stock of the target as its selectable sites, so its high letter is
the source of the forward move.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {I X W J M β D S : Type} {p q : ℕ}

structure Blocks (T : I → β → D → Piece.Ticket X W)
    (R : Stock.Region M X W) : Prop where
  apart : ∀ i j b c d e, b ≠ c → Disjoint (T i b d).row (T j c e).row
  free : ∀ i b d m, Disjoint (T i b d).row (R.sites m)

namespace Blocks
variable (v : Piece.View I X W J β D S p q) {R : Stock.Region M X W}
  (h : Blocks v.T R) (σ : RowMap J β p q) (w : Slot J p q → D × S)
  (source : M → Bool) (steps : M → ℕ) [DecidableEq X]

def frame : Frame M J X W p q where
  sites := Sum.elim (fun m => R.stocks v.target (m,!(source m)))
    (fun i => (v.ticket σ w i).active v.target)
  other := fun m => R.stocks v.target (m,source m)
  separate := fun m => (R.disjoint v.target m (source m)).symm
  steps := steps
  initial := fun j => (v.ticket σ w (.inl j)).start (v.window σ w (.inl j))
  pieces := fun j => (v.window σ w (.inl j)).peaks.card
  base := v.target
  lo := Sum.elim (fun m => R.letter m (!(source m))) (fun i => (v.ticket σ w i).lo)
  hi := Sum.elim (fun m => R.letter m (source m)) (fun i => (v.ticket σ w i).hi)
  dis := by
    rintro (m|i) (n|j) ne
    · exact (R.apart m n (fun eq => ne (congrArg Sum.inl eq))).mono
        (filter_subset _ _) (filter_subset _ _)
    · exact (h.free (v.E j) (σ j) (w j).1 m).symm.mono
        (filter_subset _ _) (filter_subset _ _)
    · exact (h.free (v.E i) (σ i) (w i).1 n).mono
        (filter_subset _ _) (filter_subset _ _)
    · exact (h.apart (v.E i) (v.E j) (σ i) (σ j) (w i).1 (w j).1
        (fun eq => ne (congrArg Sum.inr (σ.injective eq)))).mono
          (filter_subset _ _) (filter_subset _ _)
  distinct := by
    rintro (m|i)
    · exact (R.distinct m (source m)).symm
    exact (v.ticket σ w i).distinct

theorem marker : R.Fits (frame v h σ w source steps) v.target source := by
  refine ⟨fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  intro m i
  exact (h.free (v.E i) (σ i) (w i).1 m).symm.mono_right (filter_subset _ _)

theorem ordinary (legal : ∀ i, (v.ticket σ w i).fits v.target (v.shift σ w i)) :
    v.Fits (frame v h σ w source steps) σ w := by
  refine ⟨legal,fun _ _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,
    fun _ => rfl,fun _ => rfl⟩
  rintro i (m|j) ne
  · exact (h.free (v.E i) (σ i) (w i).1 m).mono_right (filter_subset _ _)
  exact (h.apart (v.E i) (v.E j) (σ i) (σ j) (w i).1 (w j).1
    (fun eq => ne (congrArg Sum.inr (σ.injective eq).symm))).mono_right (filter_subset _ _)

#print axioms frame
#print axioms marker
#print axioms ordinary
end Blocks
end
end Reversal
