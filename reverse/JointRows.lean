import ReversalBound
import MarkerRows

/-!
Disintegrate a prescribed tile hit into ordinary outcomes (one factor
per assigned slot) and independent ordered lists of marker sites. Each
row has two lists, of which at most one is read by a given tile.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section
variable {X W M J D S β O : Type} [DecidableEq X] [Fintype M] [DecidableEq M]
  [Fintype J] {p q : ℕ}

def paths (r : Frame M J X W p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W) (i : Slot J p q) : ℝ :=
  r.chance e σ w (.inr i) (r.read y (.inr i))

def markers (r : Frame M J X W p q) (y : X → W) : ℝ :=
  ∏ m, marker (r.read y (.inl m) ∪ r.other m) (r.steps m) (r.other m)

omit [DecidableEq M] in
theorem split_weight (r : Frame M J X W p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) {y : X → W} (h : r.allowed e σ w y) :
    r.weight e σ w y = markers r y * ∏ i, paths r e σ w y i := by
  rw [Frame.weight,ite_eq_left h,Fintype.prod_sum_type]
  rfl

omit [Fintype M] [DecidableEq M] [Fintype J] in
theorem paths_nn (r : Frame M J X W p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W) :
    ∀ i, 0 ≤ paths r e σ w y i := by
  rintro (j|k|k)
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact (e.moved _ _).nn _ _
  exact (e.kept _ _).nn _ _

/-- The two stocks of any marker row are indexed by true and false.
The queried direction can change with the tile. -/
def observed (r : Frame M J X W p q) (y : X → W)
    (H : M × Bool → Finset X) (A : MarkerEvent (M × Bool) X) : Prop :=
  A.gate ∧ ∀ m, ∃ b : Bool,
    H (m,b) = r.read y (.inl m) ∪ r.other m ∧
    A.time (m,b) = r.steps m ∧ A.rest (m,b) = r.other m ∧
    A.time (m,!b) = 0 ∧ A.rest (m,!b) = H (m,!b)

omit [Fintype J] in
theorem exact_marker (r : Frame M J X W p q) (e : Ends p q β D S)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) {y : X → W}
    (h : r.allowed e σ w y)
    (H : M × Bool → Finset X) (A : MarkerEvent (M × Bool) X)
    (ok : observed r y H A) :
    mean (fun ω : MarkerDraw H => if A.hit ω then 1 else 0) = markers r y := by
  have valid (i : M × Bool) : A.time i ≤ (H i).card := by
    obtain ⟨m,b⟩ := i
    obtain ⟨c,stock,time,_,off,_⟩ := ok.2 m
    by_cases eq : b = c
    · subst b
      have card : (r.read y (.inl m)).card = r.steps m := h.2 (.inl m)
      rw [stock,time,← card]
      exact card_le_card subset_union_left
    have ne : b = !c := by cases b <;> cases c <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
    rw [ne,off]
    exact Nat.zero_le _
  rw [marker_rows _ _ valid,ite_eq_left ok.1,Fintype.prod_prod_type]
  apply prod_congr rfl
  intro m _
  obtain ⟨b,stock,time,rest,off,same⟩ := ok.2 m
  have one (B : Finset X) : marker B 0 B = 1 := by
    rw [marker_of (Subset.refl _) (by omega),Nat.choose_zero_right,Nat.cast_one,div_one]
  rw [Fintype.prod_bool]
  cases b <;> simp only [Bool.not_true,Bool.not_false] at off same <;>
    rw [stock,time,rest,off,same,one] <;> simp

#print axioms split_weight
#print axioms paths_nn
#print axioms exact_marker
end
end Reversal
