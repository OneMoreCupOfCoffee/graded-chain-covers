import WordFrame
import StartLaw
import MassComparison

/-!
The score group may record the full rank vector together with marker
residues. A starting word is tested at the zero slots. The pin used
when pricing a target tile is a separate test at its current slots.
-/
namespace Reversal
open Finset
open scoped Classical
noncomputable section

variable {X W G M J D S β : Type} [Fintype X] [DecidableEq X] [Fintype W] [AddCommGroup G]
  [Fintype J] [Fintype D] [Fintype S] [Fintype β] {p q : ℕ}

structure Launch (X W G J β A : Type) (p q : ℕ) where
  zero : J ↪ Slot J p q
  score : X → W → G
  central : G → Prop
  row : G → J → β
  tag : G → J → A

namespace Launch
variable (a : Launch X W G J β (D × S) p q)

def total (y : X → W) : G := ∑ x, a.score x (y x)

def layer := univ.filter (fun y => a.central (a.total y))

def passes (σ : RowMap J β p q) (w : Slot J p q → D × S) (y : X → W) : Prop :=
  agree a.zero (a.row (a.total y)) (a.tag (a.total y)) σ w

def load (f : RowMap J β p q → (Slot J p q → D × S) → (X → W) → ℝ)
    (σ : RowMap J β p q) (w : Slot J p q → D × S) :=
  ∑ y ∈ a.layer, if a.passes σ w y then f σ w y else 0

def mass (f : RowMap J β p q → (Slot J p q → D × S) → (X → W) → ℝ) :=
  mean (fun σ => mean (a.load f σ)) / (norm J β (D × S) * a.layer.card)

theorem normalize [Nonempty D] [Nonempty S]
    (rows : Fintype.card J + p + q ≤ Fintype.card β) (pos : 0 < a.layer.card) :
    a.mass (fun _ _ _ => 1) ≤ 1 := by
  have hn := norm_pos J β (D × S) (by omega)
  have goal := start_bound a.zero (fun y : ↥a.layer => a.row (a.total y))
    (fun y : ↥a.layer => a.tag (a.total y)) rows
  apply (div_le_iff₀ (mul_pos hn (Nat.cast_pos.mpr pos))).mpr
  simp only [one_mul]
  rw [Fintype.card_coe] at goal
  refine le_trans (le_of_eq ?_) goal
  congr 1
  funext σ
  congr 1
  funext w
  exact (Finset.sum_coe_sort a.layer
    (fun y => if a.passes σ w y then (1:ℝ) else 0)).symm

variable [Fintype M]
  (e : Ends p q β D S) (σ : RowMap J β p q) (w : Slot J p q → D × S)
  (r : Frame M J X W p q)

/-- Compute the score of the reconstructed anchor from counts alone. -/
def recovered (d : Band M J p q → G) : G :=
  a.total (r.word (fun _ => ∅)) + ∑ i, r.width e σ w i • d i

def aligned : Prop := ∃ d : Band M J p q → G,
  (∀ i, ∀ x ∈ r.sites i, a.score x (r.hi i) - a.score x (r.lo i) = d i) ∧
  a.central (a.recovered e σ w r d) ∧
  agree a.zero (a.row (a.recovered e σ w r d)) (a.tag (a.recovered e σ w r d)) σ w

omit [Fintype D] [Fintype S] [Fintype β] in
theorem anchor_sum (alignedCell : a.aligned e σ w r) (fit : r.fits e σ w) :
    (∑ y ∈ a.layer, if a.passes σ w y then r.weight e σ w y else 0) =
      r.mark * r.central * e.factor σ w := by
  obtain ⟨d,step,central,valid⟩ := alignedCell
  refine r.full_sum e σ w a.layer (a.passes σ w) ?_ fit
  intro c hc
  have good := (r.mem_starts e σ w c).mp hc
  have eq : a.total (r.word c) = a.recovered e σ w r d := by
    have delta := put_gain r.base r.sites r.lo r.hi r.dis a.score d step (fun i => (good i).1)
    change a.total (r.word c) - a.total (r.word (fun _ => ∅)) = _ at delta
    simp_rw [fun i => (good i).2] at delta
    rw [recovered,← delta,add_sub_cancel]
  unfold passes
  rw [eq]
  exact ⟨mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact central⟩,valid⟩

#print axioms normalize
#print axioms anchor_sum
end Launch
end
end Reversal
