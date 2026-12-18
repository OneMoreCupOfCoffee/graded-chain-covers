import PhysicalSlots
import BlockScore

/-!
The physical score has one rank and one marker residue per cut.
Ordinary edges contribute one unit of their cut's rank. Marker edges
also add their row name to the residue. The signed change of a slot
is independent of the unobserved starting height of its band.
-/
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
variable {X W J β D S H : Type} {K : ℕ} [AddCommGroup H]

namespace Experiment

def stamp (m : J × H) (j : J) : ℤ × H :=
  if m.1 = j then (1,m.2) else 0

structure Ranked (a : Experiment X W (J → ℤ × H) J β D S H K)
    (span : ℕ) (ℓ : J → ℤ) : Prop where
  width : ∀ i b d, (a.T i b d).span = span
  ordinary : ∀ i b d, ∀ x ∈ (a.T i b d).row,
    a.score x (a.T i b d).hi - a.score x (a.T i b d).lo = stamp (i.1,0)
  marker : ∀ m, ∀ x ∈ a.markers.sites m,
    a.score x (a.markers.letter m true) - a.score x (a.markers.letter m false) = stamp m
  level : ∀ g, (∀ j, (g j).1 = ℓ j) → a.central g
  decoder : ∀ g j b t, (g j).2 = a.encode j b t → a.row g j = b ∧ a.tag g j = t

end Experiment

namespace Request
open Experiment
variable (u : Request X W J β D S K) (a : Experiment X W (J → ℤ × H) J β D S H K)
  (σ : RowMap J β u.L.p u.L.q) (w : Slot J u.L.p u.L.q → D × S)
  {span : ℕ} {ℓ : J → ℤ} (r : a.Ranked span ℓ)

def edge (i : Slot J u.L.p u.L.q) : J → ℤ × H := stamp ((u.L.order i).1,0)

def priced [Fintype X] (width : ℕ) (level : J → ℤ) : Prop :=
  ∀ j, a.plan.scoreOf u.target j =
    (level j + ((width:ℤ)+1)*(u.cell j).val + u.offset j,a.encode j (u.row j) (u.tag j))

include r

theorem band_change (i : Slot J u.L.p u.L.q) :
    Blocks.change (u.view a) σ w i =
      Walk.change (fun _ => 0) span (u.offset (u.L.order i).1)
        (u.cell (u.L.order i).1).val (u.L.order i).2.val := by
  cases i with
  | inl j =>
    simp only [Blocks.change,Piece.View.shift,Sum.elim_inl,Piece.View.ticket,view,
      a.track,r.width,u.L.here]
    simp [Walk.change,Walk.observed,Walk.initial]
  | inr k =>
    have ne : (u.L.order (.inr k)).2.val ≠ (u.cell (u.L.order (.inr k)).1).val :=
      fun h => u.L.other k (Subtype.ext h)
    simp only [Blocks.change,Piece.View.shift,Sum.elim_inr,Piece.Ticket.boundary,
      Piece.Ticket.upper,decide_eq_true_eq,Piece.View.ticket,view,a.track,r.width]
    simp [Walk.change,Walk.observed,Walk.initial,ne]

theorem ordinary_sum [Fintype J] (j : J) :
    (∑ i, -(Blocks.change (u.view a) σ w i) • (u.edge i : J → ℤ × H)) j =
      (∑ b ∈ bands K, -Walk.change (fun _ => 0) span (u.offset j) (u.cell j).val b,0) := by
  let F := fun i : Place J K => -(Walk.change (fun _ => 0) span (u.offset i.1)
    (u.cell i.1).val i.2.val) • (stamp (i.1,0) : J → ℤ × H)
  have eq : (∑ i, -(Blocks.change (u.view a) σ w i) • (u.edge i : J → ℤ × H)) =
      ∑ i : Place J K, F i := by
    exact Fintype.sum_equiv u.L.order _ _ fun i => by rw [u.band_change a σ w r]; rfl
  rw [eq,Fintype.sum_prod_type,Finset.sum_apply,sum_eq_single j]
  · rw [Finset.sum_apply]
    apply Prod.ext
    · rw [Prod.fst_sum]
      simp only [F,Pi.smul_apply,stamp,ite_true,Prod.smul_mk,zsmul_eq_mul,mul_one]
      exact sum_coe_sort (bands K) (fun b =>
        -Walk.change (fun _ => 0) span (u.offset j) (u.cell j).val b)
    rw [Prod.snd_sum]
    simp [F,stamp]
  · intro k _ ne
    rw [Finset.sum_apply]
    simp [F,stamp,ne]
  exact fun h => (h (mem_univ j)).elim

#print axioms band_change
#print axioms ordinary_sum
end Request
end
end Reversal
