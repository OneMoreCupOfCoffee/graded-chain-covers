import AlignMarker
import PhysicalScreen

/-!
The current slots specify the target residue. Undoing the signed
ordinary changes and the actual marker visits returns the prescribed
central rank and the encoded row and tag at each zero slot. This
proves alignment without assuming it of the launch or of the frame.
-/
namespace Reversal.Request
open Finset Walk Experiment
open scoped Classical
noncomputable section
variable {X W J β D S H : Type} {K : ℕ} [AddCommGroup H]
  (u : Request X W J β D S K) (a : Experiment X W (J → ℤ × H) J β D S H K)
  (σ : RowMap J β u.L.p u.L.q) (w : Slot J u.L.p u.L.q → D × S)

theorem trace_at (i : Place J K) :
    u.trace a σ w i.1 i.2.val =
      a.encode i.1 (σ (u.L.order.symm i)) (w (u.L.order.symm i)) :=
  a.hash_at (Equiv.embeddingCongr u.L.order (Equiv.refl β) σ) (w ∘ u.L.order.symm) i

theorem trace_here (hr : assigns u.row σ) (ht : matchesTag u.tag w) (j : J) :
    u.trace a σ w j (u.cell j).val = a.encode j (u.row j) (u.tag j) := by
  have eq := u.trace_at a σ w (u.L.order (.inl j))
  rw [Equiv.symm_apply_apply,u.L.here,hr j,ht j] at eq
  exact eq

theorem trace_zero (j : J) :
    u.trace a σ w j 0 =
      a.encode j (σ ((a.plan.launch u.L.order).zero j)) (w ((a.plan.launch u.L.order).zero j)) :=
  u.trace_at a σ w (a.plan.zero j)

variable {span : ℕ} {ℓ : J → ℤ} (r : a.Ranked span ℓ)
include r

theorem unit_edge (i : Slot J u.L.p u.L.q) (x : X)
    (hx : x ∈ ((u.view a).ticket σ w i).row) :
    a.score x ((u.view a).ticket σ w i).hi - a.score x ((u.view a).ticket σ w i).lo =
      u.edge i :=
  r.ordinary (u.L.order i) (σ i) (w i).1 x hx

variable [Fintype J] [Fintype X] [Fintype H]
  (legal : u.legal a) (price : u.priced a span ℓ)
  (hr : assigns u.row σ) (ht : matchesTag u.tag w)
include legal price hr ht

theorem anchor_score (j : J) :
    (a.plan.launch u.L.order).recovered (u.view a).ends σ w (u.frame a σ w)
      (Blocks.increments (Stock.sourceBand u.cell) stamp u.edge) j =
        (ℓ j,u.trace a σ w j 0) := by
  have eq := Blocks.recovered (u.view a) a.blocks σ w (Stock.sourceBand u.cell)
    (Stock.rowSteps (u.trace a σ w) u.cell) (legal σ w hr ht)
    (a.plan.launch u.L.order) stamp u.edge r.marker (u.unit_edge a σ w r)
  have at_j := congrFun eq j
  rw [Pi.add_apply,Pi.add_apply,u.ordinary_sum a σ w r,Stock.marker_sum] at at_j
  have here : (a.plan.launch u.L.order).total (u.view a).target j =
      (ℓ j + ((span:ℤ)+1)*(u.cell j).val + u.offset j,u.trace a σ w j (u.cell j).val) := by
    rw [u.trace_here a σ w hr ht]
    exact price j
  rw [here] at at_j
  refine at_j.trans ?_
  simpa only [Prod.mk_add_mk,add_zero] using
    grouped_alignment (fun _ => 0) (u.trace a σ w j) span (u.offset j) (ℓ j) (u.cell j).property

theorem aligned :
    (a.plan.launch u.L.order).aligned (u.view a).ends σ w (u.frame a σ w) := by
  let d := Blocks.increments (Stock.sourceBand u.cell) stamp (u.edge (H := H))
  let z := (a.plan.launch u.L.order).recovered (u.view a).ends σ w (u.frame a σ w) d
  have eq (j : J) : z j = (ℓ j,u.trace a σ w j 0) :=
    u.anchor_score a σ w r legal price hr ht j
  refine ⟨d,Blocks.step (u.view a) a.blocks σ w (Stock.sourceBand u.cell)
    (Stock.rowSteps (u.trace a σ w) u.cell) (a.plan.launch u.L.order) stamp u.edge
    r.marker (u.unit_edge a σ w r),r.level z (fun j => congrArg Prod.fst (eq j)),?_⟩
  have decode (j : J) := r.decoder z j _ _
    ((congrArg Prod.snd (eq j)).trans (u.trace_zero a σ w j))
  exact ⟨fun j => (decode j).1.symm,fun j => (decode j).2.symm⟩

#print axioms trace_at
#print axioms trace_here
#print axioms trace_zero
#print axioms unit_edge
#print axioms anchor_score
#print axioms aligned
end
end Reversal.Request
