import PhysicalScreen
import Sight

/-!
A hit certifies an observation on all ordinary rows and marker rows,
and no change outside those rows. It also determines the actual
current tickets and their complete forward windows.
-/
namespace Reversal.Request
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H : Type} {K : ℕ}
  (u : Request X W J β D S K) (a : Experiment X W G J β D S H K) [AddCommGroup H]

theorem frozen {σ : RowMap J β u.L.p u.L.q} {w : Slot J u.L.p u.L.q → D × S}
    {y : X → W} (hy : (u.frame a σ w).allowed (u.view a).ends σ w y) (x : X)
    (markers : ∀ m, x ∉ a.markers.sites m)
    (ordinary : ∀ i, x ∉ ((u.view a).ticket σ w i).row) : y x = u.target x := by
  let r := u.frame a σ w
  have outside : ¬ ∃ i, x ∈ r.sites i := by
    rintro ⟨m|i,h⟩
    · exact markers m ((a.markers.stock_mem u.target m (!(Stock.sourceBand u.cell m)) x).mp h).1
    change x ∈ ((u.view a).ticket σ w i).active u.target at h
    exact ordinary i (mem_filter.mp h).1
  exact (congrFun hy.1 x).symm.trans (put_out r.base r.sites r.lo r.hi _ outside)

variable [AddCommGroup G] [Fintype X] [Fintype W]
  (legal : u.legal a)
  {z : Trial X W J β D S K} {ω : MarkerDraw (a.markers.stocks z.2.2.1)}
  (hit : (u.test a z).hit ω)

include legal hit in
theorem sight : a.Sight z ω u.cell u.target := by
  obtain ⟨⟨σ,w,y,c⟩,rfl⟩ := (Plan.rename u.L.order).surjective z
  rw [test,show u.L.order = (u.screen a).order from rfl,Screen.read_event] at hit
  obtain ⟨⟨ok,choices⟩,_,moves⟩ := (Stock.Region.real_hit_iff ω).mp hit
  have good := u.ordinary a legal ok.2.2.1 ok.2.2.2.1
  have hy := ok.2.2.2.2
  refine ⟨?_,moves,?_⟩
  · intro i
    have sees := (good.physical_iff hy (u.distinct a σ w) c).mp choices i
    rw [u.moment,show (u.view a).E = u.L.order from rfl,Equiv.apply_symm_apply] at sees
    exact sees
  intro x hm ho
  refine u.frozen a hy x hm ?_
  intro i
  have h := ho (u.L.order i)
  change x ∉ (a.T (u.L.order i) (σ (u.L.order.symm (u.L.order i)))
    (w (u.L.order.symm (u.L.order i))).1).row at h
  rw [Equiv.symm_apply_apply] at h
  exact h

include legal hit in
theorem pins (j : J) :
    z.1 (j,u.cell j) = u.row j ∧ z.2.1 (j,u.cell j) = u.tag j ∧
    (a.ticket z (j,u.cell j)).forward z.2.2.1 =
      (a.ticket z (j,u.cell j)).reversed u.target (u.offset j) := by
  obtain ⟨⟨σ,w,y,c⟩,rfl⟩ := (Plan.rename u.L.order).surjective z
  rw [test,show u.L.order = (u.screen a).order from rfl,Screen.read_event] at hit
  have ok := ((Stock.Region.real_hit_iff ω).mp hit).1.1
  have good := u.ordinary a legal ok.2.2.1 ok.2.2.2.1
  let i := u.L.order (.inl j)
  rw [← u.L.here]
  change σ (u.L.order.symm i) = u.row j ∧ w (u.L.order.symm i) = u.tag j ∧
    (a.T i (σ (u.L.order.symm i)) (w (u.L.order.symm i)).1).forward y =
      (a.T i (σ (u.L.order.symm i)) (w (u.L.order.symm i)).1).reversed u.target (u.offset j)
  rw [show u.L.order.symm i = .inl j from Equiv.symm_apply_apply _ _]
  exact ⟨ok.2.2.1 j,ok.2.2.2.1 j,good.recover ok.2.2.2.2 (.inl j)⟩

variable [Fintype J] [Fintype H] {L span n : ℕ} {δ η : ℝ}
  (sizes : ∀ σ w, assigns u.row σ → matchesTag u.tag w →
    Sizes (u.frame a σ w).toBox span n δ η)
  (sd : δ ≤ 1/4)
  (large : ∀ σ w hr ht m, (K:ℝ)+L ≤ (sizes σ w hr ht).scale m / 2)

include sizes sd large in
theorem reserve (hit : (u.test a z).hit ω) (i : (J × H) × Bool) :
    K+L ≤ (a.markers.stocks z.2.2.1 i).card := by
  obtain ⟨⟨σ,w,y,c⟩,rfl⟩ := (Plan.rename u.L.order).surjective z
  rw [test,show u.L.order = (u.screen a).order from rfl,Screen.read_event] at hit
  have ok := ((Stock.Region.real_hit_iff ω).mp hit).1.1
  exact (u.marks a σ w).reserve_of_allowed ok.2.2.2.2
    (sizes σ w ok.2.2.1 ok.2.2.2.1) sd (large σ w ok.2.2.1 ok.2.2.2.1) i

#print axioms frozen
#print axioms sight
#print axioms pins
#print axioms reserve
end
end Reversal.Request
