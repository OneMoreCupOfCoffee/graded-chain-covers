import Visible

/-!
A tile is a set of words determined before any draw. Its current rows
and two-letter sets are fixed by the request. The only freedom lies
within one owner's piece of each of the current Boolean windows.
-/
namespace Reversal.Request
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H : Type} {K : ℕ}
  (u : Request X W J β D S K) (a : Experiment X W G J β D S H K)

def focus (j : J) := a.T (j,u.cell j) (u.row j) (u.tag j).1

def window (j : J) := (u.focus a j).reversed u.target (u.offset j)

structure tile (v : X → W) : Prop where
  active : ∀ j, (u.focus a j).active v = (u.focus a j).active u.target
  inside : ∀ j, (u.window a j).contains ((u.focus a j).high v)
  owner : ∀ j, a.table.owner (u.window a j) (u.tag j).2 ((u.focus a j).high v) =
    a.table.owner (u.window a j) (u.tag j).2 ((u.focus a j).high u.target)
  fixed : ∀ x, (∀ j, x ∉ (u.focus a j).active u.target) → v x = u.target x

variable [AddCommGroup H] [AddCommGroup G] [Fintype X] [Fintype W]
  (legal : u.legal a)
  {z : Trial X W J β D S K} {ω : MarkerDraw (a.markers.stocks z.2.2.1)}
  (hit : (u.test a z).hit ω)

include legal hit

theorem focus_is (j : J) : u.focus a j = a.ticket z (j,u.cell j) := by
  rw [Experiment.ticket,(u.pins a legal hit j).1,(u.pins a legal hit j).2.1]
  rfl

theorem window_is (j : J) : u.window a j =
    (a.ticket z (j,u.cell j)).forward z.2.2.1 := by
  rw [window,u.focus_is a legal hit]
  exact (u.pins a legal hit j).2.2.symm

theorem owner_is (j : J) :
    a.table.owner (u.window a j) (u.tag j).2 ((u.focus a j).high u.target) =
      z.2.2.2 (j,u.cell j) := by
  rw [u.window_is a legal hit,u.focus_is a legal hit,← (u.pins a legal hit j).2.1]
  exact ((u.sight a legal hit).ordinary (j,u.cell j)).2.2.2.2.here
    (a.indexes z (j,u.cell j))

theorem tile_of_sight {t : X → W} (s : a.Sight z ω u.cell t) : u.tile a t := by
  have base := u.sight a legal hit
  constructor
  · intro j
    rw [u.focus_is a legal hit]
    exact (s.ordinary _).2.2.1.symm.trans (base.ordinary _).2.2.1
  · intro j
    rw [u.window_is a legal hit,u.focus_is a legal hit]
    exact (s.ordinary (j,u.cell j)).2.2.2.2.1
  · intro j
    rw [u.owner_is a legal hit,u.window_is a legal hit,u.focus_is a legal hit,
      ← (u.pins a legal hit j).2.1]
    exact (s.ordinary (j,u.cell j)).2.2.2.2.here (a.indexes z (j,u.cell j))
  intro x outside
  by_cases m : ∃ k, x ∈ a.markers.sites k
  · obtain ⟨k,hk⟩ := m
    exact (s.marker k x hk).symm.trans (base.marker k x hk)
  have noMarker : ∀ k, x ∉ a.markers.sites k := fun k hx => m ⟨k,hx⟩
  by_cases p : ∃ i, x ∈ (a.ticket z i).row
  · obtain ⟨⟨j,b⟩,hx⟩ := p
    by_cases eq : b = u.cell j
    · subst b
      have freeze := outside j
      rw [u.focus_is a legal hit,← (base.ordinary (j,u.cell j)).2.2.1] at freeze
      exact ((s.ordinary _).2.2.2.1 x hx freeze).symm.trans
        ((base.ordinary _).2.2.2.1 x hx freeze)
    exact (s.ordinary (j,b)).cell_same (base.ordinary _)
      (fun e => eq (Subtype.ext ((a.indexes z _).symm.trans e))) x hx
  have noRow : ∀ i, x ∉ (a.ticket z i).row := fun i hx => p ⟨i,hx⟩
  exact (s.frozen x noMarker noRow).symm.trans (base.frozen x noMarker noRow)

#print axioms focus_is
#print axioms window_is
#print axioms owner_is
#print axioms tile_of_sight
end
end Reversal.Request
