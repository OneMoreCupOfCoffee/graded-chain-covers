import TileSightData

/-!
When one request is hit, all words of its tile are visible to that
same draw at its address. Conversely every word visible there belongs
to the tile. Two hit requests at the same address therefore have
identical tiles, even when their representatives differ.
-/
namespace Reversal
open Finset Walk
open scoped Classical
noncomputable section
variable {X W G J β D S H : Type} {K : ℕ}

theorem Piece.Ticket.shows_same {b : Piece.Ticket X W} {L : Piece.Table X S} {s : S}
    {o : Finset X} {y v t : X → W} {c : ℤ} (h : b.shows L s o y v c)
    (eq : ∀ x ∈ b.row, t x = v x) : b.shows L s o y t c := by
  have active : b.active t = b.active v := by
    ext x
    by_cases hx : x ∈ b.row
    · simp only [Piece.Ticket.active,mem_filter,eq x hx]
    simp [Piece.Ticket.active,hx]
  have high : b.high t = b.high v := by
    ext x
    by_cases hx : x ∈ b.row
    · simp only [Piece.Ticket.high,mem_filter,eq x hx]
    simp [Piece.Ticket.high,hx]
  exact ⟨h.1,h.2.1,h.2.2.1.trans active.symm,
    fun x hx out => (h.2.2.2.1 x hx out).trans (eq x hx).symm,by rw [high]; exact h.2.2.2.2⟩

namespace Request
section Single
variable (u : Request X W J β D S K) (a : Experiment X W G J β D S H K)
  [AddCommGroup H] [AddCommGroup G] [Fintype X] [Fintype W]
  (legal : u.legal a)
  {z : Trial X W J β D S K} {ω : MarkerDraw (a.markers.stocks z.2.2.1)}
  (hit : (u.test a z).hit ω)
include legal hit

theorem tile_sight {v : X → W} (hv : u.tile a v) : a.Sight z ω u.cell v := by
  have base := u.sight a legal hit
  have stay (i : Place J K) (x : X) (hx : x ∈ (a.ticket z i).row)
      (safe : i.2 = u.cell i.1 → x ∉ (a.ticket z i).active u.target) : v x = u.target x := by
    refine hv.fixed x fun j active => ?_
    rw [u.focus_is a legal hit] at active
    by_cases eq : i = (j,u.cell j)
    · subst i
      exact safe rfl active
    exact disjoint_left.mp (a.blocks.apart i (j,u.cell j) (z.1 i) (z.1 (j,u.cell j))
      (z.2.1 i).1 (z.2.1 (j,u.cell j)).1 (fun e => eq (z.1.injective e)))
      hx (mem_filter.mp active).1
  constructor
  · rintro ⟨j,b⟩
    have old := base.ordinary (j,b)
    by_cases eq : b = u.cell j
    · subst b
      have active := hv.active j
      rw [u.focus_is a legal hit] at active
      refine ⟨old.1,old.2.1,old.2.2.1.trans active.symm,?_,?_,?_⟩
      · intro x hx out
        refine (old.2.2.2.1 x hx out).trans (stay _ x hx (fun _ => ?_)).symm
        rw [← old.2.2.1]
        exact out
      · have h := hv.inside j
        rw [u.focus_is a legal hit,u.window_is a legal hit] at h
        exact h
      rw [ite_eq_left (a.indexes z (j,u.cell j))]
      have h := (hv.owner j).trans (u.owner_is a legal hit j)
      rw [u.focus_is a legal hit,u.window_is a legal hit,← (u.pins a legal hit j).2.1] at h
      exact h
    exact Piece.Ticket.shows_same old fun x hx => stay (j,b) x hx (fun h => (eq h).elim)
  · intro m x hx
    refine (base.marker m x hx).trans (hv.fixed x ?_).symm
    intro j active
    exact disjoint_left.mp (a.blocks.free (j,u.cell j) (u.row j) (u.tag j).1 m)
      (mem_filter.mp active).1 hx
  intro x hm ho
  refine (base.frozen x hm ho).trans (hv.fixed x ?_).symm
  intro j active
  rw [u.focus_is a legal hit] at active
  exact ho _ (mem_filter.mp active).1

theorem tile_iff (t : X → W) : u.tile a t ↔ a.Sight z ω u.cell t :=
  ⟨u.tile_sight a legal hit,u.tile_of_sight a legal hit⟩

theorem self_tile : u.tile a u.target := u.tile_of_sight a legal hit (u.sight a legal hit)

end Single
variable (u v : Request X W J β D S K) (a : Experiment X W G J β D S H K)
  [AddCommGroup H] [AddCommGroup G] [Fintype X] [Fintype W]
  (lu : u.legal a) (lv : v.legal a)
  {z : Trial X W J β D S K} {ω : MarkerDraw (a.markers.stocks z.2.2.1)}
  (hu : (u.test a z).hit ω) (hv : (v.test a z).hit ω) (e : u.cell = v.cell)
include lu lv hu hv e

theorem tile_eq : u.tile a = v.tile a := by
  funext t
  exact propext (by rw [u.tile_iff a lu hu,v.tile_iff a lv hv,e])

theorem tile_subset {t : X → W} (h : v.tile a t) : u.tile a t := by
  rw [u.tile_eq v a lu lv hu hv e]
  exact h

theorem collision : u.tile a v.target :=
  u.tile_subset v a lu lv hu hv e (v.self_tile a lv hv)

#print axioms Piece.Ticket.shows_same
#print axioms tile_sight
#print axioms tile_iff
#print axioms self_tile
#print axioms tile_eq
#print axioms tile_subset
#print axioms collision
end Request
end
end Reversal
