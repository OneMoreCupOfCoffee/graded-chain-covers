import LocalSizeBand

/-!
Local conditions on a target word. No choice of a row assignment,
seed vector, starting word or path is part of these data.
-/
namespace Reversal.Request
open Finset Walk
open scoped Classical
noncomputable section
variable {X W J β D S H : Type} {K : ℕ}
  (u : Request X W J β D S K) (a : Experiment X W (J → ℤ × H) J β D S H K)

structure LocalSize (span L : ℕ) (δ η : ℝ) where
  offset : ∀ j, u.offset j ≤ span
  low : ∀ i b d, span ≤ ((a.T i b d).low u.target).card
  high : ∀ i b d, span ≤ ((a.T i b d).high u.target).card
  middle : ∀ j, |2*(((u.focus a j).high u.target).card:ℝ) -
      ((u.focus a j).active u.target).card| + 2*span ≤ η*((u.focus a j).active u.target).card
  scale : J × H → ℝ
  pos : ∀ m, 0 < scale m
  stock : ∀ m b, |((a.markers.stocks u.target (m,b)).card:ℝ) - scale m| ≤ δ * scale m
  moves : ∀ m, (K:ℝ) ≤ δ * scale m
  room : ∀ m, (K:ℝ)+L ≤ scale m / 2

theorem pin_ticket {σ : RowMap J β u.L.p u.L.q} {w : Slot J u.L.p u.L.q → D × S}
    (hr : assigns u.row σ) (ht : matchesTag u.tag w) (j : J) :
    (u.view a).ticket σ w (.inl j) = u.focus a j := by
  change a.T (u.L.order (.inl j)) (σ (.inl j)) (w (.inl j)).1 = _
  rw [u.L.here,hr j,ht j]
  rfl

namespace LocalSize
variable {u a} {span L : ℕ} {δ η : ℝ} {ℓ : J → ℤ}
  (s : u.LocalSize a span L δ η) [AddCommGroup H] (r : a.Ranked span ℓ)

include s r in
theorem legal : u.legal a := by
  intro σ w _ _ i
  let b := (u.view a).ticket σ w i
  have width : b.span = span := r.width (u.L.order i) (σ i) (w i).1
  refine b.stock_fits u.target (width.le.trans (s.low _ _ _)) (width.le.trans (s.high _ _ _)) ?_
  cases i with
  | inl j => exact (s.offset j).trans width.ge
  | inr k =>
    change (if b.upper ((u.view a).cell k) then b.span else 0) ≤ b.span
    split <;> omega

variable [Fintype J] [Fintype H]

def sizes (σ : RowMap J β u.L.p u.L.q) (w : Slot J u.L.p u.L.q → D × S)
    (hr : assigns u.row σ) (ht : matchesTag u.tag w) :
    Sizes (u.frame a σ w).toBox span (Fintype.card J*K) δ η where
  scale := s.scale
  pos := s.pos
  highs := fun m => s.stock m (!(Stock.sourceBand u.cell m))
  lows := fun m => s.stock m (Stock.sourceBand u.cell m)
  moves := fun m => (Nat.cast_le.mpr (Stock.rowSteps_le (u.trace a σ w) u.cell m)).trans (s.moves m)
  budget := Stock.rowSteps_budget (u.trace a σ w) u.cell
  peak := fun j => ((u.view a).window σ w (.inl j)).peak
  init := fun j => ((u.view a).ticket σ w (.inl j)).start_le u.target
    (s.legal r σ w hr ht (.inl j))
  high := fun j => ((u.view a).ticket σ w (.inl j)).peak_le u.target
    (s.legal r σ w hr ht (.inl j))
  count := fun j => ((u.view a).window σ w (.inl j)).peak_card
  near := by
    intro j
    rw [← r.width (u.L.order (.inl j)) (σ (.inl j)) (w (.inl j)).1]
    exact ((u.view a).ticket σ w (.inl j)).start_peak (u := u.offset j) u.target
  middle := by
    intro j
    refine ((u.view a).ticket σ w (.inl j)).start_middle u.target
      (s.legal r σ w hr ht (.inl j)) ?_
    rw [u.pin_ticket a hr ht,focus,r.width]
    exact s.middle j

theorem large (σ w hr ht m) :
    (K:ℝ)+L ≤ (s.sizes r σ w hr ht).scale m / 2 := s.room m

#print axioms Reversal.Request.pin_ticket
#print axioms legal
#print axioms sizes
#print axioms large
end LocalSize
end
end Reversal.Request
