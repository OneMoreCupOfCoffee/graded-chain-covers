import TileSight
import Representatives
import Prices
import PhysicalOrder
import Nibble

/-! One physical experiment serves all the requests, including two
different targets with the same cut address. No separate hypothesis
of a tile partition, order preservation between requests, or pairwise
probability bounds is needed. -/
namespace Reversal
open Finset Walk Dasef.Joint
open scoped Classical
noncomputable section
variable {X W β D S H P V : Type} {r K L span : ℕ} {ε κ budget : ℝ}
  [Fintype X] [Fintype W] [Fintype H] [Fintype β] [Fintype D] [Fintype S]
  [Nonempty D] [Nonempty S] [Fintype V] [AddCommGroup H] [PartialOrder P]
  {J : Type} [Fintype J] {ℓ : J → ℤ}

set_option maxHeartbeats 600000 in
theorem common (rounds : Rounds ((2*K)^Fintype.card J) ε κ)
    (a : Experiment X W (J → ℤ × H) J β D S H K)
    (read : W → Fin r → P)
    (u : V → Request X W J β D S K)
    (rank : a.Ranked span ℓ) (nested : ∀ {z ω c d v w}, a.Sight z ω c v → a.Sight z ω d w →
      ∀ j, (∀ x, read (v x) j ≤ read (w x) j) ∨ (∀ x, read (w x) j ≤ read (v x) j))
    (ordered : ∀ {z ω c d v w}, a.Sight z ω c v → a.Sight z ω d w →
      ∀ j k, j < k → ∀ x, read (v x) j ≤ read (w x) k)
    (balanced : a.table.Balanced)
    (rows : Fintype.card J * (2*K) ≤ Fintype.card β) (pos : 0 < a.plan.layer.card)
    (hd : 0 < budget) (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (cost : ∀ v, (u v).Cost a span ℓ L budget) :
    ∃ F : Finset (Finset (X → P)), (F.card : ℝ) ≤ (1+ε)*budget ∧
      (∀ C ∈ F, whole C) ∧ ∀ v, ∃ C ∈ F, ∀ j, (fun x => read ((u v).target x) j) ∈ C := by
  have tot : ∑ z, a.plan.weight z ≤ 1 :=
    Screen.total_on a.plan inferInstance (Layout.slots.le.trans rows) pos
  have few : Fintype.card (Address J K) ≤ (2*K)^Fintype.card J := by
    exact address_count.le
  refine merged_library rounds a.plan.weight (Screen.stock a.markers) (fun v => (u v).test a)
    (fun v j x => read ((u v).target x) j) a.plan.nonneg tot hd
    (fun v => (cost v).marginal rank balanced rows pos)
    hl small (fun v => (u v).cell) visitCode (fun _ => Stock.stockGroup H)
    few visitCode_injective visitCode_le
    (fun z _ v _ => (u v).profile a z)
    (fun _ _ v h _ i _ => (u v).reserve a (cost v).sizes (cost v).sd (cost v).large h i)
    (fun z ω c v => a.Sight z ω c (u v).target)
    (fun _ _ v h => (u v).sight a (cost v).legal h) ?_ ?_ ?_
  · intro z ω i j h k e z' ω' g
    exact (u i).tile_sight a (cost i).legal g
      ((u i).collision (u j) a (cost i).legal (cost j).legal h k e)
  · intro z ω c d i j h k m
    exact nested h k m
  intro z ω c d i j h k m n lt
  exact ordered h k m n lt

#print axioms common
end
end Reversal
