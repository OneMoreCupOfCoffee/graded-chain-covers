import CommonAtlas

/-! One set of chains, across all observed checkpoints and targets. -/
namespace Reversal
open Finset Walk Dasef.Joint
open scoped Classical
noncomputable section
variable {X W β D S H P V : Type} {r K L span : ℕ} {ε κ budget : ℝ}
  [Fintype X] [Fintype W] [Fintype H] [Fintype β] [Fintype D] [Fintype S]
  [Nonempty D] [Nonempty S] [Fintype V] [AddCommGroup H] [PartialOrder P]
  {ℓ : Fin r → ℤ}

theorem physical_at (rounds : Rounds ((2*K)^r) ε κ)
    (a : Experiment X W (Fin r → ℤ × H) (Fin r) β D S H K)
    (read : W → Fin r → P)
    (u : V → Request X W (Fin r) β D S K)
    (rank : a.Ranked span ℓ) (ok : a.Coherent read)
    (ordered : a.table.Ordered) (balanced : a.table.Balanced)
    (slots : r * (2*K) ≤ Fintype.card β) (pos : 0 < a.plan.layer.card)
    (hd : 0 < budget) (hl : 0 < L) (small : (K:ℝ)/L ≤ κ)
    (cost : ∀ v, (u v).Cost a span ℓ L budget) :
    ∃ F : Finset (Finset (X → P)), (F.card : ℝ) ≤ (1+ε)*budget ∧
      (∀ C ∈ F, whole C) ∧ ∀ v, ∃ C ∈ F, ∀ j, (fun x => read ((u v).target x) j) ∈ C := by
  have rows : Fintype.card (Fin r) * (2*K) ≤ Fintype.card β := by simpa only [Fintype.card_fin] using slots
  have re : Rounds ((2*K)^Fintype.card (Fin r)) ε κ := by rw [Fintype.card_fin]; exact rounds
  exact common re a read u rank
    (fun h k m => Experiment.Sight.nested ordered ok h k m)
    (fun h k _ _ lt => Experiment.Sight.cross ordered ok h k lt)
    balanced rows pos hd hl small cost

theorem single_library (r K : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ κ : ℝ, 0 < κ ∧
    ∀ {X W β D S H P V : Type}
      [Fintype X] [Fintype W] [Fintype H] [Fintype β] [Fintype D] [Fintype S]
      [Nonempty D] [Nonempty S] [Fintype V] [AddCommGroup H] [PartialOrder P]
      {L span : ℕ} {ℓ : Fin r → ℤ} {budget : ℝ}
      (a : Experiment X W (Fin r → ℤ × H) (Fin r) β D S H K)
      (read : W → Fin r → P)
      (u : V → Request X W (Fin r) β D S K),
    a.Ranked span ℓ → a.Coherent read → a.table.Ordered → a.table.Balanced →
    r * (2*K) ≤ Fintype.card β → 0 < a.plan.layer.card →
    0 < budget → 0 < L → (K:ℝ)/L ≤ κ →
    (∀ v, (u v).Cost a span ℓ L budget) →
    ∃ F : Finset (Finset (X → P)), (F.card : ℝ) ≤ (1+ε)*budget ∧
      (∀ C ∈ F, whole C) ∧ ∀ v, ∃ C ∈ F, ∀ j, (fun x => read ((u v).target x) j) ∈ C := by
  obtain ⟨k,hk,rounds⟩ := Dasef.Nibble.rounding ((2*K)^r) ε he
  refine ⟨k,hk,?_⟩
  intro X W β D S H P V _ _ _ _ _ _ _ _ _ _ _ L span ℓ budget a read u
  exact physical_at (ℓ:=ℓ) (span:=span) rounds a read u

#print axioms physical_at
#print axioms single_library
end
end Reversal
