import PowerCriterion
import DeterministicLimit

/-! Exact classification for each fixed finite base and each fixed
number r of strict checkpoints. There is no choice of a model, cost
oracle, auxiliary experiment or asymptotic estimate in the statement. -/
namespace Review
open LocalFlags Tickets Tickets.Deck.Space Filter
open scoped Classical Topology
noncomputable section

def classification : Prop :=
  (∀ (P : Type) [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P]
    (rank : P → ℕ), (∀ x y : P, x ⋖ y → rank y = rank x + 1) →
      ∀ r : ℕ, 2 ≤ r → (RatioOne rank r ↔ Tests (fun x => (rank x:ℝ)) r)) ∧
  (∀ (Q : Type) [PartialOrder Q] [Fintype Q] [Nonempty Q] (r : ℕ), 2 ≤ r →
    (RatioOne (Tasks.taskRank (A:=Q)) r ↔ Tasks.Chains Q))

variable {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P] {r : ℕ}

theorem power (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) : RatioOne rank r ↔ Tests (fun x => (rank x:ℝ)) r :=
  power_criterion rank step hr (all_controls hr)

theorem limit_iff (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) :
    Tendsto (fun n => (History.minimum r (Fin n → P) : ℝ) /
      History.largest r (History.totalRank n rank)) atTop (𝓝 1) ↔
      Tests (fun x => (rank x:ℝ)) r :=
  power_limit rank step hr (all_controls hr)

theorem gap_iff (rank : P → ℕ) (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) : History.Gap rank r ↔ ¬ Tests (fun x => (rank x:ℝ)) r :=
  power_gap rank step hr (all_controls hr)

theorem tasks (Q : Type) [PartialOrder Q] [Fintype Q] [Nonempty Q] (hr : 2 ≤ r) :
    RatioOne (Tasks.taskRank (A:=Q)) r ↔ Tasks.Chains Q :=
  task_criterion Q hr (all_controls hr)

theorem branch_iff (Q : Type) [PartialOrder Q] [Fintype Q] [Nonempty Q] (hr : 2 ≤ r) :
    History.Gap (Tasks.taskRank (A:=Q)) r ↔ ¬ Tasks.Chains Q :=
  task_gap Q hr (all_controls hr)

#print axioms power
#print axioms limit_iff
#print axioms gap_iff
#print axioms tasks
#print axioms branch_iff
end
end Review
