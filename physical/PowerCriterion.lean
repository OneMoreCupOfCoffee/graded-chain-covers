import GridLimit
import BridgeNecessity

/-!
The integral covering criterion for powers. A strict flag must occur
in a single chain. Both directions use History.minimum and the maximum
cardinality among the complete rank profiles of strict flags.
The sufficient direction below takes the deterministic estimates as
a named hypothesis, allowing the estimates to be checked separately.

Import provenance. The BridgeSchedule and BridgeTransport sources are
identical to the corresponding bridge modules without the prefix.
BridgeReversed redirects those two imports. BridgeAllSchedules redirects
Schedule. BridgeNecessity redirects Reversed and AllSchedules. This avoids
unrelated modules reverse/Schedule and circulation/Transport with the same
file names. Reversing just these import edits recovers all five original
source files byte for byte.
-/
namespace Review
open LocalFlags Tickets Tickets.Deck.Space Filter
open scoped Classical Topology
noncomputable section

variable {P : Type} [PartialOrder P] [Fintype P] {rank : P → ℕ} {r : ℕ}

def RatioOne (rank : P → ℕ) (r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
    0 < peak rank r X ∧
    (peak rank r X : ℝ) ≤ History.minimum r (X → P) ∧
    (History.minimum r (X → P):ℝ) ≤ (1+ε)*peak rank r X

theorem peak_fin (rank : P → ℕ) (r n : ℕ) :
    peak rank r (Fin n) = History.largest r (History.totalRank n rank) := by
  unfold peak
  have same (u v : Fintype (Fin n → P)) :
      @History.largest (Fin n → P) _ u r (History.totalRank n rank) =
      @History.largest (Fin n → P) _ v r (History.totalRank n rank) := by
    rw [Subsingleton.elim u v]
  exact same _ _

theorem RatioOne.tends (h : RatioOne rank r) :
    Tendsto (fun n => (History.minimum r (Fin n → P) : ℝ) /
      History.largest r (History.totalRank n rank)) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨N,close⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨pos,low,high⟩ := close (Fin n) (by simpa using hn)
  have hp : (0:ℝ) < peak rank r (Fin n) := Nat.cast_pos.mpr pos
  have h1 : 1 ≤ (History.minimum r (Fin n → P):ℝ) / peak rank r (Fin n) := by
    rw [le_div_iff₀ hp,one_mul]
    exact low
  have h2 := (div_le_iff₀ hp).mpr high
  rw [← peak_fin,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith only [h2,he]

variable [BoundedOrder P] [Nontrivial P]

theorem power_criterion (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) (ready : ∀ A : Deck rank r, deterministic A) :
    RatioOne rank r ↔ Tests (fun x => (rank x:ℝ)) r := by
  refine ⟨fun h => History.necessary rank step hr h.tends,?_⟩
  intro pass
  obtain ⟨A⟩ := (deck_iff rank step hr).mp pass
  intro ε he
  obtain ⟨N,bound⟩ := ratio_of_control step (History.rank_strict rank step) hr (ready A) ε he
  refine ⟨N,?_⟩
  intro X _ large
  obtain ⟨pos,low,middle,high⟩ := bound X large
  exact ⟨pos,low,middle.trans high⟩

theorem power_limit (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) (ready : ∀ A : Deck rank r, deterministic A) :
    Tendsto (fun n => (History.minimum r (Fin n → P) : ℝ) /
      History.largest r (History.totalRank n rank)) atTop (𝓝 1) ↔
      Tests (fun x => (rank x:ℝ)) r :=
  ⟨History.necessary rank step hr,
    fun h => ((power_criterion rank step hr ready).mpr h).tends⟩

theorem power_gap (rank : P → ℕ)
    (step : ∀ x y : P, x ⋖ y → rank y = rank x + 1)
    (hr : 2 ≤ r) (ready : ∀ A : Deck rank r, deterministic A) :
    History.Gap rank r ↔ ¬ Tests (fun x => (rank x:ℝ)) r :=
  ⟨fun gap pass => History.gap_blocks gap ((power_limit rank step hr ready).mpr pass),
    History.obstruction rank step hr⟩

theorem task_criterion (Q : Type) [PartialOrder Q] [Fintype Q] [Nonempty Q]
    (hr : 2 ≤ r) (ready : ∀ A : Deck (Tasks.taskRank (A:=Q)) r, deterministic A) :
    RatioOne (Tasks.taskRank (A:=Q)) r ↔ Tasks.Chains Q :=
  (power_criterion Tasks.taskRank Tasks.taskRank_step hr ready).trans (Tasks.classification r)

theorem task_gap (Q : Type) [PartialOrder Q] [Fintype Q] [Nonempty Q]
    (hr : 2 ≤ r) (ready : ∀ A : Deck (Tasks.taskRank (A:=Q)) r, deterministic A) :
    History.Gap (Tasks.taskRank (A:=Q)) r ↔ ¬ Tasks.Chains Q :=
  (power_gap Tasks.taskRank Tasks.taskRank_step hr ready).trans (not_congr (Tasks.classification r))

#print axioms peak_fin
#print axioms RatioOne.tends
#print axioms power_criterion
#print axioms power_limit
#print axioms power_gap
#print axioms task_criterion
#print axioms task_gap
end
end Review
