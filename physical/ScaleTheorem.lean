import RareLimit
import BoxAverage
import FreeBoxes
import PeakLower

/-! An unconditional order-of-magnitude result for every finite
nontrivial bounded partial order with strictly increasing labels.
The only remaining hypothesis in the sharp comparison concerns
fractions of unrestricted words and the finite local tests. -/
namespace Tickets.Deck.Space
open Finset LocalFlags Reversal FlagWords
open scoped Classical
noncomputable section
variable {P : Type} [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P]
  {r : ℕ} {rank : P → ℕ}

theorem ceiling (P : Type) [PartialOrder P] [Fintype P] [BoundedOrder P] [Nontrivial P]
    (hr : 0 < r) : CeilingFor P r := by
  intro Y _ n hy
  obtain ⟨g,sz⟩ := balanced_groups Y hr
  obtain ⟨C,hit,paid⟩ := Free.free_boxes P g
  refine ⟨C,hit,?_⟩
  rw [Nat.cast_sum]
  have h := paid.trans (BoxAverage.bound g (Free.low P) (Free.high P) (Free.different P) sz)
  apply le_trans (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Real.sqrt (n:ℝ)^r))
  rw [mul_assoc,← mul_pow,alphaCost,mul_comm (Real.sqrt _ ^ r)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (group_scale hr hy) _)
    (by positivity)

theorem orders_of_growth (strict : StrictMono rank) (hr : 2 ≤ r) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      c * (Fintype.card (W r P):ℝ)^Fintype.card X ≤
        (peak rank r X:ℝ)*Real.sqrt (Fintype.card X:ℝ)^r ∧
      (peak rank r X:ℝ) ≤ History.minimum r (X → P) ∧
      History.minimum r (X → P) ≤ allCost P X r ∧
      (allCost P X r:ℝ) * Real.sqrt (Fintype.card X:ℝ)^r ≤
        C * (Fintype.card (W r P):ℝ)^Fintype.card X := by
  obtain ⟨c,hc,N,lower⟩ := peak_lower strict hr
  let : Nonempty (W r P) := ⟨⟨fun _ => ⊥,monotone_const⟩⟩
  have hr' : 0 < r := by omega
  refine ⟨c,alphaCost P r,hc,by unfold alphaCost; positivity,N,?_⟩
  intro X _ big
  obtain ⟨C,covers,price⟩ := ceiling P hr' X (Fintype.card X) (by omega)
  have mono : StrictMono (total rank (X:=X)) := by
    intro a b lt
    obtain ⟨le,i,hi⟩ := Pi.lt_def.mp lt
    exact sum_lt_sum (fun j _ => strict.monotone (le j)) ⟨i,mem_univ _,strict hi⟩
  obtain ⟨floor,inner⟩ := History.sandwich mono r
  obtain ⟨T,ord,_⟩ := BandSampler.window_table Unit X
  exact ⟨lower X big,floor.trans inner,untag P X r,le_trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (envelope ord () (fun _ => True) C (fun y _ => covers y))) (by positivity)) price⟩

theorem sharp_of_typical {A : Deck rank r} (strict : StrictMono rank) (hr : 2 ≤ r)
    (h : Review.typical A) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (X : Type) [Fintype X], N ≤ Fintype.card X →
      0 < peak rank r X ∧ (peak rank r X : ℝ) ≤ History.minimum r (X → P) ∧
      (History.minimum r (X → P) : ℝ) ≤ allCost P X r ∧
      (allCost P X r : ℝ) ≤ (1+ε)*peak rank r X := by
  obtain ⟨c,hc,N,lower⟩ := peak_lower strict hr
  exact Review.convergence A strict (Review.estimates_of_typical hc
    (show FloorFor rank r c N from lower) (ceiling P (by omega)) strict h)

#print axioms ceiling
#print axioms orders_of_growth
#print axioms sharp_of_typical
end
end Tickets.Deck.Space
